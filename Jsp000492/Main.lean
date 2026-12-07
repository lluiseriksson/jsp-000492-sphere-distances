import Jsp000492.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

/-!
# JSP-000492 (Erdős Problem #605) — Superlinear Repeated Distances on the 2-Sphere

Clean-room Lean 4 formalization of the Erdős–Hickerson–Pach (1989) resolution of Erdős Problem
#605 (`JSP-000492`): for every `n ≥ 3` and every radius `R > 0`, there exist `n` distinct points
on the 2-sphere `S²(R) = {x ∈ ℝ³ : ‖x‖ = R}` determining at least `(1 / 70) * n ^ (4 / 3)`
unordered pairs at common distance `√2 * R` (equivalently, orthogonal pairs on `S²(R)`).

## Construction
For `n ≥ 3`, let `k ≥ 1` be maximal with `3 * k^3 ≤ n`, and set `r := n - 3 * k^3`.
Normalize three integer vector families onto `S²(R)`:
- `P̂ = {normOn R (a, b, 1) : 1 ≤ a ≤ k, 1 ≤ b ≤ 2 k²}` (`2 k³` points, `y`-coordinate `> 0`),
- `Q̂ = {normOn R (u, -1, v) : 1 ≤ u ≤ k, 1 ≤ v ≤ k²}` (`k³` points, `y`-coordinate `< 0`),
- `Ê = {normOn R (j, 0, 1) : 0 ≤ j < r}` (`r` padding points, `y`-coordinate `= 0`).

The three families are pairwise disjoint by the sign of their second coordinate, have total size
`2 k³ + k³ + r = n`, and for every `(a, u, v) ∈ [1, k] × [1, k] × [1, k²]` setting `b = a * u + v`
gives `1 ≤ b ≤ 2 k²` and `(a, b, 1) · (u, -1, v) = a u - (a u + v) + v = 0`, producing `k⁴`
distinct unordered pairs at distance `√2 * R`. Since `n < 3 (k + 1)³ ≤ 24 k³` and
`24⁴ = 331776 < 343000 = 70³`, we obtain `k⁴ ≥ (1 / 70) * n^(4 / 3)`.
-/

namespace Erdos605

open Filter Real Finset
open scoped Classical

section Euclidean3DHelpers

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three real coordinates. -/
noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp] lemma vec3_apply_0 (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_apply_1 (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_apply_2 (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    vec3_apply_0, vec3_apply_1, vec3_apply_2]
  ring

lemma vec3_ne_zero_of_coord2 {x y z : ℝ} (hz : z ≠ 0) : vec3 x y z ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp at this
  exact hz this

lemma vec3_ne_zero_of_coord1 {x y z : ℝ} (hy : y ≠ 0) : vec3 x y z ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp at this
  exact hy this

/-- Radial projection of a vector onto the sphere of radius `R`. -/
noncomputable def normOn (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (R / ‖v‖) • v

lemma norm_normOn {R : ℝ} (hR : 0 < R) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ‖normOn R v‖ = R := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  unfold normOn
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hvn.le), div_mul_cancel₀ R hvn.ne']

lemma normOn_apply {R : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (i : Fin 3) :
    normOn R v i = (R / ‖v‖) * v i := rfl

/-- Orthogonal nonzero vectors normalize to points on `S²(R)` at distance `√2 * R`. -/
lemma dist_normOn_of_inner_zero {R : ℝ} (hR : 0 < R) {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : inner ℝ v w = 0) :
    dist (normOn R v) (normOn R w) = Real.sqrt 2 * R := by
  set x := normOn R v
  set y := normOn R w
  have hx : ‖x‖ = R := norm_normOn hR hv
  have hy : ‖y‖ = R := norm_normOn hR hw
  have hxy : inner ℝ x y = 0 := by
    dsimp only [x, y, normOn]
    rw [inner_smul_left, inner_smul_right, hvw]
    simp
  have hdist_sq : dist x y ^ 2 = (Real.sqrt 2 * R) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hx, hy, hxy]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hd_nn : 0 ≤ dist x y := dist_nonneg
  have hr_nn : 0 ≤ Real.sqrt 2 * R := by positivity
  nlinarith [sq_nonneg (dist x y - Real.sqrt 2 * R)]

end Euclidean3DHelpers

section ThreeDisjointFamilies

/-- Family `P`: `(a, b) ↦ normOn R (a, b, 1)` for `1 ≤ a ≤ k`, `1 ≤ b ≤ 2 k²`. -/
noncomputable def pPt (R : ℝ) (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 3) :=
  normOn R (vec3 (p.1 : ℝ) (p.2 : ℝ) 1)

/-- Family `Q`: `(u, v) ↦ normOn R (u, -1, v)` for `1 ≤ u ≤ k`, `1 ≤ v ≤ k²`. -/
noncomputable def qPt (R : ℝ) (q : ℕ × ℕ) : EuclideanSpace ℝ (Fin 3) :=
  normOn R (vec3 (q.1 : ℝ) (-1) (q.2 : ℝ))

/-- Padding family `E`: `j ↦ normOn R (j, 0, 1)` for `0 ≤ j < r`. -/
noncomputable def ePt (R : ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  normOn R (vec3 (j : ℝ) 0 1)

lemma pPt_norm {R : ℝ} (hR : 0 < R) (p : ℕ × ℕ) : ‖pPt R p‖ = R :=
  norm_normOn hR (vec3_ne_zero_of_coord2 one_ne_zero)

lemma qPt_norm {R : ℝ} (hR : 0 < R) (q : ℕ × ℕ) : ‖qPt R q‖ = R :=
  norm_normOn hR (vec3_ne_zero_of_coord1 (by norm_num))

lemma ePt_norm {R : ℝ} (hR : 0 < R) (j : ℕ) : ‖ePt R j‖ = R :=
  norm_normOn hR (vec3_ne_zero_of_coord2 one_ne_zero)

lemma pPt_coord1_pos {R : ℝ} (hR : 0 < R) {p : ℕ × ℕ} (hp2 : 1 ≤ p.2) :
    0 < pPt R p 1 := by
  unfold pPt
  rw [normOn_apply, vec3_apply_1]
  have hvn : 0 < ‖vec3 (p.1 : ℝ) (p.2 : ℝ) 1‖ :=
    norm_pos_iff.mpr (vec3_ne_zero_of_coord2 one_ne_zero)
  have hp2r : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

lemma qPt_coord1_neg {R : ℝ} (hR : 0 < R) (q : ℕ × ℕ) :
    qPt R q 1 < 0 := by
  unfold qPt
  rw [normOn_apply, vec3_apply_1]
  have hvn : 0 < ‖vec3 (q.1 : ℝ) (-1) (q.2 : ℝ)‖ :=
    norm_pos_iff.mpr (vec3_ne_zero_of_coord1 (by norm_num))
  have hpos : 0 < R / ‖vec3 (q.1 : ℝ) (-1) (q.2 : ℝ)‖ := div_pos hR hvn
  linarith

lemma ePt_coord1_zero (R : ℝ) (j : ℕ) : ePt R j 1 = 0 := by
  unfold ePt
  rw [normOn_apply, vec3_apply_1, mul_zero]

lemma pPt_inj {R : ℝ} (hR : 0 < R) : Function.Injective (pPt R) := by
  intro p₁ p₂ heq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
  simp only [pPt, normOn_apply, vec3_apply_2, mul_one] at h2
  have hc_pos : 0 < R / ‖vec3 (p₁.1 : ℝ) (p₁.2 : ℝ) 1‖ :=
    div_pos hR (norm_pos_iff.mpr (vec3_ne_zero_of_coord2 one_ne_zero))
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
  simp only [pPt, normOn_apply, vec3_apply_0] at h0
  rw [h2] at h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
  simp only [pPt, normOn_apply, vec3_apply_1] at h1
  rw [h2] at h1
  have hc2_ne : R / ‖vec3 (p₂.1 : ℝ) (p₂.2 : ℝ) 1‖ ≠ 0 := h2 ▸ hc_pos.ne'
  have hx : (p₁.1 : ℝ) = (p₂.1 : ℝ) := mul_left_cancel₀ hc2_ne h0
  have hy : (p₁.2 : ℝ) = (p₂.2 : ℝ) := mul_left_cancel₀ hc2_ne h1
  exact Prod.ext (Nat.cast_injective hx) (Nat.cast_injective hy)

lemma qPt_inj {R : ℝ} (hR : 0 < R) : Function.Injective (qPt R) := by
  intro q₁ q₂ heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
  simp only [qPt, normOn_apply, vec3_apply_1, mul_neg, mul_one, neg_inj] at h1
  have hc_pos : 0 < R / ‖vec3 (q₁.1 : ℝ) (-1) (q₁.2 : ℝ)‖ :=
    div_pos hR (norm_pos_iff.mpr (vec3_ne_zero_of_coord1 (by norm_num)))
  have hc2_ne : R / ‖vec3 (q₂.1 : ℝ) (-1) (q₂.2 : ℝ)‖ ≠ 0 := h1 ▸ hc_pos.ne'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
  simp only [qPt, normOn_apply, vec3_apply_0] at h0
  rw [h1] at h0
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
  simp only [qPt, normOn_apply, vec3_apply_2] at h2
  rw [h1] at h2
  have hx : (q₁.1 : ℝ) = (q₂.1 : ℝ) := mul_left_cancel₀ hc2_ne h0
  have hz : (q₁.2 : ℝ) = (q₂.2 : ℝ) := mul_left_cancel₀ hc2_ne h2
  exact Prod.ext (Nat.cast_injective hx) (Nat.cast_injective hz)

lemma ePt_inj {R : ℝ} (hR : 0 < R) : Function.Injective (ePt R) := by
  intro j₁ j₂ heq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
  simp only [ePt, normOn_apply, vec3_apply_2, mul_one] at h2
  have hc_pos : 0 < R / ‖vec3 (j₁ : ℝ) 0 1‖ :=
    div_pos hR (norm_pos_iff.mpr (vec3_ne_zero_of_coord2 one_ne_zero))
  have hc2_ne : R / ‖vec3 (j₂ : ℝ) 0 1‖ ≠ 0 := h2 ▸ hc_pos.ne'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
  simp only [ePt, normOn_apply, vec3_apply_0] at h0
  rw [h2] at h0
  exact Nat.cast_injective (mul_left_cancel₀ hc2_ne h0)

/-- Finite configuration on `S²(R)` of size `3 * k^3 + r` with at least `k^4` orthogonal pairs. -/
lemma exists_sphere_config_of_cube {R : ℝ} (hR : 0 < R) (k r : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
      P.card = 3 * k ^ 3 + r ∧
      (∀ x ∈ P, ‖x‖ = R) ∧
      k ^ 4 ≤ unorderedDistPairs P (Real.sqrt 2 * R) := by
  set idxP := Finset.Icc 1 k ×ˢ Finset.Icc 1 (2 * k ^ 2)
  set idxQ := Finset.Icc 1 k ×ˢ Finset.Icc 1 (k ^ 2)
  set Phat := idxP.image (pPt R)
  set Qhat := idxQ.image (qPt R)
  set Ehat := (Finset.range r).image (ePt R)
  have hPcard : Phat.card = 2 * k ^ 3 := by
    rw [Finset.card_image_of_injective _ (pPt_inj hR), Finset.card_product,
      Nat.card_Icc, Nat.card_Icc]
    have h1 : k + 1 - 1 = k := by omega
    have h2 : 2 * k ^ 2 + 1 - 1 = 2 * k ^ 2 := by omega
    rw [h1, h2]
    ring
  have hQcard : Qhat.card = k ^ 3 := by
    rw [Finset.card_image_of_injective _ (qPt_inj hR), Finset.card_product,
      Nat.card_Icc, Nat.card_Icc]
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k ^ 2 + 1 - 1 = k ^ 2 := by omega
    rw [h1, h2]
    ring
  have hEcard : Ehat.card = r := by
    rw [Finset.card_image_of_injective _ (ePt_inj hR), Finset.card_range]
  have hP_pos : ∀ x ∈ Phat, 0 < x 1 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact pPt_coord1_pos hR hp.2.1
  have hQ_neg : ∀ y ∈ Qhat, y 1 < 0 := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨q, _, rfl⟩ := hy
    exact qPt_coord1_neg hR q
  have hE_zero : ∀ z ∈ Ehat, z 1 = 0 := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨j, _, rfl⟩ := hz
    exact ePt_coord1_zero R j
  have hdisjPQ : Disjoint Phat Qhat := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    linarith [hP_pos x hxP, hQ_neg x hxQ]
  have hdisjPE : Disjoint Phat Ehat := by
    rw [Finset.disjoint_left]
    intro x hxP hxE
    linarith [hP_pos x hxP, hE_zero x hxE]
  have hdisjQE : Disjoint Qhat Ehat := by
    rw [Finset.disjoint_left]
    intro x hxQ hxE
    linarith [hQ_neg x hxQ, hE_zero x hxE]
  have hdisjPQE : Disjoint (Phat ∪ Qhat) Ehat :=
    Finset.disjoint_union_left.mpr ⟨hdisjPE, hdisjQE⟩
  set P := (Phat ∪ Qhat) ∪ Ehat
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisjPQE, Finset.card_union_of_disjoint hdisjPQ,
      hPcard, hQcard, hEcard]
    ring
  · intro x hx
    rw [Finset.mem_union, Finset.mem_union] at hx
    rcases hx with (hxP | hxQ) | hxE
    · rw [Finset.mem_image] at hxP; obtain ⟨p, _, rfl⟩ := hxP; exact pPt_norm hR p
    · rw [Finset.mem_image] at hxQ; obtain ⟨q, _, rfl⟩ := hxQ; exact qPt_norm hR q
    · rw [Finset.mem_image] at hxE; obtain ⟨j, _, rfl⟩ := hxE; exact ePt_norm hR j
  · set T := (Finset.Icc 1 k ×ˢ Finset.Icc 1 k) ×ˢ Finset.Icc 1 (k ^ 2)
    have hTcard : T.card = k ^ 4 := by
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      have h1 : k + 1 - 1 = k := by omega
      have h2 : k ^ 2 + 1 - 1 = k ^ 2 := by omega
      rw [h1, h2]
      ring
    rw [← hTcard]
    let fx : (ℕ × ℕ) × ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun t => pPt R (t.1.1, t.1.1 * t.1.2 + t.2)
    let fy : (ℕ × ℕ) × ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun t => qPt R (t.1.2, t.2)
    apply card_le_unorderedDistPairs_of_inj T P (Real.sqrt 2 * R) fx fy
    · intro t ht
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
        Finset.mem_Icc] at ht
      have hmemP : fx t ∈ Phat := by
        rw [Finset.mem_image]
        refine ⟨(t.1.1, t.1.1 * t.1.2 + t.2), ?_, rfl⟩
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        refine ⟨ht.1.1, ?_, ?_⟩
        · omega
        · have hprod : t.1.1 * t.1.2 ≤ k ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul ht.1.1.2 ht.1.2.2
          omega
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hmemP)
    · intro t ht
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
        Finset.mem_Icc] at ht
      have hmemQ : fy t ∈ Qhat := by
        rw [Finset.mem_image]
        refine ⟨(t.1.2, t.2), ?_, rfl⟩
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨ht.1.2, ht.2⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmemQ)
    · intro t ht
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
        Finset.mem_Icc] at ht
      intro heq
      have hpos : 0 < (fx t) 1 := pPt_coord1_pos hR (by omega)
      have hneg : (fy t) 1 < 0 := qPt_coord1_neg hR (t.1.2, t.2)
      rw [heq] at hpos
      linarith
    · intro t _
      apply dist_normOn_of_inner_zero hR
        (vec3_ne_zero_of_coord2 one_ne_zero)
        (vec3_ne_zero_of_coord1 (by norm_num))
      rw [inner_vec3]
      push_cast
      ring
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
        Finset.mem_Icc] at ht₁ ht₂
      have hpos1 : 0 < (fx t₁) 1 := pPt_coord1_pos hR (by omega)
      have hpos2 : 0 < (fx t₂) 1 := pPt_coord1_pos hR (by omega)
      have hneg1 : (fy t₁) 1 < 0 := qPt_coord1_neg hR (t₁.1.2, t₁.2)
      have hneg2 : (fy t₂) 1 < 0 := qPt_coord1_neg hR (t₂.1.2, t₂.2)
      have hfx_eq : fx t₁ = fx t₂ := by
        have hmem : fx t₁ ∈ ({fx t₂, fy t₂} : Finset _) := heq ▸ Finset.mem_insert_self _ _
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact h
        · rw [h] at hpos1; linarith
      have hfy_eq : fy t₁ = fy t₂ := by
        have hmem : fy t₁ ∈ ({fx t₂, fy t₂} : Finset _) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · rw [h] at hneg1; linarith
        · exact h
      have hp := pPt_inj hR hfx_eq
      have hq := qPt_inj hR hfy_eq
      have ha : t₁.1.1 = t₂.1.1 := (Prod.mk.inj hp).1
      have hu : t₁.1.2 = t₂.1.2 := (Prod.mk.inj hq).1
      have hv : t₁.2 = t₂.2 := (Prod.mk.inj hq).2
      exact Prod.ext (Prod.ext ha hu) hv

end ThreeDisjointFamilies

section CubeRootArithmetic

/-- For every `n ≥ 3`, there exists `k ≥ 1` with `3 * k^3 ≤ n < 3 * (k + 1)^3`. -/
lemma exists_max_cube_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 * k ^ 3 ≤ n ∧ n < 3 * (k + 1) ^ 3 := by
  set S := (Finset.range (n + 1)).filter (fun j => 3 * j ^ 3 ≤ n)
  have h1mem : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S id ⟨1, h1mem⟩
  rw [Finset.mem_filter, Finset.mem_range] at hkS
  have hk1 : 1 ≤ k := hkmax 1 h1mem
  refine ⟨k, hk1, hkS.2, ?_⟩
  by_contra hle
  push Not at hle
  have hk1_lt : k + 1 < n + 1 := by
    have : (k + 1) ^ 3 ≥ k + 1 := Nat.le_self_pow (by norm_num) (k + 1)
    omega
  have hk1_mem : k + 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hk1_lt, hle⟩
  have := hkmax (k + 1) hk1_mem
  simp at this

/-- Pure integer-power conversion: if `1 ≤ k` and `n < 3 * (k + 1)^3`, then
`(1 / 70) * n ^ (4 / 3) ≤ k ^ 4`. -/
lemma rpow_four_thirds_le_pow_four {n k : ℕ} (hk : 1 ≤ k) (hn : n < 3 * (k + 1) ^ 3) :
    (1 / 70 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) ≤ (k ^ 4 : ℝ) := by
  have hk2 : k + 1 ≤ 2 * k := by omega
  have hn24 : n ≤ 24 * k ^ 3 := by
    have hcube : (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left hk2 3
    have h8 : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
    omega
  have hpow12 : (n : ℝ) ^ 4 ≤ (70 * (k : ℝ) ^ 4) ^ 3 := by
    have hnat : n ^ 4 ≤ (70 * k ^ 4) ^ 3 := by
      have h1 : n ^ 4 ≤ (24 * k ^ 3) ^ 4 := Nat.pow_le_pow_left hn24 4
      have h2 : (24 * k ^ 3) ^ 4 = 331776 * k ^ 12 := by ring
      have h3 : (70 * k ^ 4) ^ 3 = 343000 * k ^ 12 := by ring
      rw [h2] at h1
      rw [h3]
      exact h1.trans (Nat.mul_le_mul_right (k ^ 12) (by norm_num))
    exact_mod_cast hnat
  have hnr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hkr : (0 : ℝ) ≤ 70 * (k : ℝ) ^ 4 := by positivity
  have hcube_lhs : ((n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hnr]
    norm_num
  have hle_70 : (n : ℝ) ^ (4 / 3 : ℝ) ≤ 70 * (k : ℝ) ^ 4 := by
    by_contra hlt
    push Not at hlt
    have h3 : (70 * (k : ℝ) ^ 4) ^ 3 < ((n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt hkr (by norm_num)
    rw [hcube_lhs] at h3
    linarith
  linarith

end CubeRootArithmetic

section MainTheorems

/-- **Erdős–Hickerson–Pach (1989) Lower Bound on Any Sphere `S²(R)` (`JSP-000492` / Erdős #605):**
For every radius `R > 0` and every `n ≥ 3`, there exists a set `P` of `n` distinct points on the
sphere of radius `R` in `ℝ³` with at least `(1 / 70) * n ^ (4 / 3)` unordered pairs at distance
`√2 * R`. -/
theorem erdos_605_sphere_radius_power {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
      P.card = n ∧
      (∀ x ∈ P, ‖x‖ = R) ∧
      (1 / 70 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) ≤ (unorderedDistPairs P (Real.sqrt 2 * R) : ℝ) := by
  obtain ⟨k, hk1, hle, hlt⟩ := exists_max_cube_le hn
  obtain ⟨P, hPcard, hPnorm, hPpairs⟩ := exists_sphere_config_of_cube hR k (n - 3 * k ^ 3)
  refine ⟨P, ?_, hPnorm, ?_⟩
  · omega
  · have hcast : (k ^ 4 : ℝ) ≤ (unorderedDistPairs P (Real.sqrt 2 * R) : ℝ) := by
      exact_mod_cast hPpairs
    exact (rpow_four_thirds_le_pow_four hk1 hlt).trans hcast

/-- **Unit-Distance Formulation (`u_{√2}(n) ≫ n^{4/3}`):**
On the sphere of radius `1 / √2` (diameter `√2`) in `ℝ³`, for every `n ≥ 3` there exist `n`
distinct points determining at least `(1 / 70) * n ^ (4 / 3)` unordered unit-distance pairs. -/
theorem erdos_605_unit_distance_diameter_sqrt2 {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
      P.card = n ∧
      (∀ x ∈ P, ‖x‖ = (Real.sqrt 2)⁻¹) ∧
      (1 / 70 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) ≤ (unorderedDistPairs P 1 : ℝ) := by
  have hR : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨P, hPcard, hPnorm, hPpairs⟩ := erdos_605_sphere_radius_power hR hn
  have hprod : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hprod] at hPpairs
  exact ⟨P, hPcard, hPnorm, hPpairs⟩

/-- **Affirmative Resolution of Erdős Problem #605 (`JSP-000492`):**
There exists a function `f : ℕ → ℝ` with `f n → ∞` as `n → ∞` such that for every `n ≥ 3`, there
exist `n` distinct points on the unit 2-sphere `S² ⊂ ℝ³` and a distance `d > 0` with at least
`f n * n` unordered pairs of points at distance `d`. -/
theorem erdos_605_main :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      ∀ n : ℕ, 3 ≤ n →
        ∃ P : Finset (EuclideanSpace ℝ (Fin 3)), ∃ d : ℝ,
          0 < d ∧ P.card = n ∧ (∀ x ∈ P, ‖x‖ = 1) ∧
          f n * (n : ℝ) ≤ (unorderedDistPairs P d : ℝ) := by
  refine ⟨fun n => (1 / 70 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ), ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    set B : ℝ := max b 0 * 70
    refine ⟨⌈B ^ 3⌉₊, fun n hn => ?_⟩
    have hB_nn : 0 ≤ B := by positivity
    have hB3_le : B ^ 3 ≤ (n : ℝ) := (Nat.le_ceil (B ^ 3)).trans (by exact_mod_cast hn)
    have hnr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hnr]
      norm_num
    have hB_le : B ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      by_contra hlt
      push Not at hlt
      have h3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < B ^ 3 :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hnr _) (by norm_num)
      rw [hcube] at h3
      linarith
    have hb_le : b ≤ max b 0 := le_max_left b 0
    dsimp only [B] at hB_le
    linarith
  · intro n hn
    obtain ⟨P, hPcard, hPnorm, hPpairs⟩ := erdos_605_sphere_radius_power one_pos hn
    refine ⟨P, Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), hPcard, hPnorm, ?_⟩
    rw [mul_one] at hPpairs
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
      calc (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)
          = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 / 3 : ℝ) + 1) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (4 / 3 : ℝ) := by norm_num
    calc (1 / 70 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)
        = (1 / 70 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)) := by ring
      _ = (1 / 70 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by rw [hpow]
      _ ≤ (unorderedDistPairs P (Real.sqrt 2) : ℝ) := hPpairs

end MainTheorems

end Erdos605
