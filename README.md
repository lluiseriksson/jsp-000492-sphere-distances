# JSP-000492 (Erdős Problem #605) — Superlinear Repeated Distances on the 2-Sphere in Lean 4

Clean-room, kernel-verified Lean `v4.31.0` formalization of the affirmative resolution of **Erdős Problem #605** (`JSP-000492`), originally posed by Paul Erdős (1985) following Leo Moser and solved by **Paul Erdős, Dean Hickerson, and János Pach** (1989).

## Mathematical Statement

> *Is there some function $f(n) \to \infty$ as $n \to \infty$ such that there exist $n$ distinct points on the surface of a two-dimensional sphere with at least $f(n) \cdot n$ many pairs of points whose distances are the same?*

Answer: **Yes**, with optimal exponent $\Omega(n^{4/3})$ for orthogonal pairs (distance $\sqrt{2} R$ on the sphere $S^2(R)$ of radius $R > 0$, or unit distance on the sphere of radius $1/\sqrt{2}$, diameter $\sqrt{2}$).

## Formalized Target Theorems

All target theorems are exported in `Jsp000492.Main` (re-exported by root `Jsp000492`):

- `Erdos605.erdos_605_sphere_radius_power`: for every radius $R > 0$ and every $n \ge 3$, there exist $n$ distinct points on $S^2(R) \subset \mathbb{R}^3$ with at least $\frac{1}{70} n^{4/3}$ unordered pairs at distance $\sqrt{2} R$.
- `Erdos605.erdos_605_unit_distance_diameter_sqrt2`: for every $n \ge 3$, there exist $n$ distinct points on the sphere of radius $1/\sqrt{2}$ (diameter $\sqrt{2}$) with at least $\frac{1}{70} n^{4/3}$ unordered unit-distance pairs ($u_{\sqrt{2}}(n) \gg n^{4/3}$).
- `Erdos605.erdos_605_main`: there exists $f : \mathbb{N} \to \mathbb{R}$ with $f(n) \to \infty$ such that every $n \ge 3$ admits $n$ distinct points on the unit 2-sphere $S^2 \subset \mathbb{R}^3$ and a distance $d > 0$ with at least $f(n) \cdot n$ unordered pairs at distance $d$.

## Construction Overview

For any $n \ge 3$, let $k \ge 1$ be maximal with $3 k^3 \le n$, and $r = n - 3 k^3$. Project three integer-coordinate families radially onto $S^2(R)$:
- $\hat{P} = \{ \mathrm{normOn}_R(a, b, 1) : 1 \le a \le k,\; 1 \le b \le 2 k^2 \}$ ($2 k^3$ points, $y > 0$),
- $\hat{Q} = \{ \mathrm{normOn}_R(u, -1, v) : 1 \le u \le k,\; 1 \le v \le k^2 \}$ ($k^3$ points, $y < 0$),
- $\hat{E} = \{ \mathrm{normOn}_R(j, 0, 1) : 0 \le j < r \}$ ($r$ padding points, $y = 0$).

The three sets are pairwise disjoint by the sign of their second coordinate, have total cardinality $n$, and every triple $(a, u, v) \in [1, k] \times [1, k] \times [1, k^2]$ yields $b = a u + v \in [1, 2 k^2]$ with $(a, b, 1) \cdot (u, -1, v) = 0$, giving $k^4 \ge \frac{1}{70} n^{4/3}$ distinct unordered pairs at distance $\sqrt{2} R$.

## Verification

- **Toolchain:** `leanprover/lean4:v4.31.0` with official `mathlib` `v4.31.0` only.
- **Command:** `lake build && lake env lean Jsp000492/Audit.lean`
- **Axioms:** strictly standard `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Attribution & Disclosure

- **Original problem:** Paul Erdős (1985), [Er85] (after Leo Moser).
- **Mathematical solution:** P. Erdős, D. Hickerson, and J. Pach, [EHP89] *A problem of Leo Moser about repeated distances on the sphere*, Amer. Math. Monthly 96(7) (1989), 569–575.
- **Lean 4 formalization:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`), developed with transparent AI assistance (Google Antigravity). Code is MIT-licensed; documentation is CC-BY-4.0.
