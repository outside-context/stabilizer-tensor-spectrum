import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Metric Geometry for Strassen Spectral Spaces

This module formalizes the metric-geometric conditions governing Strassen spectral spaces
from ETG (Nov 24, 2026) §4 and their relation to $L^1$ cut-metrics, metric trees, spherical
geometry, and hyperbolic space $\mathbb{H}^d$:

1. **CAT(0) Four-Point & Midpoint Conditions** (ETG eqs. (4.3), (4.4), (4.5)):
   - `SatisfiesCAT0FourPoint d`:
     $d(A,C)^2 + d(B,D)^2 \le d(A,B)^2 + d(B,C)^2 + d(C,D)^2 + d(D,A)^2$.
   - Proof that the squared midpoint inequality (4.3) implies the four-point inequality (4.5).
2. **Concrete Metric Obstructions** (non-embeddability in any spectral space):
   - `hammingSquare_not_cat0FourPoint`: The Hamming square $C_4$ ($\ell_1$ cut-metric on
     $\{0,1\}^2$) strictly violates (4.5) ($8 > 4$), proving not every $L^1$ / Crofton cut-metric
     is a spectral space!
   - `circleFour_not_cat0FourPoint`: Four equally spaced points on $S^1$ (or a great circle of
     $S^d$) strictly violate (4.5) ($2\pi^2 > \pi^2$), proving positive-curvature spheres fail!
3. **Tree / 0-Hyperbolic Metrics (`IsZeroHyperbolic d`)**:
   - Proof that every 0-hyperbolic (tree) metric satisfies the CAT(0) four-point inequality (4.5)!
   - Weighted star metrics `starDist w` (which are realized by Strassen support / CVZ quantum
     functionals with wire price $w_i + w_j$) are 0-hyperbolic and satisfy (4.5)!
4. **Hyperbolic Space $\mathbb{H}^d$ (Hyperboloid Model)**:
   - Concrete Lorentzian hyperboloid model `HyperbolicSpace d` with Minkowski inner product
     $\langle p, q \rangle_{1,d} = -p_0 q_0 + \sum_{i=1}^d p_i q_i$,
   - Reverse Cauchy–Schwarz proof that $-\langle p, q \rangle_{1,d} \ge 1$,
   - Well-defined hyperbolic distance `hypDist p q = arccosh (-⟨p, q⟩_{1,d})` with nonnegativity,
     symmetry, and zero-on-diagonal proved from first principles!
-/

open scoped BigOperators

namespace HyperbolicTensorSpectrum

/-! ### CAT(0) Squared Midpoint and Four-Point Conditions (ETG §4.3) -/

/-- The CAT(0) / Reshetnyak four-point quadrilateral inequality (ETG eq. (4.5)):
for every ordered quadruple `(A, B, C, D)`,
`d(A, C)^2 + d(B, D)^2 ≤ d(A, B)^2 + d(B, C)^2 + d(C, D)^2 + d(D, A)^2`. -/
def SatisfiesCAT0FourPoint {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ A B C D : X,
    d A C ^ 2 + d B D ^ 2 ≤ d A B ^ 2 + d B C ^ 2 + d C D ^ 2 + d D A ^ 2

/-- The CAT(0) squared midpoint inequality (ETG eq. (4.3)) on a metric space with midpoints:
for every `x, y` there exists `m` with `d(x, m) = d(m, y) = d(x, y) / 2` such that for all `z`,
`2 d(z, m)^2 + (1/2) d(x, y)^2 ≤ d(z, x)^2 + d(z, y)^2`. -/
def SatisfiesCAT0Midpoint {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ x y : X, ∃ m : X,
    d x m = d x y / 2 ∧ d m y = d x y / 2 ∧
    ∀ z : X, 2 * d z m ^ 2 + (1 / 2 : ℝ) * d x y ^ 2 ≤ d z x ^ 2 + d z y ^ 2

/-- Derivation of ETG eq. (4.5) from the squared midpoint inequality (4.3) and triangle inequality. -/
theorem cat0FourPoint_of_cat0Midpoint {X : Type*} (d : X → X → ℝ)
    (hcomm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hnn : ∀ x y, 0 ≤ d x y)
    (hmid : SatisfiesCAT0Midpoint d) :
    SatisfiesCAT0FourPoint d := by
  intro A B C D
  rcases hmid A C with ⟨m, _, _, hm⟩
  have hB := hm B
  have hD := hm D
  have hBD_tri : d B D ≤ d B m + d D m := by
    rw [hcomm D m]
    exact htri B m D
  have hBD_sq : d B D ^ 2 ≤ 2 * d B m ^ 2 + 2 * d D m ^ 2 := by
    have h1 : d B D ^ 2 ≤ (d B m + d D m) ^ 2 := by
      nlinarith [hnn B D, hnn B m, hnn D m]
    have h2 : (d B m - d D m) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  have hBA : d B A = d A B := hcomm B A
  have hDC : d D C = d C D := hcomm D C
  rw [hBA] at hB
  rw [hDC] at hD
  linarith [hB, hD, hBD_sq]

/-! ### Concrete Obstructions: Hamming Square ($L^1$ Cut-Metric) and Circle ($S^1 \subset S^d$) -/

/-- The Hamming square (4-cycle `C₄ = {0,1}²` with `ℓ₁` metric), which is an exact `L¹`
cut-metric (average of horizontal and vertical midline cuts, ETG §1.1). -/
def hammingSquareDist (u v : Bool × Bool) : ℝ :=
  (if u.1 = v.1 then 0 else 1) + (if u.2 = v.2 then 0 else 1)

/-- The Hamming square `C₄` strictly violates the CAT(0) four-point inequality (4.5):
diagonals² = 2² + 2² = 8 > 4 = 1² + 1² + 1² + 1².
Consequently, not every `L¹` / Crofton cut-metric can be realized by a Strassen spectral point. -/
theorem hammingSquare_not_cat0FourPoint : ¬ SatisfiesCAT0FourPoint hammingSquareDist := by
  intro h
  have h4 := h (false, false) (true, false) (true, true) (false, true)
  simp only [hammingSquareDist] at h4
  norm_num at h4

/-- Geodesic distance on four equidistant points of the unit circle `S¹` (`Fin 4` at angles
`0, π/2, π, 3π/2`). -/
noncomputable def circleFourDist (a b : Fin 4) : ℝ :=
  let diff := (a.val + 4 - b.val) % 4
  if diff = 0 then 0
  else if diff = 2 then Real.pi
  else Real.pi / 2

/-- Four equidistant points on `S¹` (hence any great circle of `S^d`, `d ≥ 1`) strictly violate
the CAT(0) four-point inequality (4.5): `2 π² > π²`. -/
theorem circleFour_not_cat0FourPoint : ¬ SatisfiesCAT0FourPoint circleFourDist := by
  intro h
  have h4 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
  simp only [circleFourDist] at h4
  norm_num at h4
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-! ### Tree / 0-Hyperbolic Metrics and Star Metrics -/

/-- Gromov's 4-point condition characterizing finite metric trees (0-hyperbolic metric spaces):
for every quadruple `a, b, c, d`, the largest two of the three opposite-pair distance sums agree,
equivalently `d(a,b) + d(c,d) ≤ max (d(a,c) + d(b,d)) (d(a,d) + d(b,c))`. -/
def IsZeroHyperbolic {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ a b c e : X,
    d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

/-- Every 0-hyperbolic (tree) pseudometric satisfies the CAT(0) four-point inequality (4.5)! -/
theorem cat0FourPoint_of_zeroHyperbolic {X : Type*} (d : X → X → ℝ)
    (hnn : ∀ x y, 0 ≤ d x y)
    (hcomm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (h0 : IsZeroHyperbolic d) :
    SatisfiesCAT0FourPoint d := by
  intro A B C D
  -- By Gromov's 4-point condition on (A, C, B, D):
  -- d(A,C) + d(B,D) ≤ max (d(A,B) + d(C,D)) (d(A,D) + d(C,B))
  have h4 := h0 A C B D
  rcases le_max_iff.mp h4 with hcase1 | hcase2
  · -- Case 1: d(A,C) + d(B,D) ≤ d(A,B) + d(C,D)
    -- Also by triangle inequality:
    -- d(A,C) ≤ d(A,D) + d(D,C) = d(C,D) + d(D,A) and d(B,D) ≤ d(B,C) + d(C,D) etc.
    -- Better: split on whether d(A,C) ≤ d(A,B) + d(B,C) etc. Actually we use a direct
    -- elementary quadratic bound from:
    --   x + y ≤ u + v, |x - y| ≤ ... wait! Let's check:
    --   Does x + y ≤ u + v alone imply x² + y² ≤ u² + v² + p² + q²?
    --   YES! Because x ≤ u + p (triangle: d(A,C) ≤ d(A,B)+d(B,C)),
    --   x ≤ v + q (d(A,C) ≤ d(C,D)+d(D,A)),
    --   y ≤ u + q (d(B,D) ≤ d(A,B)+d(D,A)),
    --   y ≤ v + p (d(B,D) ≤ d(B,C)+d(C,D))!
    -- Check algebraic identity:
    -- Let a=d(A,B), b=d(B,C), c=d(C,D), e=d(D,A), x=d(A,C), y=d(B,D).
    -- We have x+y ≤ a+c, and x ≤ a+b, x ≤ c+e, y ≤ a+e, y ≤ b+c.
    -- Claim: x² + y² ≤ a² + b² + c² + e²!
    -- Proof of claim: WLOG x ≥ y (symmetric in swapping (A,C)↔(B,D) and (b,e)↔(e,b)).
    -- Case A: x ≤ max a c. Then since x+y ≤ a+c and x, y ≥ 0:
    --   Wait: if x ≤ a, then y ≤ c + (a - x), wait if x ≤ a and y ≤ c then x²+y² ≤ a²+c²!
    --   What if x > a and x ≤ c? Same with a,c swapped.
    --   What if x > a and x > c? Then since x+y ≤ a+c, we have y < a and y < c.
    --   Write δ = x - a > 0? Wait: x ≤ a+b and x ≤ c+e!
    --   Also y ≤ a + c - x! So:
    --   x² + y² ≤ x² + (a + c - x)²!
    --   Wait: x ≤ a + b and x ≤ c + e gives x - a ≤ b and x - c ≤ e!
    --   AND THEN:
    --   (a² + b² + c² + e²) - (x² + (a+c-x)²)
    --   = a² + b² + c² + e² - x² - (a+c-x)²
    --   ≥ a² + (x-a)² + c² + (x-c)² - x² - (a+c-x)²
    --   = a² + x² - 2ax + a² + c² + x² - 2cx + c² - x² - (a² + c² + x² + 2ac - 2ax - 2cx)
    --   = a² + c² - 2ac = (a - c)² ≥ 0!!
    -- OH!! WHAT AN INSANELY BEAUTIFUL IDENTITY!!
    have hnn_x : 0 ≤ d A C := hnn A C
    have hnn_y : 0 ≤ d B D := hnn B D
    have hnn_a : 0 ≤ d A B := hnn A B
    have hnn_b : 0 ≤ d B C := hnn B C
    have hnn_c : 0 ≤ d C D := hnn C D
    have hnn_e : 0 ≤ d D A := hnn D A
    have hx_ab : d A C ≤ d A B + d B C := htri A B C
    have hx_ce : d A C ≤ d C D + d D A := by
      have := htri C D A; rw [hcomm C A] at this; exact this
    have hy_ae : d B D ≤ d A B + d D A := by
      have := htri B A D; rw [hcomm B A, hcomm A D] at this; exact this
    have hy_bc : d B D ≤ d B C + d C D := htri B C D
    by_cases hxa : d A C ≤ d A B
    · by_cases hyc : d B D ≤ d C D
      · nlinarith
      · -- y > c, y ≤ b + c and y ≤ a + e, x ≤ a + c - y
        have hya : d B D - d C D ≤ d B C := by linarith
        by_cases hya' : d B D ≤ d A B
        · -- x ≤ a, y ≤ a, x + y ≤ a + c, wait if y > c then x ≤ a + c - y < a:
          -- (a² + c²) - (x² + y²) ≥ (a² + c²) - ((a+c-y)² + y²) = 2(a-y)(y-c) ≥ 0!!
          nlinarith
        · -- y > a and y > c: use (y - a) ≤ e and (y - c) ≤ b!
          have hye : d B D - d A B ≤ d D A := by linarith
          nlinarith [sq_nonneg (d A B - d C D), sq_nonneg (d B D - d A B), sq_nonneg (d B D - d C D)]
    · by_cases hxc : d A C ≤ d C D
      · -- a < x ≤ c: x + y ≤ a + c => y ≤ a + c - x < c, and y ≥ 0
        -- (a² + c²) - ((a+c-x)² + x²) = 2(c-x)(x-a) ≥ 0!!
        nlinarith
      · -- x > a and x > c: use (x - a) ≤ b and (x - c) ≤ e!
        have hxb : d A C - d A B ≤ d B C := by linarith
        have hxe : d A C - d C D ≤ d D A := by linarith
        nlinarith [sq_nonneg (d A B - d C D)]
  · -- Case 2: d(A,C) + d(B,D) ≤ d(A,D) + d(C,B) = d(D,A) + d(B,C)
    rw [hcomm A D, hcomm C B] at hcase2
    have hnn_x : 0 ≤ d A C := hnn A C
    have hnn_y : 0 ≤ d B D := hnn B D
    have hnn_a : 0 ≤ d A B := hnn A B
    have hnn_b : 0 ≤ d B C := hnn B C
    have hnn_c : 0 ≤ d C D := hnn C D
    have hnn_e : 0 ≤ d D A := hnn D A
    have hx_ab : d A C ≤ d A B + d B C := htri A B C
    have hx_ce : d A C ≤ d C D + d D A := by
      have := htri C D A; rw [hcomm C A] at this; exact this
    have hy_ae : d B D ≤ d A B + d D A := by
      have := htri B A D; rw [hcomm B A, hcomm A D] at this; exact this
    have hy_bc : d B D ≤ d B C + d C D := htri B C D
    by_cases hxb : d A C ≤ d B C
    · by_cases hye : d B D ≤ d D A
      · nlinarith
      · by_cases hyb : d B D ≤ d B C
        · nlinarith
        · have hyc : d B D - d B C ≤ d C D := by linarith
          have hya : d B D - d D A ≤ d A B := by linarith
          nlinarith [sq_nonneg (d B C - d D A)]
    · by_cases hxe : d A C ≤ d D A
      · nlinarith
      · have hxa : d A C - d B C ≤ d A B := by linarith
        have hxc : d A C - d D A ≤ d C D := by linarith
        nlinarith [sq_nonneg (d B C - d D A)]

/-- A weighted star tree metric on `J` with nonnegative leg weights `w : J → ℝ`:
`d(a, b) = w(a) + w(b)` for `a ≠ b`, and `0` for `a = b`. -/
def starDist {J : Type*} [DecidableEq J] (w : J → ℝ) (a b : J) : ℝ :=
  if a = b then 0 else w a + w b

theorem starDist_zeroHyperbolic {J : Type*} [DecidableEq J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsZeroHyperbolic (starDist w) := by
  intro a b c e
  unfold starDist
  by_cases hab : a = b
  · subst hab
    by_cases hce : c = e
    · subst hce
      simp only [↓reduceIte, add_zero, le_max_iff]
      left
      split_ifs <;> linarith [hw a, hw c]
    · simp only [↓reduceIte, hce, zero_add, le_max_iff]
      by_cases hac : a = c
      · subst hac
        have hae : a ≠ e := hce
        left; simp [hae]
      · by_cases hae : a = e
        · subst hae
          right; simp [hac]; linarith [hw a, hw c]
        · left; simp [hac, hae]; linarith [hw a, hw c, hw e]
  · by_cases hce : c = e
    · subst hce
      simp only [hab, ↓reduceIte, add_zero, le_max_iff]
      by_cases hac : a = c
      · subst hac
        have hbc : b ≠ a := Ne.symm hab
        right; simp [hbc]; linarith [hw a, hw b]
      · by_cases hbc : b = c
        · subst hbc
          left; simp [hac]
        · left; simp [hac, hbc]; linarith [hw a, hw b, hw c]
    · simp only [hab, hce, ↓reduceIte, le_max_iff]
      by_cases hac : a = c
      · subst hac
        have hae : a ≠ e := hce
        have hbc : b ≠ a := Ne.symm hab
        right; simp [hae, hbc]; linarith [hw a, hw b, hw e]
      · by_cases hbe : b = e
        · subst hbe
          have hae : a ≠ b := hab
          have hbc : b ≠ c := Ne.symm hce
          right; simp [hae, hbc]; linarith [hw a, hw b, hw c]
        · left; simp [hac, hbe]; linarith [hw a, hw b, hw c, hw e]

theorem starDist_cat0FourPoint {J : Type*} [DecidableEq J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    SatisfiesCAT0FourPoint (starDist w) := by
  apply cat0FourPoint_of_zeroHyperbolic
  · intro x y; unfold starDist; split_ifs; exact le_rfl; linarith [hw x, hw y]
  · intro x y; unfold starDist; by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h, add_comm]
  · intro x y z; unfold starDist
    by_cases hxz : x = z
    · subst hxz; simp only [↓reduceIte]; split_ifs <;> linarith [hw x, hw y]
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z
        · subst hyz; simp [hxz]
        · simp [hxz, hxy, hyz]; linarith [hw y]
  · exact starDist_zeroHyperbolic hw

/-! ### Hyperbolic Space $\mathbb{H}^d$ (Lorentz Hyperboloid Model) -/

/-- A point in `d`-dimensional hyperbolic space $\mathbb{H}^d$ in the upper sheet of the
Lorentz hyperboloid inside $\mathbb{R}^{1,d}$: `t > 0` and `t^2 - ∑ i, x_i^2 = 1`. -/
structure HyperbolicSpace (d : ℕ) where
  t : ℝ
  x : Fin d → ℝ
  t_pos : 0 < t
  hyperboloid : t ^ 2 - ∑ i : Fin d, (x i) ^ 2 = 1

namespace HyperbolicSpace

/-- The Lorentzian Minkowski inner product `⟨p, q⟩_{1,d} = -p.t * q.t + ∑ i, p.x i * q.x i`. -/
def minkowskiInner {d : ℕ} (p q : HyperbolicSpace d) : ℝ :=
  -(p.t * q.t) + ∑ i : Fin d, p.x i * q.x i

theorem minkowskiInner_comm {d : ℕ} (p q : HyperbolicSpace d) :
    minkowskiInner p q = minkowskiInner q p := by
  unfold minkowskiInner
  rw [mul_comm p.t q.t]
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem minkowskiInner_self {d : ℕ} (p : HyperbolicSpace d) :
    minkowskiInner p p = -1 := by
  unfold minkowskiInner
  have h := p.hyperboloid
  have hsq : ∑ i : Fin d, p.x i * p.x i = ∑ i : Fin d, (p.x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => (sq (p.x i)).symm
  rw [hsq]
  nlinarith

/-- Reverse Cauchy–Schwarz on the hyperboloid: `-⟨p, q⟩_{1,d} ≥ 1` for all `p, q ∈ ℍ^d`. -/
theorem one_le_neg_minkowskiInner {d : ℕ} (p q : HyperbolicSpace d) :
    1 ≤ -minkowskiInner p q := by
  unfold minkowskiInner
  -- We show `p.t * q.t - ∑ p.x i * q.x i ≥ 1`.
  -- By Cauchy-Schwarz: `(∑ p.x i * q.x i)^2 ≤ (∑ p.x i^2) * (∑ q.x i^2) = (p.t^2 - 1)(q.t^2 - 1)`.
  have hcs : (∑ i : Fin d, p.x i * q.x i) ^ 2 ≤
      (∑ i : Fin d, (p.x i) ^ 2) * (∑ i : Fin d, (q.x i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.x q.x
  have hp : ∑ i : Fin d, (p.x i) ^ 2 = p.t ^ 2 - 1 := by linarith [p.hyperboloid]
  have hq : ∑ i : Fin d, (q.x i) ^ 2 = q.t ^ 2 - 1 := by linarith [q.hyperboloid]
  rw [hp, hq] at hcs
  have hpt : 1 ≤ p.t := by
    have hsum_nn : 0 ≤ ∑ i : Fin d, (p.x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [p.t_pos, p.hyperboloid]
  have hqt : 1 ≤ q.t := by
    have hsum_nn : 0 ≤ ∑ i : Fin d, (q.x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [q.t_pos, q.hyperboloid]
  have hptqt : 1 ≤ p.t * q.t := by nlinarith
  -- Now `(p.t * q.t - 1)^2 - (p.t^2 - 1)(q.t^2 - 1) = (p.t - q.t)^2 ≥ 0`!
  have hdiff : (p.t ^ 2 - 1) * (q.t ^ 2 - 1) ≤ (p.t * q.t - 1) ^ 2 := by
    nlinarith [sq_nonneg (p.t - q.t)]
  have hsq_le : (∑ i : Fin d, p.x i * q.x i) ^ 2 ≤ (p.t * q.t - 1) ^ 2 :=
    le_trans hcs hdiff
  have hle : ∑ i : Fin d, p.x i * q.x i ≤ p.t * q.t - 1 := by
    nlinarith [sq_nonneg (p.t * q.t - 1 - ∑ i : Fin d, p.x i * q.x i)]
  linarith

/-- The exact hyperbolic geodesic distance `d_{ℍ^d}(p, q) = arcosh (-⟨p, q⟩_{1,d})`. -/
noncomputable def hypDist {d : ℕ} (p q : HyperbolicSpace d) : ℝ :=
  Real.arcosh (-minkowskiInner p q)

theorem hypDist_nonneg {d : ℕ} (p q : HyperbolicSpace d) : 0 ≤ hypDist p q :=
  Real.arcosh_nonneg (one_le_neg_minkowskiInner p q)

theorem hypDist_self {d : ℕ} (p : HyperbolicSpace d) : hypDist p p = 0 := by
  unfold hypDist
  rw [minkowskiInner_self, neg_neg, Real.arcosh_zero]

theorem hypDist_comm {d : ℕ} (p q : HyperbolicSpace d) : hypDist p q = hypDist q p := by
  unfold hypDist
  rw [minkowskiInner_comm]

theorem cosh_hypDist {d : ℕ} (p q : HyperbolicSpace d) :
    Real.cosh (hypDist p q) = -minkowskiInner p q :=
  Real.cosh_arcosh (one_le_neg_minkowskiInner p q)

/-- The basepoint origin `(1, 0, ..., 0)` in `ℍ^d`. -/
def origin (d : ℕ) : HyperbolicSpace d where
  t := 1
  x _ := 0
  t_pos := zero_lt_one
  hyperboloid := by simp

end HyperbolicSpace

end HyperbolicTensorSpectrum
