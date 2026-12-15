import HyperbolicTensorSpectrum.MetricGeometry
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Metric Witnesses for Open Book $B_3 = \mathbb{R} \times_{\ell_2} K_{1,3}$ and Flat Cone $C_{5\pi/2}$

Machine-verifies the exact finite metric witnesses in the open book $B_3$
and flat cone $C_{5\pi/2}$:

1. **5-point $K_{2,3}$ Pentagonal Hypermetric Inequality for ALL $\ell_1$ & Cut-Cone Metrics**:
   - `pentagonalForm_real_nonneg`: for ALL `x : Fin 5 → ℝ`, `0 ≤ pentagonalForm (fun i j => |x i - x j|)`
     (proved in 10 lines via 3 triangle inequalities after ordering the middle of `{x 2, x 3, x 4}`!).
   - `pentagonalForm_l1_nonneg`: holds for EVERY finite-dimensional `ℓ₁(Fin N)` embedding.
   - `pentagonalForm_cutCone_nonneg`: holds for EVERY nonnegative finite superposition of cut-metrics.
2. **Exact Non-$L^1$ / Non-Cut-Cone Witness in Open Book $B_3 = \mathbb{R} \times_{\ell_2} K_{1,3}$**:
   - `b3_pentagonal_neg`: on the 5-point witness `b3Five`,
     `pentagonalForm dB3 = 3 * √2 - 2 * √5 < 0`!
   - `b3_not_embeddable_in_l1` and `b3_not_in_cutCone`: rules out ANY isometric embedding of $B_3$
     into $\ell_1^N$ or any positive cut-metric superposition (ruling out Crofton cut measures!).
3. **Exact Non-Hilbert & Non-Tree Witnesses for $B_3$ and $C_{5\pi/2}$**:
   - `b3_not_hilbert`: Schoenberg Gram sum `= -3 < 0` (no isometric embedding into any real inner product space).
   - `b3_not_zeroHyperbolic`: `4 > 2√2` (not a metric tree).
   - `c5pi2_not_hilbert`: Schoenberg Gram sum `= -5 < 0`.
   - `c5pi2_not_zeroHyperbolic`: `4 > 2 + √2`.
4. **Global Non-Negative-Type Obstruction on $B_3 = \mathbb{R} \times_{\ell_2} K_{1,3}$ (128-point witness)**:
   - `b3_negType_128_pos`: At `N = 32` spine groups (`128` points at spine coordinates `2j`, weights `(-3, 1, 1, 1)`),
     the exact negative-type quadratic form satisfies `9.032 ≤ Q(32)` (in particular `0 < Q(32)`).
   - `b3_not_negative_type`: `¬ IsNegativeType dB3` (the full open book $B_3$ is NOT of negative type!).
   - `b3_sqrt_not_hilbert`: `(B_3, √dB3)` does NOT embed isometrically into ANY real inner-product / Hilbert space!
-/

open scoped BigOperators

namespace HyperbolicTensorSpectrum

namespace OpenBookB3Witness

/-! ### 1. The $K_{2,3}$ Pentagonal Hypermetric Form -/

/-- The `K_{2,3}` pentagonal hypermetric linear form on a 5-point distance matrix `d`:
`∑_{a ∈ {0,1}, b ∈ {2,3,4}} d(a,b) - d(0,1) - (d(2,3) + d(2,4) + d(3,4))`. -/
def pentagonalForm (d : Fin 5 → Fin 5 → ℝ) : ℝ :=
  (d 0 2 + d 0 3 + d 0 4 + d 1 2 + d 1 3 + d 1 4) -
  (d 0 1 + d 2 3 + d 2 4 + d 3 4)

/-- 1D `K_{2,3}` pentagonal inequality: for ANY 5 real numbers `x : Fin 5 → ℝ`,
`0 ≤ pentagonalForm (fun i j => |x i - x j|)`. -/
theorem pentagonalForm_real_nonneg (x : Fin 5 → ℝ) :
    0 ≤ pentagonalForm (fun i j => |x i - x j|) := by
  have hmid : ∀ a b c d e : ℝ, c ≤ d → d ≤ e →
      |a - b| + (|c - d| + |c - e| + |d - e|) ≤
      |a - c| + |a - d| + |a - e| + |b - c| + |b - d| + |b - e| := by
    intro a b c d e hcd hde
    have hce : c ≤ e := le_trans hcd hde
    have h1 : |c - d| = d - c := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcd)]
    have h2 : |d - e| = e - d := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hde)]
    have h3 : |c - e| = e - c := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hce)]
    have ht1 : |c - e| ≤ |c - a| + |a - e| := abs_sub_le c a e
    have ht2 : |c - e| ≤ |c - b| + |b - e| := abs_sub_le c b e
    have ht3 : |a - b| ≤ |a - d| + |d - b| := abs_sub_le a d b
    rw [abs_sub_comm c a] at ht1
    rw [abs_sub_comm c b] at ht2
    rw [abs_sub_comm d b] at ht3
    linarith
  unfold pentagonalForm
  -- Order `x 2, x 3, x 4` by 3 comparisons (`le_total`)!
  rcases le_total (x 2) (x 3) with h23 | h32
  · rcases le_total (x 3) (x 4) with h34 | h43
    · have := hmid (x 0) (x 1) (x 2) (x 3) (x 4) h23 h34; linarith
    · rcases le_total (x 2) (x 4) with h24 | h42
      · have := hmid (x 0) (x 1) (x 2) (x 4) (x 3) h24 h43
        rw [abs_sub_comm (x 4) (x 3)] at this; linarith
      · have := hmid (x 0) (x 1) (x 4) (x 2) (x 3) h42 h23
        rw [abs_sub_comm (x 4) (x 2), abs_sub_comm (x 4) (x 3)] at this; linarith
  · rcases le_total (x 2) (x 4) with h24 | h42
    · have := hmid (x 0) (x 1) (x 3) (x 2) (x 4) h32 h24
      rw [abs_sub_comm (x 3) (x 2)] at this; linarith
    · rcases le_total (x 3) (x 4) with h34 | h43
      · have := hmid (x 0) (x 1) (x 3) (x 4) (x 2) h34 h42
        rw [abs_sub_comm (x 3) (x 2), abs_sub_comm (x 4) (x 2)] at this; linarith
      · have := hmid (x 0) (x 1) (x 4) (x 3) (x 2) h43 h32
        rw [abs_sub_comm (x 4) (x 3), abs_sub_comm (x 4) (x 2), abs_sub_comm (x 3) (x 2)] at this
        linarith

/-- Any finite-dimensional `ℓ₁` metric (`∑ m : Fin N, |φ i m - φ j m|`) satisfies `0 ≤ pentagonalForm`. -/
theorem pentagonalForm_l1_nonneg {N : ℕ} (φ : Fin 5 → Fin N → ℝ) :
    0 ≤ pentagonalForm (fun i j => ∑ m : Fin N, |φ i m - φ j m|) := by
  have hlin : pentagonalForm (fun i j => ∑ m : Fin N, |φ i m - φ j m|) =
      ∑ m : Fin N, pentagonalForm (fun i j => |φ i m - φ j m|) := by
    unfold pentagonalForm
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlin]
  exact Finset.sum_nonneg fun m _ => pentagonalForm_real_nonneg (fun i => φ i m)

/-- Any cut-metric `δ_S(i, j) = 1[S i ≠ S j]` satisfies `0 ≤ pentagonalForm δ_S`. -/
theorem pentagonalForm_cut_nonneg (S : Fin 5 → Bool) :
    0 ≤ pentagonalForm (fun i j => if S i ≠ S j then (1 : ℝ) else 0) := by
  have h1 : ∀ i j : Fin 5,
      (if S i ≠ S j then (1 : ℝ) else 0) =
        |(if S i then (1 : ℝ) else 0) - (if S j then (1 : ℝ) else 0)| := by
    intro i j; cases S i <;> cases S j <;> norm_num
  simp_rw [h1]
  exact pentagonalForm_real_nonneg (fun i => if S i then 1 else 0)

/-- Any nonnegative finite superposition of cut-metrics (i.e., any point in `CUT_5`) satisfies
`0 ≤ pentagonalForm d`. -/
theorem pentagonalForm_cutCone_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ α, 0 ≤ w α) (S : ι → Fin 5 → Bool) :
    0 ≤ pentagonalForm (fun i j => ∑ α : ι, w α * (if S α i ≠ S α j then (1 : ℝ) else 0)) := by
  have hlin :
      pentagonalForm (fun i j => ∑ α : ι, w α * (if S α i ≠ S α j then (1 : ℝ) else 0)) =
      ∑ α : ι, w α * pentagonalForm (fun i j => if S α i ≠ S α j then (1 : ℝ) else 0) := by
    unfold pentagonalForm
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
  rw [hlin]
  exact Finset.sum_nonneg fun α _ => mul_nonneg (hw α) (pentagonalForm_cut_nonneg (S α))

/-! ### 2. Open Book $B_3 = \mathbb{R} \times_{\ell_2} K_{1,3}$ -/

/-- A point in the open book `B₃ = ℝ ×_{ℓ₂} K₁,₃`: spine coordinate `x`, page `sheet : Fin 3`,
and radial distance `t ≥ 0` from the spine. -/
structure B3Point where
  x : ℝ
  sheet : Fin 3
  t : ℝ
  ht : 0 ≤ t

/-- Exact geodesic distance in the open book `B₃ = ℝ ×_{ℓ₂} K₁,₃`:
`√((x - x')² + (t - t')²)` on the same page, `√((x - x')² + (t + t')²)` on different pages. -/
noncomputable def dB3 (p q : B3Point) : ℝ :=
  Real.sqrt ((p.x - q.x) ^ 2 + (if p.sheet = q.sheet then (p.t - q.t) ^ 2 else (p.t + q.t) ^ 2))

private theorem sqrt_add_sq_triangle (a1 a2 b1 b2 : ℝ) :
    Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
  have ha : 0 ≤ a1 ^ 2 + a2 ^ 2 := by positivity
  have hb : 0 ≤ b1 ^ 2 + b2 ^ 2 := by positivity
  have hL : 0 ≤ Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) := Real.sqrt_nonneg _
  have hR : 0 ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2) := by positivity
  have hcs : a1 * b1 + a2 * b2 ≤ Real.sqrt ((a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) := by
    by_cases hneg : a1 * b1 + a2 * b2 ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      have hsq : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
        nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
      have hsr : Real.sqrt ((a1 * b1 + a2 * b2) ^ 2) ≤
          Real.sqrt ((a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (le_of_lt hneg)] at hsr
  have hsq_le : (Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2)) ^ 2 ≤
      (Real.sqrt (a1 ^ 2 + a2 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hmul : Real.sqrt (a1 ^ 2 + a2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) =
        Real.sqrt ((a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) := (Real.sqrt_mul ha _).symm
    have hsqA : Real.sqrt (a1 ^ 2 + a2 ^ 2) ^ 2 = a1 ^ 2 + a2 ^ 2 := Real.sq_sqrt ha
    have hsqB : Real.sqrt (b1 ^ 2 + b2 ^ 2) ^ 2 = b1 ^ 2 + b2 ^ 2 := Real.sq_sqrt hb
    nlinarith
  nlinarith

theorem dB3_nonneg (p q : B3Point) : 0 ≤ dB3 p q := Real.sqrt_nonneg _

theorem dB3_self (p : B3Point) : dB3 p p = 0 := by simp [dB3]

theorem dB3_comm (p q : B3Point) : dB3 p q = dB3 q p := by
  unfold dB3
  congr 1
  by_cases h : p.sheet = q.sheet
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

/-- Exact triangle inequality for `dB3` on ALL points of the open book `B₃ = ℝ ×_{ℓ₂} K₁,₃`. -/
theorem dB3_triangle (p q r : B3Point) : dB3 p r ≤ dB3 p q + dB3 q r := by
  unfold dB3
  by_cases hpr : p.sheet = r.sheet
  · rw [if_pos hpr]
    by_cases hpq : p.sheet = q.sheet
    · have hqr : q.sheet = r.sheet := hpq.symm.trans hpr
      rw [if_pos hpq, if_pos hqr]
      simpa [sub_add_sub_cancel] using sqrt_add_sq_triangle (p.x - q.x) (p.t - q.t) (q.x - r.x) (q.t - r.t)
    · have hqr : q.sheet ≠ r.sheet := fun h => hpq (hpr.trans h.symm)
      rw [if_neg hpq, if_neg hqr]
      have htri := sqrt_add_sq_triangle (p.x - q.x) (p.t + q.t) (q.x - r.x) (-q.t - r.t)
      have h1 : (p.x - q.x) + (q.x - r.x) = p.x - r.x := by ring
      have h2 : (p.t + q.t) + (-q.t - r.t) = p.t - r.t := by ring
      have h3 : (-q.t - r.t) ^ 2 = (q.t + r.t) ^ 2 := by ring
      rw [h1, h2, h3] at htri
      exact htri
  · rw [if_neg hpr]
    by_cases hpq : p.sheet = q.sheet
    · have hqr : q.sheet ≠ r.sheet := fun h => hpr (hpq.trans h)
      rw [if_pos hpq, if_neg hqr]
      have htri := sqrt_add_sq_triangle (p.x - q.x) (p.t - q.t) (q.x - r.x) (q.t + r.t)
      have h1 : (p.x - q.x) + (q.x - r.x) = p.x - r.x := by ring
      have h2 : (p.t - q.t) + (q.t + r.t) = p.t + r.t := by ring
      rw [h1, h2] at htri
      exact htri
    · by_cases hqr : q.sheet = r.sheet
      · rw [if_neg hpq, if_pos hqr]
        have htri := sqrt_add_sq_triangle (p.x - q.x) (p.t + q.t) (q.x - r.x) (r.t - q.t)
        have h1 : (p.x - q.x) + (q.x - r.x) = p.x - r.x := by ring
        have h2 : (p.t + q.t) + (r.t - q.t) = p.t + r.t := by ring
        have h3 : (r.t - q.t) ^ 2 = (q.t - r.t) ^ 2 := by ring
        rw [h1, h2, h3] at htri
        exact htri
      · rw [if_neg hpq, if_neg hqr]
        have htri := sqrt_add_sq_triangle (p.x - q.x) (p.t + q.t) (q.x - r.x) (q.t + r.t)
        have h1 : (p.x - q.x) + (q.x - r.x) = p.x - r.x := by ring
        rw [h1] at htri
        have hmono : Real.sqrt ((p.x - r.x) ^ 2 + (p.t + r.t) ^ 2) ≤
            Real.sqrt ((p.x - r.x) ^ 2 + ((p.t + q.t) + (q.t + r.t)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hp := p.ht; have hq := q.ht; have hr := r.ht
          nlinarith
        exact le_trans hmono htri

/-- Exact 5-point configuration in `B₃`:
- `A = {p₀ = (0, spine), p₁ = (1, spine)}`
- `B = {p₂ = (0, page 0, t=1), p₃ = (0, page 1, t=1), p₄ = (1, page 2, t=1)}`. -/
def b3Five : Fin 5 → B3Point
  | ⟨0, _⟩ => ⟨0, 0, 0, le_rfl⟩
  | ⟨1, _⟩ => ⟨1, 0, 0, le_rfl⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, by norm_num⟩
  | ⟨3, _⟩ => ⟨0, 1, 1, by norm_num⟩
  | ⟨4, _⟩ => ⟨1, 2, 1, by norm_num⟩

/-- Explicit pairwise distance table of the 5-point witness `b3Five` in `B₃`. -/
theorem b3Five_dist_table :
    dB3 (b3Five 0) (b3Five 1) = 1 ∧
    dB3 (b3Five 0) (b3Five 2) = 1 ∧
    dB3 (b3Five 0) (b3Five 3) = 1 ∧
    dB3 (b3Five 0) (b3Five 4) = Real.sqrt 2 ∧
    dB3 (b3Five 1) (b3Five 2) = Real.sqrt 2 ∧
    dB3 (b3Five 1) (b3Five 3) = Real.sqrt 2 ∧
    dB3 (b3Five 1) (b3Five 4) = 1 ∧
    dB3 (b3Five 2) (b3Five 3) = 2 ∧
    dB3 (b3Five 2) (b3Five 4) = Real.sqrt 5 ∧
    dB3 (b3Five 3) (b3Five 4) = Real.sqrt 5 := by
  refine ⟨by simp [dB3, b3Five], by simp [dB3, b3Five], by simp [dB3, b3Five],
    by simp [dB3, b3Five]; norm_num, by simp [dB3, b3Five]; norm_num,
    by simp [dB3, b3Five]; norm_num, by simp [dB3, b3Five], ?_, ?_, ?_⟩
  · simp only [dB3, b3Five, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]; norm_num
  · simp only [dB3, b3Five, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]; norm_num
  · simp only [dB3, b3Five, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]; norm_num

/-- Manifest metric-space axioms (zero diagonal, symmetry, strict positivity on distinct points,
and triangle inequality) on the 5-point finite space `(Fin 5, dB3 ∘ b3Five)`. -/
theorem b3Five_isMetric :
    (∀ i : Fin 5, dB3 (b3Five i) (b3Five i) = 0) ∧
    (∀ i j : Fin 5, dB3 (b3Five i) (b3Five j) = dB3 (b3Five j) (b3Five i)) ∧
    (∀ i j : Fin 5, i ≠ j → 0 < dB3 (b3Five i) (b3Five j)) ∧
    (∀ i j k : Fin 5, dB3 (b3Five i) (b3Five k) ≤ dB3 (b3Five i) (b3Five j) + dB3 (b3Five j) (b3Five k)) := by
  refine ⟨fun i => dB3_self _, fun i j => dB3_comm _ _, ?_, fun i j k => dB3_triangle _ _ _⟩
  intro i j hne
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hne
  all_goals
    dsimp only [dB3, b3Five]
    split_ifs with h <;> first | exact absurd h (by decide) | exact Real.sqrt_pos.mpr (by norm_num)

/-- Exact pentagonal form evaluation on `b3Five`: equals `3√2 - 2√5 < 0`! -/
theorem b3_pentagonal_eq :
    pentagonalForm (fun i j => dB3 (b3Five i) (b3Five j)) =
      3 * Real.sqrt 2 - 2 * Real.sqrt 5 := by
  have h01 : dB3 (b3Five 0) (b3Five 1) = 1 := by simp [dB3, b3Five]
  have h02 : dB3 (b3Five 0) (b3Five 2) = 1 := by simp [dB3, b3Five]
  have h03 : dB3 (b3Five 0) (b3Five 3) = 1 := by simp [dB3, b3Five]
  have h04 : dB3 (b3Five 0) (b3Five 4) = Real.sqrt 2 := by
    simp [dB3, b3Five]; norm_num
  have h12 : dB3 (b3Five 1) (b3Five 2) = Real.sqrt 2 := by
    simp [dB3, b3Five]; norm_num
  have h13 : dB3 (b3Five 1) (b3Five 3) = Real.sqrt 2 := by
    simp [dB3, b3Five]; norm_num
  have h14 : dB3 (b3Five 1) (b3Five 4) = 1 := by simp [dB3, b3Five]
  have h23 : dB3 (b3Five 2) (b3Five 3) = 2 := by
    simp only [dB3, b3Five, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    norm_num
  have h24 : dB3 (b3Five 2) (b3Five 4) = Real.sqrt 5 := by
    simp only [dB3, b3Five, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    norm_num
  have h34 : dB3 (b3Five 3) (b3Five 4) = Real.sqrt 5 := by
    simp only [dB3, b3Five, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    norm_num
  unfold pentagonalForm
  dsimp only
  rw [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  ring

/-- **HEADLINE METRIC OBSTRUCTION 1 (`B₃ ∉ L¹`)**:
The 5-point configuration `b3Five` in `B₃ = ℝ ×_{ℓ₂} K₁,₃` strictly violates the `K_{2,3}`
pentagonal hypermetric inequality (`3√2 - 2√5 = √18 - √20 < 0`)! -/
theorem b3_pentagonal_neg :
    pentagonalForm (fun i j => dB3 (b3Five i) (b3Five j)) < 0 := by
  rw [b3_pentagonal_eq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

/-- **HEADLINE 5-POINT NON-`L¹` OBSTRUCTION (`b3Five ∉ L¹`)**:
The 5-point finite metric subspace `(Fin 5, dB3 ∘ b3Five)` does NOT embed isometrically into
`ℓ₁(Fin N)` for ANY `N : ℕ` (strictly via the negative pentagonal slack `3√2 - 2√5 < 0`)! -/
theorem b3Five_not_embeddable_in_l1 (N : ℕ) :
    ¬ ∃ φ : Fin 5 → Fin N → ℝ,
        ∀ i j : Fin 5, dB3 (b3Five i) (b3Five j) = ∑ m : Fin N, |φ i m - φ j m| := by
  rintro ⟨φ, hφ⟩
  have hnn := pentagonalForm_l1_nonneg φ
  have heq : pentagonalForm (fun i j => dB3 (b3Five i) (b3Five j)) =
      pentagonalForm (fun i j => ∑ m : Fin N, |φ i m - φ j m|) := by
    unfold pentagonalForm
    simp_rw [hφ]
  linarith [b3_pentagonal_neg]

/-- Corollary: `B₃` does NOT embed isometrically into ANY finite-dimensional `ℓ₁(Fin N)`. -/
theorem b3_not_embeddable_in_l1 (N : ℕ) :
    ¬ ∃ φ : B3Point → Fin N → ℝ,
        ∀ p q, dB3 p q = ∑ m : Fin N, |φ p m - φ q m| := by
  rintro ⟨φ, hφ⟩
  exact b3Five_not_embeddable_in_l1 N ⟨fun i => φ (b3Five i), fun i j => hφ (b3Five i) (b3Five j)⟩

/-- **HEADLINE 5-POINT CUT-CONE OBSTRUCTION (`b3Five ∉ CutCone(Fin 5)`)**:
The 5-point finite metric `(Fin 5, dB3 ∘ b3Five)` does NOT lie in the positive cut-metric cone
over ANY finite index set `ι` (unlike infinite-domain cardinality traps, every 5-point cut-cone
metric is generated by finitely many cuts on `Fin 5`, so this is the exact hypermetric obstruction)! -/
theorem b3Five_not_in_cutCone {ι : Type*} [Fintype ι] (w : ι → ℝ) (S : ι → Fin 5 → Bool)
    (hw : ∀ α, 0 ≤ w α) :
    ¬ ∀ i j : Fin 5,
        dB3 (b3Five i) (b3Five j) = ∑ α : ι, w α * (if S α i ≠ S α j then (1 : ℝ) else 0) := by
  intro hd
  have hnn := pentagonalForm_cutCone_nonneg w hw S
  have heq : pentagonalForm (fun i j => dB3 (b3Five i) (b3Five j)) =
      pentagonalForm (fun i j => ∑ α : ι, w α * (if S α i ≠ S α j then (1 : ℝ) else 0)) := by
    unfold pentagonalForm
    simp_rw [hd]
  linarith [b3_pentagonal_neg]

/-- Weighted finite-support `L¹` obstruction on the 5-point witness `b3Five`. -/
theorem b3Five_not_weighted_l1 {ι : Type*} [Fintype ι] (w : ι → ℝ) (φ : Fin 5 → ι → ℝ)
    (hw : ∀ α, 0 ≤ w α) :
    ¬ ∀ i j : Fin 5,
        dB3 (b3Five i) (b3Five j) = ∑ α : ι, w α * |φ i α - φ j α| := by
  intro hd
  have hnn : 0 ≤ pentagonalForm (fun i j => ∑ α : ι, w α * |φ i α - φ j α|) := by
    have hlin : pentagonalForm (fun i j => ∑ α : ι, w α * |φ i α - φ j α|) =
        ∑ α : ι, w α * pentagonalForm (fun i j => |φ i α - φ j α|) := by
      simp only [pentagonalForm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hlin]
    exact Finset.sum_nonneg fun α _ => mul_nonneg (hw α) (pentagonalForm_real_nonneg (fun i => φ i α))
  have heq : pentagonalForm (fun i j => dB3 (b3Five i) (b3Five j)) =
      pentagonalForm (fun i j => ∑ α : ι, w α * |φ i α - φ j α|) := by
    unfold pentagonalForm
    simp_rw [hd]
  linarith [b3_pentagonal_neg]

/-! ### 3. Non-Hilbert (Schoenberg Gram) and Non-Tree Witnesses for `B₃` and `C_{5π/2}` -/

/-- General Schoenberg Gram obstruction: in ANY real inner-product / Hilbert space `E`,
for any base point `o` and points `p : Fin m → E`, the sum of Gram entries
`∑ i j, (‖p i - o‖² + ‖p j - o‖² - ‖p i - p j‖²) / 2 = ‖∑ i, (p i - o)‖² ≥ 0`! -/
theorem hilbert_schoenberg_gram_sum_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (o : E) (p : Fin m → E) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (‖p i - o‖ ^ 2 + ‖p j - o‖ ^ 2 - ‖p i - p j‖ ^ 2) / 2 := by
  have hterm : ∀ i j : Fin m,
      (‖p i - o‖ ^ 2 + ‖p j - o‖ ^ 2 - ‖p i - p j‖ ^ 2) / 2 =
        @inner ℝ E _ (p i - o) (p j - o) := by
    intro i j
    have hsub : p i - p j = (p i - o) - (p j - o) := by abel
    have hsq := norm_sub_sq_real (p i - o) (p j - o)
    rw [← hsub] at hsq
    linarith
  simp_rw [hterm]
  have hsum :
      ∑ i : Fin m, ∑ j : Fin m, @inner ℝ E _ (p i - o) (p j - o) =
        @inner ℝ E _ (∑ i : Fin m, (p i - o)) (∑ j : Fin m, (p j - o)) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
  rw [hsum]
  exact real_inner_self_nonneg

/-- `B₃` does NOT embed isometrically into ANY real inner-product / Hilbert space
(Schoenberg Gram sum on `{c; p₀, p₁, p₂}` equals `-3 < 0`)! -/
theorem b3_not_hilbert {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ ∃ φ : B3Point → E, ∀ p q, dB3 p q = ‖φ p - φ q‖ := by
  rintro ⟨φ, hφ⟩
  let o : B3Point := ⟨0, 0, 0, le_rfl⟩
  let pts : Fin 3 → B3Point := fun i => ⟨0, i, 1, by norm_num⟩
  have hnn := hilbert_schoenberg_gram_sum_nonneg (φ o) (fun i => φ (pts i))
  have ho : ∀ i : Fin 3, ‖φ (pts i) - φ o‖ = 1 := by
    intro i; rw [← hφ (pts i) o]; simp [dB3, pts, o]
  have hij : ∀ i j : Fin 3, ‖φ (pts i) - φ (pts j)‖ = if i = j then 0 else 2 := by
    intro i j; rw [← hφ (pts i) (pts j)]
    by_cases h : i = j
    · subst h; simp [dB3, pts]
    · simp only [dB3, pts, h, ↓reduceIte]; norm_num
  simp_rw [ho, hij] at hnn
  simp only [Fin.sum_univ_three] at hnn
  norm_num at hnn

/-- `B₃` is NOT a 0-hyperbolic metric tree (4-point witness `{s₊, s₋, p₀, p₁}` gives `4 > 2√2`). -/
theorem b3_not_zeroHyperbolic : ¬ IsZeroHyperbolic dB3 := by
  intro hzh
  let sPos : B3Point := ⟨1, 0, 0, le_rfl⟩
  let sNeg : B3Point := ⟨-1, 0, 0, le_rfl⟩
  let p0 : B3Point := ⟨0, 0, 1, by norm_num⟩
  let p1 : B3Point := ⟨0, 1, 1, by norm_num⟩
  have h := hzh sPos sNeg p0 p1
  have d_ss : dB3 sPos sNeg = 2 := by simp only [dB3, sPos, sNeg, ↓reduceIte]; norm_num
  have d_pp : dB3 p0 p1 = 2 := by
    simp only [dB3, p0, p1, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]; norm_num
  have d_sp0 : dB3 sPos p0 = Real.sqrt 2 := by simp [dB3, sPos, p0]; norm_num
  have d_sn1 : dB3 sNeg p1 = Real.sqrt 2 := by
    simp only [dB3, sNeg, p1, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]; norm_num
  have d_sp1 : dB3 sPos p1 = Real.sqrt 2 := by
    simp only [dB3, sPos, p1, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]; norm_num
  have d_sn0 : dB3 sNeg p0 = Real.sqrt 2 := by simp [dB3, sNeg, p0]; norm_num
  rw [d_ss, d_pp, d_sp0, d_sn1, d_sp1, d_sn0, max_self] at h
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- The 6-point distance matrix of the flat cone `C_{5π/2}` on `{O, v₀, v₁, v₂, v₃, v₄}`
(Section 4.2 / Remark 4.3). -/
noncomputable def dC5pi2 (i j : Fin 6) : ℝ :=
  if i = j then 0
  else if i = 0 ∨ j = 0 then 1
  else
    let a := (i.val - 1)
    let b := (j.val - 1)
    let diff := min ((a + 5 - b) % 5) ((b + 5 - a) % 5)
    if diff = 1 then Real.sqrt 2 else 2

/-- `C_{5π/2}` does NOT embed isometrically into ANY real inner-product / Hilbert space
(Schoenberg Gram sum on `{O; v₀..v₄}` equals `-5 < 0`)! -/
theorem c5pi2_not_hilbert {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ ∃ φ : Fin 6 → E, ∀ i j, dC5pi2 i j = ‖φ i - φ j‖ := by
  rintro ⟨φ, hφ⟩
  let pts : Fin 5 → Fin 6 := fun i => ⟨i.val + 1, by omega⟩
  have hnn := hilbert_schoenberg_gram_sum_nonneg (φ 0) (fun i => φ (pts i))
  have hterm : ∀ i j : Fin 5,
      ‖φ (pts i) - φ 0‖ ^ 2 + ‖φ (pts j) - φ 0‖ ^ 2 - ‖φ (pts i) - φ (pts j)‖ ^ 2 =
        dC5pi2 (pts i) 0 ^ 2 + dC5pi2 (pts j) 0 ^ 2 - dC5pi2 (pts i) (pts j) ^ 2 := by
    intro i j; rw [← hφ, ← hφ, ← hφ]
  simp_rw [hterm] at hnn
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_five, pts, dC5pi2] at hnn
  norm_num [hsq2] at hnn

/-- `C_{5π/2}` is NOT a 0-hyperbolic metric tree (4-point witness `{v₀, v₁, v₂, v₃}` gives
`4 > 2 + √2`)! -/
theorem c5pi2_not_zeroHyperbolic : ¬ IsZeroHyperbolic dC5pi2 := by
  intro hzh
  have h := hzh 1 3 2 4
  have h13 : dC5pi2 1 3 = 2 := by simp [dC5pi2]
  have h24 : dC5pi2 2 4 = 2 := by simp [dC5pi2]
  have h12 : dC5pi2 1 2 = Real.sqrt 2 := by simp [dC5pi2]
  have h34 : dC5pi2 3 4 = Real.sqrt 2 := by simp [dC5pi2]
  have h14 : dC5pi2 1 4 = 2 := by simp [dC5pi2]
  have h32 : dC5pi2 3 2 = Real.sqrt 2 := by simp [dC5pi2]
  rw [h13, h24, h12, h34, h14, h32] at h
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hle : Real.sqrt 2 + Real.sqrt 2 ≤ 2 + Real.sqrt 2 := by nlinarith
  rw [max_eq_right hle] at h
  nlinarith

/-! ### 4. Global Non-Negative-Type Obstruction on `B₃ = ℝ ×_{ℓ₂} K_{1,3}` (128 Points) -/

/-- A distance function `d : X → X → ℝ` is of **negative type** (conditionally negative definite)
iff for every finite family of points `pts : Fin n → X` and real weights `c : Fin n → ℝ` with
`∑ i, c i = 0`, the quadratic form `∑ i, ∑ j, c i * c j * d (pts i) (pts j) ≤ 0`. -/
def IsNegativeType {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (pts : Fin n → X) (c : Fin n → ℝ),
    (∑ i : Fin n, c i = 0) →
    ∑ i : Fin n, ∑ j : Fin n, c i * c j * d (pts i) (pts j) ≤ 0

/-- Schoenberg's necessary condition: any squared Euclidean / Hilbert distance
`d(x, y) = ‖φ x - φ y‖²` is of negative type. -/
theorem hilbert_sq_isNegativeType {X E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : X → E) :
    IsNegativeType (fun x y => ‖φ x - φ y‖ ^ 2) := by
  intro n pts c hc
  have hnorm : ∀ x y : E, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * @inner ℝ E _ x y := by
    intro x y; rw [norm_sub_sq_real]; ring
  simp_rw [hnorm]
  have hA : ∑ i : Fin n, ∑ j : Fin n, c i * c j * ‖φ (pts i)‖ ^ 2 = 0 := by
    calc ∑ i : Fin n, ∑ j : Fin n, c i * c j * ‖φ (pts i)‖ ^ 2
        = ∑ i : Fin n, (c i * ‖φ (pts i)‖ ^ 2) * (∑ j : Fin n, c j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hc]
  have hB : ∑ i : Fin n, ∑ j : Fin n, c i * c j * ‖φ (pts j)‖ ^ 2 = 0 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, c i * c j * ‖φ (pts j)‖ ^ 2
        = ∑ j : Fin n, (c j * ‖φ (pts j)‖ ^ 2) * (∑ i : Fin n, c i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hc]
  have hC : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      c i * c j * @inner ℝ E _ (φ (pts i)) (φ (pts j)) := by
    have hEq : ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * @inner ℝ E _ (φ (pts i)) (φ (pts j)) =
        @inner ℝ E _ (∑ i : Fin n, c i • φ (pts i)) (∑ j : Fin n, c j • φ (pts j)) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hEq]
    exact real_inner_self_nonneg
  have hsplit : (∑ i : Fin n, ∑ j : Fin n,
      c i * c j * (‖φ (pts i)‖ ^ 2 + ‖φ (pts j)‖ ^ 2 - 2 * @inner ℝ E _ (φ (pts i)) (φ (pts j)))) =
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * ‖φ (pts i)‖ ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * ‖φ (pts j)‖ ^ 2) -
      2 * (∑ i : Fin n, ∑ j : Fin n, c i * c j * @inner ℝ E _ (φ (pts i)) (φ (pts j))) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- One 4-point tripod group at spine coordinate `t`: spine point `o = (t, 0, 0)` plus three
unit-radius leaf points `a, b, c` on the 3 pages of `K_{1,3}`. -/
def b3GroupPt (t : ℝ) : Fin 4 → B3Point
  | 0 => ⟨t, 0, 0, le_rfl⟩
  | 1 => ⟨t, 0, 1, by norm_num⟩
  | 2 => ⟨t, 1, 1, by norm_num⟩
  | 3 => ⟨t, 2, 1, by norm_num⟩

/-- Zero-sum weight vector `(-3, 1, 1, 1)` on each 4-point tripod group. -/
def b3GroupWt : Fin 4 → ℝ
  | 0 => -3
  | 1 => 1
  | 2 => 1
  | 3 => 1

theorem b3GroupWt_sum : ∑ a : Fin 4, b3GroupWt a = 0 := by
  rw [Fin.sum_univ_four]
  norm_num [b3GroupWt]

/-- Spine-group interaction kernel `K(h) = 12 h + 6 √(h² + 4) - 18 √(h² + 1)` for two tripod groups
separated by distance `h = |t₁ - t₂|` along the spine of `B₃`. -/
noncomputable def b3GroupKernel (h : ℝ) : ℝ :=
  12 * h + 6 * Real.sqrt (h ^ 2 + 4) - 18 * Real.sqrt (h ^ 2 + 1)

theorem b3GroupKernel_zero : b3GroupKernel 0 = -6 := by
  unfold b3GroupKernel
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4]

/-- Exact 4×4 interaction sum between two tripod groups at spine positions `t₁, t₂`. -/
theorem b3Group_pair_sum (t₁ t₂ : ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4,
      b3GroupWt a * b3GroupWt b * dB3 (b3GroupPt t₁ a) (b3GroupPt t₂ b) =
      b3GroupKernel |t₁ - t₂| := by
  have hsq : (t₁ - t₂) ^ 2 = |t₁ - t₂| ^ 2 := (sq_abs (t₁ - t₂)).symm
  have hrtabs : Real.sqrt (|t₁ - t₂| ^ 2) = |t₁ - t₂| := Real.sqrt_sq (abs_nonneg (t₁ - t₂))
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, b3GroupWt, b3GroupPt, dB3,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ↓reduceIte]
  have h00 : (0 : ℝ) - 0 = 0 := by norm_num
  have h11 : (1 : ℝ) - 1 = 0 := by norm_num
  have h01 : ((0 : ℝ) - 1) ^ 2 = 1 := by norm_num
  have h10 : ((1 : ℝ) - 0) ^ 2 = 1 := by norm_num
  have hp11 : ((1 : ℝ) + 1) ^ 2 = 4 := by norm_num
  simp only [h00, h11, h01, h10, hp11, zero_pow (by norm_num : 2 ≠ 0),
    zero_add, add_zero, one_pow, hsq, hrtabs]
  unfold b3GroupKernel
  ring

/-- The `4 * N`-point witness configuration in `B₃`: `N` tripod groups placed at spine coordinates
`t_j = 2 j` (`j = 0, ..., N - 1`). -/
def b3NegTypePts (N : ℕ) : Fin (N * 4) → B3Point :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    b3GroupPt (2 * (p.1.val : ℝ)) p.2

/-- Corresponding zero-sum weight vector on the `4 * N` points. -/
def b3NegTypeWts (N : ℕ) : Fin (N * 4) → ℝ :=
  fun idx => b3GroupWt (finProdFinEquiv.symm idx).2

theorem b3NegTypeWts_sum (N : ℕ) : ∑ i : Fin (N * 4), b3NegTypeWts N i = 0 := by
  unfold b3NegTypeWts
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, b3GroupWt_sum, Finset.sum_const_zero]

/-- Double-sum reduction of the `4 * N`-point negative-type quadratic form to the `N × N`
spine-group Toeplitz sum. -/
theorem b3NegTypeQuadForm_eq (N : ℕ) :
    ∑ i : Fin (N * 4), ∑ j : Fin (N * 4),
      b3NegTypeWts N i * b3NegTypeWts N j * dB3 (b3NegTypePts N i) (b3NegTypePts N j) =
      ∑ j₁ : Fin N, ∑ j₂ : Fin N, b3GroupKernel (2 * |(j₁.val : ℝ) - (j₂.val : ℝ)|) := by
  unfold b3NegTypeWts b3NegTypePts
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  have hinner : ∀ p : Fin N × Fin 4,
      (∑ j : Fin (N * 4),
        b3GroupWt p.2 * b3GroupWt (finProdFinEquiv.symm j).2 *
          dB3 (b3GroupPt (2 * (p.1.val : ℝ)) p.2)
              (b3GroupPt (2 * ((finProdFinEquiv.symm j).1.val : ℝ)) (finProdFinEquiv.symm j).2)) =
      ∑ q : Fin N × Fin 4,
        b3GroupWt p.2 * b3GroupWt q.2 *
          dB3 (b3GroupPt (2 * (p.1.val : ℝ)) p.2) (b3GroupPt (2 * (q.1.val : ℝ)) q.2) := by
    intro p
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
  simp_rw [hinner, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [b3Group_pair_sum]
  congr 1
  rw [show 2 * (j₁.val : ℝ) - 2 * (j₂.val : ℝ) = 2 * ((j₁.val : ℝ) - (j₂.val : ℝ)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Toeplitz diagonal-plus-lag identity for every `N : ℕ`:
`∑_{j₁, j₂ < N} K(2 |j₁ - j₂|) = -6 N + 2 ∑_{m = 1}^{N - 1} (N - m) K(2 m)`. -/
theorem b3NegTypeQuadForm_toeplitz (N : ℕ) :
    ∑ j₁ : Fin N, ∑ j₂ : Fin N, b3GroupKernel (2 * |(j₁.val : ℝ) - (j₂.val : ℝ)|) =
      -(6 : ℝ) * (N : ℝ) +
        2 * ∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * b3GroupKernel (2 * (m : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit :
        (∑ j₁ : Fin (N + 1), ∑ j₂ : Fin (N + 1),
          b3GroupKernel (2 * |(j₁.val : ℝ) - (j₂.val : ℝ)|)) =
        (∑ j₁ : Fin N, ∑ j₂ : Fin N, b3GroupKernel (2 * |(j₁.val : ℝ) - (j₂.val : ℝ)|)) +
        b3GroupKernel 0 +
        2 * ∑ j : Fin N, b3GroupKernel (2 * |(N : ℝ) - (j.val : ℝ)|) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_add_distrib]
      have hdiag : b3GroupKernel (2 * |((Fin.last N).val : ℝ) - ((Fin.last N).val : ℝ)|) =
          b3GroupKernel 0 := by simp
      have hsymm :
          (∑ j : Fin N, b3GroupKernel (2 * |(j.castSucc.val : ℝ) - ((Fin.last N).val : ℝ)|)) =
          ∑ j : Fin N, b3GroupKernel (2 * |(N : ℝ) - (j.val : ℝ)|) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_castSucc, Fin.val_last, abs_sub_comm]
      have hlast :
          (∑ j : Fin N, b3GroupKernel (2 * |((Fin.last N).val : ℝ) - (j.castSucc.val : ℝ)|)) =
          ∑ j : Fin N, b3GroupKernel (2 * |(N : ℝ) - (j.val : ℝ)|) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [hdiag, hsymm, hlast]
      simp only [Fin.val_castSucc]
      ring
    have hbij :
        (∑ j : Fin N, b3GroupKernel (2 * |(N : ℝ) - (j.val : ℝ)|)) =
        ∑ m ∈ Finset.Ico 1 (N + 1), b3GroupKernel (2 * (m : ℝ)) := by
      refine Finset.sum_nbij (fun j : Fin N => N - j.val) ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_Ico]
        omega
      · intro j₁ _ j₂ _ heq
        dsimp only at heq
        exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        exact ⟨⟨N - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
      · intro j _
        congr 2
        have hle : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt j.isLt
        rw [abs_of_nonneg (sub_nonneg.mpr hle), Nat.cast_sub (le_of_lt j.isLt)]
    have hrhs :
        (∑ m ∈ Finset.Ico 1 (N + 1), ((N + 1 - m : ℕ) : ℝ) * b3GroupKernel (2 * (m : ℝ))) =
        (∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * b3GroupKernel (2 * (m : ℝ))) +
        ∑ m ∈ Finset.Ico 1 (N + 1), b3GroupKernel (2 * (m : ℝ)) := by
      cases N with
      | zero => simp
      | succ M =>
        have hIco : Finset.Ico 1 (M + 1 + 1) = insert (M + 1) (Finset.Ico 1 (M + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : M + 1 ∉ Finset.Ico 1 (M + 1) := by simp
        rw [hIco, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hterm :
            (∑ m ∈ Finset.Ico 1 (M + 1),
              ((M + 1 + 1 - m : ℕ) : ℝ) * b3GroupKernel (2 * (m : ℝ))) =
            (∑ m ∈ Finset.Ico 1 (M + 1),
              ((M + 1 - m : ℕ) : ℝ) * b3GroupKernel (2 * (m : ℝ))) +
            ∑ m ∈ Finset.Ico 1 (M + 1), b3GroupKernel (2 * (m : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_Ico] at hm
          have hsub : M + 1 + 1 - m = (M + 1 - m) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
          ring
        rw [hterm]
        have h1 : M + 1 + 1 - (M + 1) = 1 := by omega
        rw [h1, Nat.cast_one, one_mul]
        ring
    rw [hsplit, ih, b3GroupKernel_zero, hbij, hrhs]
    push_cast
    ring

/-- Uniform elementary rational lower bound on the spine-group kernel for ALL `h ≥ 1`:
`3 / h - 39 / (4 h³) - 9 / (8 h⁵) ≤ K(h)`.
Proved purely by squaring `s₄(h) = h + 2/h - 2/h³ ≤ √(h² + 4)` and
`√(h² + 1) ≤ h + 1/(2h) - 1/(8h³) + 1/(16h⁵)`. -/
theorem b3GroupKernel_ge (h : ℝ) (hh : 1 ≤ h) :
    3 / h - 39 / (4 * h ^ 3) - 9 / (8 * h ^ 5) ≤ b3GroupKernel h := by
  have hpos : 0 < h := by linarith
  have hne : h ≠ 0 := ne_of_gt hpos
  let s4 : ℝ := h + 2 / h - 2 / h ^ 3
  let s1 : ℝ := h + 1 / (2 * h) - 1 / (8 * h ^ 3) + 1 / (16 * h ^ 5)
  have hs4_le : s4 ≤ Real.sqrt (h ^ 2 + 4) := by
    apply Real.le_sqrt_of_sq_le
    have hdiff : h ^ 2 + 4 - s4 ^ 2 = (8 * h ^ 2 - 4) / h ^ 6 := by
      dsimp only [s4]; field_simp [hne]; ring
    have hnum : 0 ≤ 8 * h ^ 2 - 4 := by nlinarith
    have hnn : 0 ≤ (8 * h ^ 2 - 4) / h ^ 6 := div_nonneg hnum (by positivity)
    linarith
  have hs1_ge : Real.sqrt (h ^ 2 + 1) ≤ s1 := by
    have hs1_nn : 0 ≤ s1 := by
      have heq : s1 = (16 * h ^ 6 + 8 * h ^ 4 - 2 * h ^ 2 + 1) / (16 * h ^ 5) := by
        dsimp only [s1]; field_simp [hne]; ring
      rw [heq]
      have hnum : 0 ≤ 16 * h ^ 6 + 8 * h ^ 4 - 2 * h ^ 2 + 1 := by
        have h2 : 1 ≤ h ^ 2 := by nlinarith
        have h4 : h ^ 2 ≤ h ^ 4 := by nlinarith
        have h6 : 0 ≤ h ^ 6 := by positivity
        nlinarith
      exact div_nonneg hnum (by positivity)
    rw [Real.sqrt_le_iff]
    refine ⟨hs1_nn, ?_⟩
    have hdiff : s1 ^ 2 - (h ^ 2 + 1) = (16 * h ^ 4 + (2 * h ^ 2 - 1) ^ 2) / (256 * h ^ 10) := by
      dsimp only [s1]; field_simp [hne]; ring
    have hnn : 0 ≤ (16 * h ^ 4 + (2 * h ^ 2 - 1) ^ 2) / (256 * h ^ 10) := by positivity
    linarith
  have hid : 12 * h + 6 * s4 - 18 * s1 = 3 / h - 39 / (4 * h ^ 3) - 9 / (8 * h ^ 5) := by
    dsimp only [s4, s1]; field_simp [hne]; ring
  unfold b3GroupKernel
  linarith

/-- Integer thousandths lower bounds `c_m = ⌊1000 · lb(m)⌋` for `m = 1, ..., 31`. -/
def b3LbCoeff : ℕ → ℕ
  | 1 => 246 | 2 => 596 | 3 => 454 | 4 => 355 | 5 => 290 | 6 => 244 | 7 => 210 | 8 => 185
  | 9 => 164 | 10 => 148 | 11 => 135 | 12 => 124 | 13 => 114 | 14 => 106 | 15 => 99 | 16 => 93
  | 17 => 87 | 18 => 83 | 19 => 78 | 20 => 74 | 21 => 71 | 22 => 68 | 23 => 65 | 24 => 62
  | 25 => 59 | 26 => 57 | 27 => 55 | 28 => 53 | 29 => 51 | 30 => 49 | 31 => 48
  | _ => 0

private theorem b3LbCoeff_valid :
    ∀ m ∈ Finset.Ico 1 32,
      b3LbCoeff m * (256 * m ^ 5) + 1000 * (312 * m ^ 2 + 9) ≤ 1000 * (384 * m ^ 4) := by
  decide

private theorem b3LbCoeff_sum_eq :
    192000 + 9032 = 2 * ∑ m ∈ Finset.Ico 1 32, (32 - m) * b3LbCoeff m := by
  decide

/-- **Explicit 128-Point (`N = 32` Spine Groups) Non-Negative-Type Witness in `B₃`**:
The exact negative-type quadratic form on the 128-point configuration `b3NegTypePts 32` with
zero-sum weights `b3NegTypeWts 32` satisfies `9.032 ≤ Q(32)` (in particular `0 < Q(32)`). -/
theorem b3_negType_128_pos :
    (∑ i : Fin 128, b3NegTypeWts 32 i = 0) ∧
    (9032 : ℝ) / 1000 ≤
      ∑ i : Fin 128, ∑ j : Fin 128,
        b3NegTypeWts 32 i * b3NegTypeWts 32 j * dB3 (b3NegTypePts 32 i) (b3NegTypePts 32 j) := by
  refine ⟨b3NegTypeWts_sum 32, ?_⟩
  change (9032 : ℝ) / 1000 ≤
    ∑ i : Fin (32 * 4), ∑ j : Fin (32 * 4),
      b3NegTypeWts 32 i * b3NegTypeWts 32 j * dB3 (b3NegTypePts 32 i) (b3NegTypePts 32 j)
  rw [b3NegTypeQuadForm_eq, b3NegTypeQuadForm_toeplitz]
  have hterm : ∀ m ∈ Finset.Ico 1 32,
      ((32 - m : ℕ) : ℝ) * ((b3LbCoeff m : ℝ) / 1000) ≤
        ((32 - m : ℕ) : ℝ) * b3GroupKernel (2 * (m : ℝ)) := by
    intro m hm
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h2m : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hk := b3GroupKernel_ge (2 * (m : ℝ)) h2m
    have hnat := b3LbCoeff_valid m hm
    have hreal : (b3LbCoeff m : ℝ) * (256 * (m : ℝ) ^ 5) + 1000 * (312 * (m : ℝ) ^ 2 + 9) ≤
        1000 * (384 * (m : ℝ) ^ 4) := by exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < 256 * (m : ℝ) ^ 5 := by positivity
    have hrat : (b3LbCoeff m : ℝ) / 1000 ≤
        3 / (2 * (m : ℝ)) - 39 / (4 * (2 * (m : ℝ)) ^ 3) - 9 / (8 * (2 * (m : ℝ)) ^ 5) := by
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      have hrhs_eq :
          3 / (2 * (m : ℝ)) - 39 / (4 * (2 * (m : ℝ)) ^ 3) - 9 / (8 * (2 * (m : ℝ)) ^ 5) =
          (384 * (m : ℝ) ^ 4 - 312 * (m : ℝ) ^ 2 - 9) / (256 * (m : ℝ) ^ 5) := by
        field_simp [hm_ne]; ring
      rw [hrhs_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hden_pos]
      linarith
    linarith
  have hsum_le :
      (∑ m ∈ Finset.Ico 1 32, ((32 - m : ℕ) : ℝ) * ((b3LbCoeff m : ℝ) / 1000)) ≤
      ∑ m ∈ Finset.Ico 1 32, ((32 - m : ℕ) : ℝ) * b3GroupKernel (2 * (m : ℝ)) :=
    Finset.sum_le_sum hterm
  have hsum_eval :
      2 * (∑ m ∈ Finset.Ico 1 32, ((32 - m : ℕ) : ℝ) * ((b3LbCoeff m : ℝ) / 1000)) =
        (192000 + 9032 : ℝ) / 1000 := by
    have hpull :
        (∑ m ∈ Finset.Ico 1 32, ((32 - m : ℕ) : ℝ) * ((b3LbCoeff m : ℝ) / 1000)) =
        ((∑ m ∈ Finset.Ico 1 32, (32 - m) * b3LbCoeff m : ℕ) : ℝ) / 1000 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul]; ring
    rw [hpull]
    have hcast : (192000 + 9032 : ℝ) =
        2 * ((∑ m ∈ Finset.Ico 1 32, (32 - m) * b3LbCoeff m : ℕ) : ℝ) := by
      exact_mod_cast b3LbCoeff_sum_eq
    linarith
  have hcast32 : ((32 : ℕ) : ℝ) = 32 := by norm_num
  rw [hcast32]
  linarith

/-- **Global Non-Negative-Type Theorem for the Open Book `B₃ = ℝ ×_{ℓ₂} K_{1,3}`**:
Even though the 5-point configuration `b3Five` is of negative type, the full metric space
`(B₃, dB3)` is **NOT** of negative type (violated at 128 points by `Q(32) ≥ 9.032 > 0`). -/
theorem b3_not_negative_type : ¬ IsNegativeType dB3 := by
  intro hneg
  obtain ⟨hsum, hpos⟩ := b3_negType_128_pos
  have hle := hneg 128 (b3NegTypePts 32) (b3NegTypeWts 32) hsum
  linarith

/-- **Schoenberg Corollary**: `(B₃, √dB3)` does NOT embed isometrically into ANY real
inner-product / Hilbert space! -/
theorem b3_sqrt_not_hilbert {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ ∃ φ : B3Point → E, ∀ x y : B3Point, dB3 x y = ‖φ x - φ y‖ ^ 2 := by
  rintro ⟨φ, hφ⟩
  apply b3_not_negative_type
  have hEq : dB3 = fun x y => ‖φ x - φ y‖ ^ 2 := funext fun x => funext fun y => hφ x y
  rw [hEq]
  exact hilbert_sq_isNegativeType φ

/-! ## 5. Universal Product Negative-Type Dichotomy (`ℝ ×_{ℓ₂} Y`)

For **ANY** metric space `(Y, ρ)` violating Schoenberg's `ρ²` Hilbert condition — i.e. admitting
some finite zero-sum configuration `(u : Fin k → Y, c : Fin k → ℝ)` with
`δ := ∑ a, ∑ b, c a * c b * ρ(u a, u b)² > 0` — the Euclidean product `(ℝ × Y, dProdL2 ρ)`
is **NOT** of negative type (and `(ℝ × Y, √(dProdL2 ρ))` does not embed into any Hilbert space).

*Scope disclosure:* This section formalizes the non-Hilbert `→ ¬ IsNegativeType` direction
(`prod_l2_not_negative_type_of_non_schoenberg`, `prod_l2_sqrt_not_hilbert_of_non_schoenberg`)
and its explicit instantiation on **`ℝ ×_{ℓ₂} ℍ²`** (`prod_l2_hyp2_not_negative_type`, via an
equilateral tripod in `HyperbolicSpace 2`), alongside the explicit 128-point `B₃` witness in §4.
The converse direction (`Y ↪ Hilbert ⇒ ℝ ×_{ℓ₂} Y` of negative type), general tripod-tree
products `ℝ ×_{ℓ₂} T`, and the classical fact `ℍ² ↪ L¹` are paper-level background, not
formalized in Lean. -/

/-- Euclidean product metric `d((t₁, y₁), (t₂, y₂)) = √((t₁ - t₂)² + ρ(y₁, y₂)²)` on `ℝ × Y`. -/
noncomputable def dProdL2 {Y : Type*} (ρ : Y → Y → ℝ) (p q : ℝ × Y) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (ρ p.2 q.2) ^ 2)

/-- Elementary algebraic expansion of `√(h² + r²)` for `h > 0` (zero calculus):
`0 ≤ (h + r²/(2h)) - √(h² + r²) ≤ r⁴/(8 h³)`. -/
private lemma sqrt_sq_add_sq_err {h r : ℝ} (hh : 0 < h) :
    0 ≤ h + r ^ 2 / (2 * h) - Real.sqrt (h ^ 2 + r ^ 2) ∧
    h + r ^ 2 / (2 * h) - Real.sqrt (h ^ 2 + r ^ 2) ≤ r ^ 4 / (8 * h ^ 3) := by
  set s := Real.sqrt (h ^ 2 + r ^ 2)
  have hsq : s ^ 2 = h ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ge : h ≤ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
  have hsh_pos : 0 < s + h := by linarith
  have hden_pos : 0 < 2 * h * (s + h) ^ 2 := by positivity
  have hid : h + r ^ 2 / (2 * h) - s = r ^ 4 / (2 * h * (s + h) ^ 2) := by
    have hne1 : 2 * h ≠ 0 := by linarith
    have hne2 : 2 * h * (s + h) ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hnum : (2 * h ^ 2 + r ^ 2 - 2 * h * s) * (s + h) ^ 2 = r ^ 4 := by
      have hr2 : r ^ 2 = s ^ 2 - h ^ 2 := by linarith
      calc (2 * h ^ 2 + r ^ 2 - 2 * h * s) * (s + h) ^ 2
          = (2 * h ^ 2 + (s ^ 2 - h ^ 2) - 2 * h * s) * (s + h) ^ 2 := by rw [hr2]
        _ = (s ^ 2 - h ^ 2) ^ 2 := by ring
        _ = (r ^ 2) ^ 2 := by rw [hr2]
        _ = r ^ 4 := by ring
    field_simp [hne1, hne2]
    nlinarith [hnum]
  rw [hid]
  refine ⟨by positivity, ?_⟩
  have h8 : 8 * h ^ 3 ≤ 2 * h * (s + h) ^ 2 := by nlinarith [sq_nonneg (s - h)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h8

/-- Elementary harmonic lower bound `∑_{m=1}^{2^p - 1} 1/m ≥ p/2` (pure induction, zero logs). -/
private lemma harmonic_two_pow_ge (p : ℕ) :
    (p : ℝ) / 2 ≤ ∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), (1 : ℝ) / (m : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hsplit : Finset.Ico (1 : ℕ) (2 ^ (p + 1)) =
        Finset.Ico (1 : ℕ) (2 ^ p) ∪ Finset.Ico (2 ^ p) (2 ^ (p + 1)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      have h2 : 2 ^ p ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ p)
      omega
    have hdisj : Disjoint (Finset.Ico (1 : ℕ) (2 ^ p)) (Finset.Ico (2 ^ p) (2 ^ (p + 1))) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Ico] at hm1 hm2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ m ∈ Finset.Ico ((2 : ℕ) ^ p) (2 ^ (p + 1)), (1 : ℝ) / (m : ℝ) := by
      have hle : ∀ m ∈ Finset.Ico ((2 : ℕ) ^ p) (2 ^ (p + 1)),
          (1 : ℝ) / ((2 ^ (p + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
        intro m hm
        simp only [Finset.mem_Ico] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos p) hm.1
          exact_mod_cast this
        have hm_le : (m : ℝ) ≤ ((2 ^ (p + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hm.2
        exact one_div_le_one_div_of_le hm_pos hm_le
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      have hcard : 2 ^ (p + 1) - 2 ^ p = 2 ^ p := by
        rw [pow_succ]; omega
      rw [hcard] at hsum
      have heq : ((2 ^ p : ℕ) : ℝ) * (1 / ((2 ^ (p + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        have hpos : (2 : ℝ) ^ p ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [hpos]
      linarith
    push_cast
    linarith

/-- General symmetric Toeplitz sum identity for any function `f : ℝ → ℝ` evaluated at `|i - j| * L`. -/
private lemma toeplitz_sum_eq (f : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    (∑ s : Fin N, ∑ t : Fin N, f (|((s.val : ℝ) - (t.val : ℝ))| * L)) =
      (N : ℝ) * f 0 + 2 * ∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * f ((m : ℝ) * L) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit :
        (∑ s : Fin (N + 1), ∑ t : Fin (N + 1), f (|((s.val : ℝ) - (t.val : ℝ))| * L)) =
        (∑ s : Fin N, ∑ t : Fin N, f (|((s.val : ℝ) - (t.val : ℝ))| * L)) +
        2 * (∑ s : Fin N, f (|((N : ℝ) - (s.val : ℝ))| * L)) + f 0 := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_add_distrib]
      have hdiag : f (|((Fin.last N).val : ℝ) - ((Fin.last N).val : ℝ)| * L) = f 0 := by
        rw [sub_self, abs_zero, zero_mul]
      have hsym : (∑ s : Fin N, f (|((s.castSucc).val : ℝ) - ((Fin.last N).val : ℝ)| * L)) =
          ∑ s : Fin N, f (|((N : ℝ) - (s.val : ℝ))| * L) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [abs_sub_comm]
      have hsym2 : (∑ t : Fin N, f (|((Fin.last N).val : ℝ) - ((t.castSucc).val : ℝ)| * L)) =
          ∑ s : Fin N, f (|((N : ℝ) - (s.val : ℝ))| * L) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [hdiag, hsym, hsym2]
      simp only [Fin.val_castSucc]
      ring
    have hbij : (∑ s : Fin N, f (|((N : ℝ) - (s.val : ℝ))| * L)) =
        ∑ m ∈ Finset.Ico 1 (N + 1), f ((m : ℝ) * L) := by
      refine Finset.sum_nbij (fun s : Fin N => N - s.val) ?_ ?_ ?_ ?_
      · intro s _; simp only [Finset.mem_Ico]; omega
      · intro s₁ _ s₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        exact ⟨⟨N - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
      · intro s _
        congr 2
        have hle : (s.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt s.isLt
        rw [abs_of_nonneg (sub_nonneg.mpr hle), Nat.cast_sub (le_of_lt s.isLt)]
    have hrhs :
        (∑ m ∈ Finset.Ico 1 (N + 1), ((N + 1 - m : ℕ) : ℝ) * f ((m : ℝ) * L)) =
        (∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * f ((m : ℝ) * L)) +
        ∑ m ∈ Finset.Ico 1 (N + 1), f ((m : ℝ) * L) := by
      cases N with
      | zero => simp
      | succ M =>
        have hIco : Finset.Ico 1 (M + 1 + 1) = insert (M + 1) (Finset.Ico 1 (M + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : M + 1 ∉ Finset.Ico 1 (M + 1) := by simp
        rw [hIco, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hterm :
            (∑ m ∈ Finset.Ico 1 (M + 1), ((M + 1 + 1 - m : ℕ) : ℝ) * f ((m : ℝ) * L)) =
            (∑ m ∈ Finset.Ico 1 (M + 1), ((M + 1 - m : ℕ) : ℝ) * f ((m : ℝ) * L)) +
            ∑ m ∈ Finset.Ico 1 (M + 1), f ((m : ℝ) * L) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_Ico] at hm
          have hsub : M + 1 + 1 - m = (M + 1 - m) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]; ring
        rw [hterm]
        have h1 : M + 1 + 1 - (M + 1) = 1 := by omega
        rw [h1, Nat.cast_one, one_mul]; ring
    rw [hsplit, ih, hbij, hrhs]
    push_cast; ring

/-- **Universal Product Negative-Type Dichotomy (Non-Hilbert Direction)**:
Let `(Y, ρ)` be ANY space with a real distance function `ρ` admitting a finite zero-sum
configuration `(u : Fin k → Y, c : Fin k → ℝ)` violating Schoenberg's `ρ²` Hilbert condition:
$$\sum_{a=0}^{k-1} c_a = 0 \qquad\text{and}\qquad \delta := \sum_{a,b} c_a c_b \, \rho(u_a, u_b)^2 > 0.$$
Then the Euclidean product `(ℝ × Y, dProdL2 ρ)` is **NOT** of negative type!
(Proof: stack `2^{p+1}` copies of `(u, c)` along `ℝ` at spacing `L = 1 + √(E/(2δ))`; the slice
kernel satisfies `K(m L) ≥ δ / (4 m L)` for every `m ≥ 1`, so `Q(2^{p+1}) ≥ 2^{p+1}(K(0) + pδ/(8L)) > 0`
for large `p`.) -/
theorem prod_l2_not_negative_type_of_non_schoenberg {Y : Type*} (ρ : Y → Y → ℝ)
    {k : ℕ} (u : Fin k → Y) (c : Fin k → ℝ)
    (hsum : ∑ a : Fin k, c a = 0)
    (hδ : 0 < ∑ a : Fin k, ∑ b : Fin k, c a * c b * (ρ (u a) (u b)) ^ 2) :
    ¬ IsNegativeType (dProdL2 ρ) := by
  intro hneg
  set δ : ℝ := ∑ a : Fin k, ∑ b : Fin k, c a * c b * (ρ (u a) (u b)) ^ 2
  set E : ℝ := ∑ a : Fin k, ∑ b : Fin k, |c a * c b| * (ρ (u a) (u b)) ^ 4
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  let K : ℝ → ℝ := fun h =>
    ∑ a : Fin k, ∑ b : Fin k, c a * c b * Real.sqrt (h ^ 2 + (ρ (u a) (u b)) ^ 2)
  have hK_ge : ∀ h : ℝ, 0 < h → δ / (2 * h) - E / (8 * h ^ 3) ≤ K h := by
    intro h hh
    have hzero : (∑ a : Fin k, ∑ b : Fin k, c a * c b * h) = 0 := by
      have h1 : (∑ a : Fin k, ∑ b : Fin k, c a * c b * h) =
          h * (∑ a : Fin k, c a) * (∑ b : Fin k, c b) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1, hsum]; ring
    have hlin : (∑ a : Fin k, ∑ b : Fin k, c a * c b * ((ρ (u a) (u b)) ^ 2 / (2 * h))) =
        δ / (2 * h) := by
      dsimp only [δ]; simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have herr_sum : (∑ a : Fin k, ∑ b : Fin k,
        |c a * c b| * ((ρ (u a) (u b)) ^ 4 / (8 * h ^ 3))) = E / (8 * h ^ 3) := by
      dsimp only [E]; simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hpt : ∀ a b : Fin k,
        c a * c b * h + c a * c b * ((ρ (u a) (u b)) ^ 2 / (2 * h)) -
          |c a * c b| * ((ρ (u a) (u b)) ^ 4 / (8 * h ^ 3)) ≤
        c a * c b * Real.sqrt (h ^ 2 + (ρ (u a) (u b)) ^ 2) := by
      intro a b
      obtain ⟨he0, he1⟩ := sqrt_sq_add_sq_err (r := ρ (u a) (u b)) hh
      set err := h + (ρ (u a) (u b)) ^ 2 / (2 * h) - Real.sqrt (h ^ 2 + (ρ (u a) (u b)) ^ 2)
      have habs : c a * c b * err ≤ |c a * c b| * ((ρ (u a) (u b)) ^ 4 / (8 * h ^ 3)) :=
        le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) he0)
          (mul_le_mul_of_nonneg_left he1 (abs_nonneg _))
      have heq : c a * c b * Real.sqrt (h ^ 2 + (ρ (u a) (u b)) ^ 2) =
          c a * c b * h + c a * c b * ((ρ (u a) (u b)) ^ 2 / (2 * h)) - c a * c b * err := by
        dsimp only [err]; ring
      linarith
    have hsum_ineq := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt a b
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_ineq
    rw [hzero, hlin, herr_sum, zero_add] at hsum_ineq
    exact hsum_ineq
  set L : ℝ := 1 + Real.sqrt (E / (2 * δ))
  have hL_ge1 : 1 ≤ L := by linarith [Real.sqrt_nonneg (E / (2 * δ))]
  have hL_pos : 0 < L := by linarith
  have hE_le : E ≤ 2 * δ * L ^ 2 := by
    have hsq : E / (2 * δ) ≤ L ^ 2 := by
      have hle : Real.sqrt (E / (2 * δ)) ≤ L := by linarith
      have hsq1 : (Real.sqrt (E / (2 * δ))) ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (div_nonneg hE_nn (by linarith))] at hsq1
    linarith [(div_le_iff₀ (by linarith : 0 < 2 * δ)).mp hsq]
  have hKm_ge : ∀ m : ℕ, 1 ≤ m → δ / (4 * ((m : ℝ) * L)) ≤ K ((m : ℝ) * L) := by
    intro m hm
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hh_pos : 0 < (m : ℝ) * L := by positivity
    have hk := hK_ge ((m : ℝ) * L) hh_pos
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hE_bd : E / (8 * ((m : ℝ) * L) ^ 3) ≤ δ / (4 * ((m : ℝ) * L)) := by
      have hden1 : 0 < 8 * ((m : ℝ) * L) ^ 3 := by positivity
      have hden2 : 0 < 4 * ((m : ℝ) * L) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have h1 : E * (4 * ((m : ℝ) * L)) ≤ (2 * δ * L ^ 2) * (4 * ((m : ℝ) * L)) :=
        mul_le_mul_of_nonneg_right hE_le (le_of_lt hden2)
      have h2 : (2 * δ * L ^ 2) * (4 * ((m : ℝ) * L)) ≤ δ * (8 * ((m : ℝ) * L) ^ 3) := by
        have : δ * (8 * ((m : ℝ) * L) ^ 3) - (2 * δ * L ^ 2) * (4 * ((m : ℝ) * L)) =
            8 * δ * L ^ 3 * (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by ring
        nlinarith [mul_nonneg (by positivity : 0 ≤ 8 * δ * L ^ 3 * (m : ℝ)) (by linarith : 0 ≤ (m : ℝ) ^ 2 - 1)]
      linarith
    have hhalf : δ / (2 * ((m : ℝ) * L)) - δ / (4 * ((m : ℝ) * L)) = δ / (4 * ((m : ℝ) * L)) := by
      have hne : (m : ℝ) * L ≠ 0 := ne_of_gt hh_pos
      field_simp [hne]; ring
    linarith
  obtain ⟨p, hp⟩ := exists_nat_gt (8 * L * |K 0| / δ)
  set N : ℕ := 2 ^ (p + 1)
  let pts : Fin (N * k) → ℝ × Y := fun idx =>
    let q := finProdFinEquiv.symm idx
    ((q.1.val : ℝ) * L, u q.2)
  let wts : Fin (N * k) → ℝ := fun idx => c (finProdFinEquiv.symm idx).2
  have hwts_sum : ∑ idx : Fin (N * k), wts idx = 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [wts, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    simp [hsum]
  have hQ_le : (∑ i : Fin (N * k), ∑ j : Fin (N * k), wts i * wts j * dProdL2 ρ (pts i) (pts j)) ≤ 0 :=
    hneg (N * k) pts wts hwts_sum
  have hQ_eq : (∑ i : Fin (N * k), ∑ j : Fin (N * k), wts i * wts j * dProdL2 ρ (pts i) (pts j)) =
      (N : ℝ) * K 0 + 2 * ∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp_rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [wts, pts, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hfactor :
        (∑ s : Fin N, ∑ a : Fin k, ∑ t : Fin N, ∑ b : Fin k,
          c a * c b * dProdL2 ρ ((s.val : ℝ) * L, u a) ((t.val : ℝ) * L, u b)) =
        ∑ s : Fin N, ∑ t : Fin N, K (|((s.val : ℝ) - (t.val : ℝ))| * L) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [K, dProdL2]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 2
      have hsq : ((s.val : ℝ) * L - (t.val : ℝ) * L) ^ 2 =
          (|((s.val : ℝ) - (t.val : ℝ))| * L) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [hsq]
    rw [hfactor]
    exact toeplitz_sum_eq K L N
  have hsub : Finset.Ico 1 (2 ^ p) ⊆ Finset.Ico 1 N := by
    intro m hm
    simp only [Finset.mem_Ico] at hm ⊢
    exact ⟨hm.1, lt_of_lt_of_le hm.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ p))⟩
  have htail_ge :
      (N : ℝ) * (δ / (8 * L) * (p : ℝ)) ≤
      2 * ∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L) := by
    have hnn : ∀ m ∈ Finset.Ico 1 N, 0 ≤ ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      exact mul_nonneg (Nat.cast_nonneg _)
        (le_trans (by positivity : (0 : ℝ) ≤ δ / (4 * ((m : ℝ) * L))) (hKm_ge m hm1))
    have hdrop :
        (∑ m ∈ Finset.Ico 1 (2 ^ p), ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L)) ≤
        ∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnn m hm
    have hlow :
        (∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), ((2 ^ p : ℕ) : ℝ) * (δ / (4 * ((m : ℝ) * L)))) ≤
        ∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L) := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_Ico] at hm
      have hNm : 2 ^ p ≤ N - m := by
        dsimp only [N]; rw [pow_succ]; omega
      have hNmR : ((2 ^ p : ℕ) : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast hNm
      exact mul_le_mul hNmR (hKm_ge m hm.1) (by positivity) (Nat.cast_nonneg _)
    have hfactor :
        (∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), ((2 ^ p : ℕ) : ℝ) * (δ / (4 * ((m : ℝ) * L)))) =
        ((2 ^ p : ℕ) : ℝ) * (δ / (4 * L)) * (∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hharm := harmonic_two_pow_ge p
    have hN_eq : (N : ℝ) = 2 * ((2 ^ p : ℕ) : ℝ) := by
      dsimp only [N]; push_cast; rw [pow_succ]; ring
    have hmul := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ ((2 ^ p : ℕ) : ℝ) * (δ / (4 * L)))
    calc (N : ℝ) * (δ / (8 * L) * (p : ℝ))
        = 2 * (((2 ^ p : ℕ) : ℝ) * (δ / (4 * L)) * ((p : ℝ) / 2)) := by rw [hN_eq]; ring
      _ ≤ 2 * (((2 ^ p : ℕ) : ℝ) * (δ / (4 * L)) * (∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), (1 : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 * (∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), ((2 ^ p : ℕ) : ℝ) * (δ / (4 * ((m : ℝ) * L)))) := by
          rw [hfactor]
      _ ≤ 2 * ∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ p), ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ ≤ 2 * ∑ m ∈ Finset.Ico 1 N, ((N - m : ℕ) : ℝ) * K ((m : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hdrop (by norm_num)
  have hpos_fac : 0 < K 0 + δ / (8 * L) * (p : ℝ) := by
    have h1 : 8 * L * |K 0| < δ * (p : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hp]
    have h2 : |K 0| < δ / (8 * L) * (p : ℝ) := by
      rw [show δ / (8 * L) * (p : ℝ) = (δ * (p : ℝ)) / (8 * L) by ring]
      exact (lt_div_iff₀ (by positivity : 0 < 8 * L)).mpr (by linarith)
    linarith [neg_abs_le (K 0)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hQ_pos : 0 < (N : ℝ) * (K 0 + δ / (8 * L) * (p : ℝ)) := mul_pos hN_pos hpos_fac
  rw [hQ_eq] at hQ_le
  linarith

/-- **Universal Product Schoenberg Corollary**: If `(Y, ρ)` violates Schoenberg's `ρ²` Hilbert
condition, then `(ℝ × Y, √(dProdL2 ρ))` does NOT embed isometrically into ANY real inner-product
or Hilbert space! -/
theorem prod_l2_sqrt_not_hilbert_of_non_schoenberg {Y : Type*} (ρ : Y → Y → ℝ)
    {k : ℕ} (u : Fin k → Y) (c : Fin k → ℝ)
    (hsum : ∑ a : Fin k, c a = 0)
    (hδ : 0 < ∑ a : Fin k, ∑ b : Fin k, c a * c b * (ρ (u a) (u b)) ^ 2)
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ ∃ φ : ℝ × Y → E, ∀ p q : ℝ × Y, dProdL2 ρ p q = ‖φ p - φ q‖ ^ 2 := by
  rintro ⟨φ, hφ⟩
  apply prod_l2_not_negative_type_of_non_schoenberg ρ u c hsum hδ
  have hEq : dProdL2 ρ = fun p q => ‖φ p - φ q‖ ^ 2 := funext fun p => funext fun q => hφ p q
  rw [hEq]
  exact hilbert_sq_isNegativeType φ

/-! ### Explicit Application: `ℝ ×_{ℓ₂} ℍ²` is NOT of Negative Type -/

/-- Explicit equilateral tripod `(O, p₀, p₁, p₂)` in the Lorentz hyperboloid `HyperbolicSpace 2`
at hyperbolic radius `R = 2 ln 2` (`cosh R = 17/8`, `sinh R = 15/8`). -/
noncomputable def hyp2TripodPts : Fin 4 → HyperbolicSpace 2
  | 0 => HyperbolicSpace.origin 2
  | 1 =>
    { t := 17 / 8
      x := ![15 / 8, 0]
      t_pos := by norm_num
      hyperboloid := by rw [Fin.sum_univ_two]; norm_num }
  | 2 =>
    { t := 17 / 8
      x := ![-(15 / 16), 15 * Real.sqrt 3 / 16]
      t_pos := by norm_num
      hyperboloid := by
        rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [h3] }
  | 3 =>
    { t := 17 / 8
      x := ![-(15 / 16), -(15 * Real.sqrt 3 / 16)]
      t_pos := by norm_num
      hyperboloid := by
        rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [h3] }

/-- **Hyperbolic Product Obstruction**: `ℝ ×_{ℓ₂} ℍ²` is NOT of negative type (whereas `ℍ²`
itself is classically `L¹`-embeddable / of negative type; paper-level background). -/
theorem prod_l2_hyp2_not_negative_type :
    ¬ IsNegativeType (dProdL2 (@HyperbolicSpace.hypDist 2)) := by
  let c : Fin 4 → ℝ := ![-3, 1, 1, 1]
  have hsum : ∑ a : Fin 4, c a = 0 := by rw [Fin.sum_univ_four]; dsimp only [c]; norm_num
  set R : ℝ := 2 * Real.log 2
  set L : ℝ := Real.arcosh (803 / 128)
  have hR_pos : 0 < R := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hcoshR : Real.cosh R = 17 / 8 := by
    rw [Real.cosh_eq]
    have hexp : Real.exp R = 4 := by
      dsimp only [R]
      rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by norm_num)]
      norm_num
    rw [Real.exp_neg, hexp]; norm_num
  have hdist_hub : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      HyperbolicSpace.hypDist (hyp2TripodPts 0) (hyp2TripodPts j) = R := by
    intro j hj
    have hinner : -HyperbolicSpace.minkowskiInner (hyp2TripodPts 0) (hyp2TripodPts j) = 17 / 8 := by
      fin_cases j <;> simp at hj <;>
        simp [HyperbolicSpace.minkowskiInner, hyp2TripodPts, HyperbolicSpace.origin, Fin.sum_univ_two]
    unfold HyperbolicSpace.hypDist
    rw [hinner, ← hcoshR, Real.arcosh_cosh (le_of_lt hR_pos)]
  have hdist_leaf : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      HyperbolicSpace.hypDist (hyp2TripodPts i) (hyp2TripodPts j) = L := by
    intro i j hi hj hij
    have hinner : -HyperbolicSpace.minkowskiInner (hyp2TripodPts i) (hyp2TripodPts j) = 803 / 128 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd rfl hij
        | (simp only [HyperbolicSpace.minkowskiInner, hyp2TripodPts, Fin.sum_univ_two,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; nlinarith [h3])
    unfold HyperbolicSpace.hypDist
    rw [hinner]
  have hL_gt : (7 / 4 : ℝ) * R < L := by
    have hL_nn : 0 ≤ L := Real.arcosh_nonneg (by norm_num)
    have h74_nn : 0 ≤ (7 / 4 : ℝ) * R := by linarith
    have hcoshL : Real.cosh L = 803 / 128 := Real.cosh_arcosh (by norm_num)
    have hcosh_lt : Real.cosh ((7 / 4 : ℝ) * R) < Real.cosh L := by
      rw [hcoshL, Real.cosh_eq]
      set e : ℝ := Real.exp ((7 / 4 : ℝ) * R)
      have he_pos : 0 < e := Real.exp_pos _
      have he_sq : e ^ 2 = 128 := by
        dsimp only [e, R]
        rw [← Real.exp_nat_mul]
        have harg : (2 : ℕ) * ((7 / 4 : ℝ) * (2 * Real.log 2)) = Real.log ((2 : ℝ) ^ (7 : ℕ)) := by
          rw [Real.log_pow]; push_cast; ring
        rw [harg, Real.exp_log (by norm_num)]; norm_num
      have he_lt12 : e < 12 := by nlinarith [he_pos, he_sq]
      have he_gt11 : 11 < e := by nlinarith [he_pos, he_sq]
      have hinv_lt : e⁻¹ < 1 / 4 := by
        rw [inv_lt_comm₀ he_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
      rw [Real.exp_neg]
      linarith
    have hmono := (Real.cosh_lt_cosh).mp hcosh_lt
    rwa [abs_of_nonneg h74_nn, abs_of_nonneg hL_nn] at hmono
  have hδ : 0 < ∑ a : Fin 4, ∑ b : Fin 4,
      c a * c b * (HyperbolicSpace.hypDist (hyp2TripodPts a) (hyp2TripodPts b)) ^ 2 := by
    have h01 : HyperbolicSpace.hypDist (hyp2TripodPts 0) (hyp2TripodPts 1) = R := hdist_hub 1 (by decide)
    have h02 : HyperbolicSpace.hypDist (hyp2TripodPts 0) (hyp2TripodPts 2) = R := hdist_hub 2 (by decide)
    have h03 : HyperbolicSpace.hypDist (hyp2TripodPts 0) (hyp2TripodPts 3) = R := hdist_hub 3 (by decide)
    have h12 : HyperbolicSpace.hypDist (hyp2TripodPts 1) (hyp2TripodPts 2) = L :=
      hdist_leaf 1 2 (by decide) (by decide) (by decide)
    have h13 : HyperbolicSpace.hypDist (hyp2TripodPts 1) (hyp2TripodPts 3) = L :=
      hdist_leaf 1 3 (by decide) (by decide) (by decide)
    have h23 : HyperbolicSpace.hypDist (hyp2TripodPts 2) (hyp2TripodPts 3) = L :=
      hdist_leaf 2 3 (by decide) (by decide) (by decide)
    have h10 : HyperbolicSpace.hypDist (hyp2TripodPts 1) (hyp2TripodPts 0) = R := by
      rw [HyperbolicSpace.hypDist_comm]; exact h01
    have h20 : HyperbolicSpace.hypDist (hyp2TripodPts 2) (hyp2TripodPts 0) = R := by
      rw [HyperbolicSpace.hypDist_comm]; exact h02
    have h30 : HyperbolicSpace.hypDist (hyp2TripodPts 3) (hyp2TripodPts 0) = R := by
      rw [HyperbolicSpace.hypDist_comm]; exact h03
    have h21 : HyperbolicSpace.hypDist (hyp2TripodPts 2) (hyp2TripodPts 1) = L := by
      rw [HyperbolicSpace.hypDist_comm]; exact h12
    have h31 : HyperbolicSpace.hypDist (hyp2TripodPts 3) (hyp2TripodPts 1) = L := by
      rw [HyperbolicSpace.hypDist_comm]; exact h13
    have h32 : HyperbolicSpace.hypDist (hyp2TripodPts 3) (hyp2TripodPts 2) = L := by
      rw [HyperbolicSpace.hypDist_comm]; exact h23
    rw [Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_four]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, HyperbolicSpace.hypDist_self,
      h01, h02, h03, h10, h20, h30, h12, h13, h23, h21, h31, h32]
    nlinarith [hR_pos, hL_gt]
  exact prod_l2_not_negative_type_of_non_schoenberg (@HyperbolicSpace.hypDist 2) hyp2TripodPts c hsum hδ

end OpenBookB3Witness

end HyperbolicTensorSpectrum
