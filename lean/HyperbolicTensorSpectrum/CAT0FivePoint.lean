import HyperbolicTensorSpectrum.SiteTensor
import HyperbolicTensorSpectrum.OpenBookB3Witness
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Global CAT(0) Five-Point Elliptic Frontier & Sharp Spectral-Rate Corollary

This module proves the global $\mathrm{CAT}(0)$ five-point elliptic frontier theorem (Theorem B1)
completely from first principles in Lean `v4.36.0` (0 `sorry`, 0 custom axioms, 0 `native_decide`,
strictly within `[propext, Classical.choice, Quot.sound]`), together with its open-book $B_3$
sharpness witnesses and its explicit-hypothesis spectral-rate corollary for the Okamura–Seymour
instance $K_{2,3}$:

1. **Bridson–Haefliger CAT(0) Geodesic Comparison (`HasCAT0Geodesic`)**:
   A pseudometric space `(X, d)` has a CAT(0) geodesic segment between `A` and `B` if there exists
   `γ : ℝ → X` such that for all `t ∈ [0, 1]` and all `p : X`,
   $$d(p, \gamma(t))^2 \le (1 - t)\,d(p, A)^2 + t\,d(p, B)^2 - t(1 - t)\,d(A, B)^2.$$
2. **Global CAT(0) Elliptic Frontier (`cat0_five_point_elliptic_bound`, Theorem B1)**:
   For every $\alpha \in [0, 1]$ and $\beta = \sqrt{1 - \alpha^2/9}$ (so $\alpha^2 + 9\beta^2 = 9$),
   and any five points $A, B, p_1, p_2, p_3$ in any pseudometric space with a CAT(0) geodesic
   segment $[A, B]$,
   $$C \ge \alpha\,d(A, B) + \beta\,P,$$
   where $C = \sum_{j=1}^3 (d(A, p_j) + d(B, p_j))$ and $P = d(p_1, p_2) + d(p_1, p_3) + d(p_2, p_3)$.
3. **Two Headline Specializations**:
   - `cat0_five_point_bound_two_sqrt_two_div_three` ($\alpha = 1$, $\beta = 2\sqrt{2}/3$):
     $$C \ge d(A, B) + \frac{2\sqrt{2}}{3}\,P.$$
   - `cat0_five_point_uniform_three_div_sqrt_ten` ($\alpha = \beta = 3/\sqrt{10}$):
     $$C \ge \frac{3}{\sqrt{10}}\bigl(d(A, B) + P\bigr).$$
4. **Sharpness in the Three-Sheet Open Book $B_3 = \mathbb{R} \times_{\ell_2} T_3$**:
   - `b3_elliptic_extremizer_sharp`: for every $\alpha \in (0, 1]$ and $\beta = \sqrt{1 - \alpha^2/9}$,
     $A = (-1; o)$, $B = (1; o)$, $p_j = (0; j, 3\beta/\alpha)$ attains exact equality.
   - `b3UniformExtremizer_attains_three_div_sqrt_ten` and `b3_uniform_extremizer_optimal_over_all_x`:
     at $x = 3$, $(d_{01}, C, P) = (2, 6\sqrt{10}, 18)$ attains exact equality $C = \frac{3}{\sqrt{10}}(d_{01} + P)$,
     and $6\sqrt{1+x^2}/(2+6x) \ge 3/\sqrt{10}$ for all $x \ge 0$ (with equality iff $x = 3$).
5. **Explicit-Hypothesis Spectral Corollary (Honest ETG Theorem 4.3 Interface)**:
   - `spectral_k23_uniform_rate_ge_three_div_sqrt_ten` and `spectral_k23_rate_ratio_ge_three_div_sqrt_ten`:
     Taking as an **explicit hypothesis** (never an axiom) that a five-site spectral point
     $F \in \Delta(\mathcal{T}_{\mathrm{Fin}\,5}(k))$ embeds isometrically into a pseudometric space
     with a CAT(0) geodesic segment between the images of sites `0` and `1` (the geometric consequence
     of OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, Nov 24, 2026, Cor. 3.4 &
     Thm. 4.3), we prove
     $$C_F \ge \frac{3}{\sqrt{10}}\bigl(d_F(0, 1) + P_F\bigr)$$
     and hence $C_F / (d_F(0, 1) + P_F) \ge 3/\sqrt{10} \approx 0.948683$.
6. **Okamura–Seymour Rate Hierarchy & $\omega \le 9/4$ Comparisons**:
   - `okamura_seymour_rate_hierarchy`:
     $3/4 < 6/7 < 9/10 < 2\sqrt{2}/3 < (2 - 2\sqrt{2}/3)^{-1} < 3/\sqrt{10} < 1$.
   - `omega_nine_fourths_benchmarks`:
     exact arithmetic for $\omega = 9/4$ ($\omega/(2(\omega-1)) = 9/10$, $(\omega+6)/(4\omega) = 11/12$,
     and $3/\sqrt{2} < 9/4$).
-/

open scoped BigOperators
open HyperbolicTensorSpectrum.SiteTensor
open HyperbolicTensorSpectrum.OpenBookB3Witness

namespace HyperbolicTensorSpectrum

namespace CAT0FivePoint

/-! ### 1. Pseudometric & Bridson–Haefliger CAT(0) Geodesic Comparison -/

/-- Minimal pseudometric axioms needed for the five-point CAT(0) proof. -/
structure IsPseudometric {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- Bridson–Haefliger CAT(0) comparison condition along a geodesic segment `[A, B]`
between two points `A, B` in `(X, d)`: there exists `γ : ℝ → X` such that for every
`t ∈ [0, 1]` and every `p : X`,
`d p (γ t)^2 ≤ (1 - t) * d p A^2 + t * d p B^2 - t * (1 - t) * d A B^2`. -/
def HasCAT0Geodesic {X : Type*} (d : X → X → ℝ) (A B : X) : Prop :=
  ∃ γ : ℝ → X, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : X,
    d p (γ t) ^ 2 ≤ (1 - t) * d p A ^ 2 + t * d p B ^ 2 - t * (1 - t) * d A B ^ 2

/-- Euclidean distance in `ℝ × ℝ`. -/
noncomputable def euclidDist (z w : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)

/-- Vertical component `η(u) = √(1 - u²)` of the upper semicircle unit vector `ν(u) = (u, η(u))`. -/
noncomputable def eta (u : ℝ) : ℝ := Real.sqrt (1 - u ^ 2)

private lemma eta_nonneg (u : ℝ) : 0 ≤ eta u := Real.sqrt_nonneg _

private lemma eta_sq {u : ℝ} (hu : |u| ≤ 1) : eta u ^ 2 = 1 - u ^ 2 := by
  unfold eta
  have h1 : u ^ 2 ≤ 1 := by
    have := abs_le.mp hu
    nlinarith
  exact Real.sq_sqrt (by linarith)

/-! ### 2. Step 1: Comparison Points in the Upper Half-Plane -/

private lemma comparison_point_exists {X : Type*} {d : X → X → ℝ}
    (hd : IsPseudometric d) {A B : X} (hAB : d A B = 2)
    {γ : ℝ → X}
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : X,
      d p (γ t) ^ 2 ≤ (1 - t) * d p A ^ 2 + t * d p B ^ 2 - t * (1 - t) * d A B ^ 2)
    (p : X) :
    ∃ z : ℝ × ℝ, 0 ≤ z.2 ∧
      euclidDist z (-1, 0) = d A p ∧
      euclidDist z (1, 0) = d B p ∧
      ∀ β ∈ Set.Icc (-1 : ℝ) 1, d p (γ ((1 + β) / 2)) ≤ euclidDist z (β, 0) := by
  let a := d A p
  let b := d B p
  have ha : 0 ≤ a := hd.nonneg A p
  have hb : 0 ≤ b := hd.nonneg B p
  have htri1 : 2 ≤ a + b := by
    have := hd.triangle A p B
    rw [hAB, hd.symm p B] at this
    exact this
  have htri2 : a - b ≤ 2 := by
    have := hd.triangle A B p
    rw [hAB] at this
    linarith
  have htri3 : b - a ≤ 2 := by
    have := hd.triangle B A p
    rw [hd.symm B A, hAB] at this
    linarith
  let x := (a ^ 2 - b ^ 2) / 4
  have hrad : 0 ≤ a ^ 2 - (x + 1) ^ 2 := by
    have hfac : 16 * (a ^ 2 - (x + 1) ^ 2) =
        ((a + b) ^ 2 - 4) * (4 - (a - b) ^ 2) := by
      dsimp [x]; ring
    have h1 : 0 ≤ (a + b) ^ 2 - 4 := by nlinarith
    have h2 : 0 ≤ 4 - (a - b) ^ 2 := by nlinarith
    have hmul : 0 ≤ ((a + b) ^ 2 - 4) * (4 - (a - b) ^ 2) := mul_nonneg h1 h2
    linarith
  let t := Real.sqrt (a ^ 2 - (x + 1) ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = a ^ 2 - (x + 1) ^ 2 := Real.sq_sqrt hrad
  refine ⟨(x, t), ht, ?_, ?_, ?_⟩
  · unfold euclidDist
    simp only [sub_neg_eq_add, sub_zero]
    have heq : (x + 1) ^ 2 + t ^ 2 = a ^ 2 := by linarith
    rw [heq, Real.sqrt_sq ha]
  · unfold euclidDist
    simp only [sub_zero]
    have heq : (x - 1) ^ 2 + t ^ 2 = b ^ 2 := by
      have hx : 4 * x = a ^ 2 - b ^ 2 := by dsimp [x]; ring
      nlinarith
    rw [heq, Real.sqrt_sq hb]
  · intro β hβ
    have hs : (1 + β) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hβ.1, hβ.2]
    have hcat := hγ ((1 + β) / 2) hs p
    rw [hd.symm p A, hd.symm p B, hAB] at hcat
    have hstewart : (1 - (1 + β) / 2) * a ^ 2 + ((1 + β) / 2) * b ^ 2 -
        ((1 + β) / 2) * (1 - (1 + β) / 2) * 2 ^ 2 = (x - β) ^ 2 + t ^ 2 := by
      rw [htsq]
      dsimp [x]
      ring
    rw [hstewart] at hcat
    have hsq := Real.sqrt_le_sqrt hcat
    rw [Real.sqrt_sq (hd.nonneg p _)] at hsq
    unfold euclidDist
    simpa only [sub_zero] using hsq

/-! ### 3. Step 2: Elementary Dual Slope Representation on `[-1, 1]` -/

private lemma sqrt_upper_quad {r u ε : ℝ} (hr : 0 < r) (hu : |u| ≤ 1)
    (hε : |ε| ≤ r / 4) :
    Real.sqrt (r ^ 2 - 2 * ε * r * u + ε ^ 2) ≤ r - ε * u + ε ^ 2 / r := by
  have habs_u : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  have habs_e : -(r / 4) ≤ ε ∧ ε ≤ r / 4 := abs_le.mp hε
  have h1 : 0 ≤ r - ε * u + ε ^ 2 / r := by
    have hterm : ε * u ≤ r / 4 := by nlinarith
    have hsq : 0 ≤ ε ^ 2 / r := div_nonneg (sq_nonneg ε) (le_of_lt hr)
    linarith
  have hdiff : (r - ε * u + ε ^ 2 / r) ^ 2 - (r ^ 2 - 2 * ε * r * u + ε ^ 2) =
      ε ^ 2 * (1 + u ^ 2 - 2 * (ε / r) * u + (ε / r) ^ 2) := by
    field_simp [ne_of_gt hr]
    ring
  have hinner : 0 ≤ 1 + u ^ 2 - 2 * (ε / r) * u + (ε / r) ^ 2 := by
    have hfrac : -(1 / 4 : ℝ) ≤ ε / r ∧ ε / r ≤ 1 / 4 := by
      constructor
      · rw [le_div_iff₀ hr]; linarith
      · rw [div_le_iff₀ hr]; linarith
    have hprod : 2 * (ε / r) * u ≤ 1 / 2 := by nlinarith
    nlinarith [sq_nonneg u, sq_nonneg (ε / r)]
  have hle_sq : r ^ 2 - 2 * ε * r * u + ε ^ 2 ≤ (r - ε * u + ε ^ 2 / r) ^ 2 := by
    have hmul : 0 ≤ ε ^ 2 * (1 + u ^ 2 - 2 * (ε / r) * u + (ε / r) ^ 2) :=
      mul_nonneg (sq_nonneg ε) hinner
    linarith
  have hsr := Real.sqrt_le_sqrt hle_sq
  rwa [Real.sqrt_sq h1] at hsr

private lemma planar_segment_dual_slopes (z₁ z₂ : ℝ × ℝ) (ht₁ : 0 ≤ z₁.2) (ht₂ : 0 ≤ z₂.2) :
    ∃ β ∈ Set.Icc (-1 : ℝ) 1, ∃ u u' : ℝ, |u| ≤ 1 ∧ |u'| ≤ 1 ∧
      euclidDist z₁ (β, 0) + euclidDist z₂ (β, 0) =
        u * z₁.1 + eta u * z₁.2 + u' * z₂.1 + eta u' * z₂.2 - |u + u'| := by
  let f : ℝ → ℝ := fun β => euclidDist z₁ (β, 0) + euclidDist z₂ (β, 0)
  have hf_cont : Continuous f := by
    unfold f euclidDist
    simp only [sub_zero]
    fun_prop
  obtain ⟨β, hβ, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
      hf_cont.continuousOn
  let r₁ := euclidDist z₁ (β, 0)
  let r₂ := euclidDist z₂ (β, 0)
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hcoord : ∀ (z : ℝ × ℝ) (hz : 0 ≤ z.2),
      euclidDist z (β, 0) = 0 → z.1 = β ∧ z.2 = 0 := by
    intro z hz h0
    unfold euclidDist at h0
    simp only [sub_zero] at h0
    have hsq : (z.1 - β) ^ 2 + z.2 ^ 2 = 0 := by
      have := Real.sqrt_eq_zero (by positivity : 0 ≤ (z.1 - β) ^ 2 + z.2 ^ 2) |>.mp h0
      exact this
    constructor <;> nlinarith [sq_nonneg (z.1 - β), sq_nonneg z.2]
  have hunit : ∀ (z : ℝ × ℝ) (hz : 0 ≤ z.2),
      0 < euclidDist z (β, 0) →
      let r := euclidDist z (β, 0)
      let u := (z.1 - β) / r
      |u| ≤ 1 ∧ eta u = z.2 / r ∧ u * (z.1 - β) + eta u * z.2 = r := by
    intro z hz hr r u
    have hrsq : r ^ 2 = (z.1 - β) ^ 2 + z.2 ^ 2 := by
      dsimp [r, euclidDist]
      simp only [sub_zero]
      exact Real.sq_sqrt (by positivity)
    have hu_sq : u ^ 2 ≤ 1 := by
      dsimp [u]
      rw [div_pow, div_le_one (sq_pos_of_pos hr)]
      nlinarith [sq_nonneg z.2]
    have hu_abs : |u| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; exact hu_sq
    have heta_eq : eta u = z.2 / r := by
      unfold eta
      have hsub : 1 - u ^ 2 = (z.2 / r) ^ 2 := by
        dsimp [u]
        have hr0 : r ≠ 0 := ne_of_gt hr
        field_simp [hr0]
        linarith only [hrsq]
      rw [hsub, Real.sqrt_sq (div_nonneg hz (le_of_lt hr))]
    have hdot : u * (z.1 - β) + eta u * z.2 = r := by
      rw [heta_eq]
      dsimp [u]
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp [hr0]
      nlinarith only [hrsq]
    exact ⟨hu_abs, heta_eq, hdot⟩
  by_cases h1 : r₁ = 0
  · obtain ⟨hx₁, ht₁0⟩ := hcoord z₁ ht₁ h1
    by_cases h2 : r₂ = 0
    · obtain ⟨hx₂, ht₂0⟩ := hcoord z₂ ht₂ h2
      refine ⟨β, hβ, 0, 0, by norm_num, by norm_num, ?_⟩
      change r₁ + r₂ = _
      rw [h1, h2, hx₁, ht₁0, hx₂, ht₂0]
      simp
    · have hr₂ : 0 < r₂ := lt_of_le_of_ne hr₂_nn (Ne.symm h2)
      obtain ⟨hu'abs, _, hdot₂⟩ := hunit z₂ ht₂ hr₂
      let u' := (z₂.1 - β) / r₂
      refine ⟨β, hβ, -u', u', by simpa using hu'abs, hu'abs, ?_⟩
      change r₁ + r₂ = _
      rw [h1, zero_add, hx₁, ht₁0]
      have hsum0 : -u' + u' = 0 := by ring
      rw [hsum0, abs_zero]
      linarith
  · have hr₁ : 0 < r₁ := lt_of_le_of_ne hr₁_nn (Ne.symm h1)
    by_cases h2 : r₂ = 0
    · obtain ⟨hx₂, ht₂0⟩ := hcoord z₂ ht₂ h2
      obtain ⟨huabs, _, hdot₁⟩ := hunit z₁ ht₁ hr₁
      let u := (z₁.1 - β) / r₁
      refine ⟨β, hβ, u, -u, huabs, by simpa using huabs, ?_⟩
      change r₁ + r₂ = _
      rw [h2, add_zero, hx₂, ht₂0]
      have hsum0 : u + -u = 0 := by ring
      rw [hsum0, abs_zero]
      linarith
    · have hr₂ : 0 < r₂ := lt_of_le_of_ne hr₂_nn (Ne.symm h2)
      obtain ⟨huabs, _, hdot₁⟩ := hunit z₁ ht₁ hr₁
      obtain ⟨hu'abs, _, hdot₂⟩ := hunit z₂ ht₂ hr₂
      let u := (z₁.1 - β) / r₁
      let u' := (z₂.1 - β) / r₂
      have hr₁sq : r₁ ^ 2 = (z₁.1 - β) ^ 2 + z₁.2 ^ 2 := by
        dsimp [r₁, euclidDist]; simp only [sub_zero]; exact Real.sq_sqrt (by positivity)
      have hr₂sq : r₂ ^ 2 = (z₂.1 - β) ^ 2 + z₂.2 ^ 2 := by
        dsimp [r₂, euclidDist]; simp only [sub_zero]; exact Real.sq_sqrt (by positivity)
      have hstep : ∀ ε : ℝ, β + ε ∈ Set.Icc (-1 : ℝ) 1 → |ε| ≤ r₁ / 4 → |ε| ≤ r₂ / 4 →
          0 ≤ -(ε * (u + u')) + ε ^ 2 * (1 / r₁ + 1 / r₂) := by
        intro ε hβε hε1 hε2
        have hle : f β ≤ f (β + ε) := hmin hβε
        have h1eq : (z₁.1 - (β + ε)) ^ 2 + z₁.2 ^ 2 = r₁ ^ 2 - 2 * ε * r₁ * u + ε ^ 2 := by
          have hxu : r₁ * u = z₁.1 - β := by dsimp [u]; exact mul_div_cancel₀ _ (ne_of_gt hr₁)
          calc (z₁.1 - (β + ε)) ^ 2 + z₁.2 ^ 2
              = ((z₁.1 - β) ^ 2 + z₁.2 ^ 2) - 2 * ε * (z₁.1 - β) + ε ^ 2 := by ring
            _ = r₁ ^ 2 - 2 * ε * (r₁ * u) + ε ^ 2 := by rw [← hr₁sq, ← hxu]
            _ = r₁ ^ 2 - 2 * ε * r₁ * u + ε ^ 2 := by ring
        have h2eq : (z₂.1 - (β + ε)) ^ 2 + z₂.2 ^ 2 = r₂ ^ 2 - 2 * ε * r₂ * u' + ε ^ 2 := by
          have hxu' : r₂ * u' = z₂.1 - β := by dsimp [u']; exact mul_div_cancel₀ _ (ne_of_gt hr₂)
          calc (z₂.1 - (β + ε)) ^ 2 + z₂.2 ^ 2
              = ((z₂.1 - β) ^ 2 + z₂.2 ^ 2) - 2 * ε * (z₂.1 - β) + ε ^ 2 := by ring
            _ = r₂ ^ 2 - 2 * ε * (r₂ * u') + ε ^ 2 := by rw [← hr₂sq, ← hxu']
            _ = r₂ ^ 2 - 2 * ε * r₂ * u' + ε ^ 2 := by ring
        have hb1 : euclidDist z₁ (β + ε, 0) ≤ r₁ - ε * u + ε ^ 2 / r₁ := by
          unfold euclidDist; simp only [sub_zero]; rw [h1eq]
          exact sqrt_upper_quad hr₁ huabs hε1
        have hb2 : euclidDist z₂ (β + ε, 0) ≤ r₂ - ε * u' + ε ^ 2 / r₂ := by
          unfold euclidDist; simp only [sub_zero]; rw [h2eq]
          exact sqrt_upper_quad hr₂ hu'abs hε2
        have hfdef : f β = r₁ + r₂ := rfl
        have hfe : f (β + ε) = euclidDist z₁ (β + ε, 0) + euclidDist z₂ (β + ε, 0) := rfl
        have hcomb : r₁ + r₂ ≤ (r₁ - ε * u + ε ^ 2 / r₁) + (r₂ - ε * u' + ε ^ 2 / r₂) := by
          linarith
        have hring : -(ε * (u + u')) + ε ^ 2 * (1 / r₁ + 1 / r₂) =
            (r₁ - ε * u + ε ^ 2 / r₁) + (r₂ - ε * u' + ε ^ 2 / r₂) - (r₁ + r₂) := by
          ring
        linarith
      have hposC : 0 < 1 / r₁ + 1 / r₂ := by positivity
      have hlt1 : β < 1 → u + u' ≤ 0 := by
        intro hβ1
        by_contra hpos
        push Not at hpos
        let ε := min (min ((1 - β) / 2) (min (r₁ / 4) (r₂ / 4))) ((u + u') / (2 * (1 / r₁ + 1 / r₂)))
        have hε_pos : 0 < ε := by
          dsimp [ε]
          apply lt_min
          · apply lt_min (by linarith) (lt_min (by linarith) (by linarith))
          · exact div_pos hpos (by linarith)
        have hε_le1 : ε ≤ (1 - β) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hε_ler1 : ε ≤ r₁ / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hε_ler2 : ε ≤ r₂ / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        have hε_leu : ε ≤ (u + u') / (2 * (1 / r₁ + 1 / r₂)) := min_le_right _ _
        have hβε : β + ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith⟩
        have hbound := hstep ε hβε (by rwa [abs_of_pos hε_pos]) (by rwa [abs_of_pos hε_pos])
        have hmul : ε * (1 / r₁ + 1 / r₂) ≤ (u + u') / 2 := by
          have := (le_div_iff₀ (by linarith : 0 < 2 * (1 / r₁ + 1 / r₂))).mp hε_leu
          linarith
        nlinarith
      have hgt_neg1 : -1 < β → 0 ≤ u + u' := by
        intro hβm1
        by_contra hneg
        push Not at hneg
        let δ := min (min ((β + 1) / 2) (min (r₁ / 4) (r₂ / 4))) ((-(u + u')) / (2 * (1 / r₁ + 1 / r₂)))
        have hδ_pos : 0 < δ := by
          dsimp [δ]
          apply lt_min
          · apply lt_min (by linarith) (lt_min (by linarith) (by linarith))
          · exact div_pos (by linarith) (by linarith)
        have hδ_le1 : δ ≤ (β + 1) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ_ler1 : δ ≤ r₁ / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hδ_ler2 : δ ≤ r₂ / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        have hδ_leu : δ ≤ (-(u + u')) / (2 * (1 / r₁ + 1 / r₂)) := min_le_right _ _
        have hβε : β + (-δ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [hβ.2]⟩
        have habsδ : |-δ| = δ := by rw [abs_neg, abs_of_pos hδ_pos]
        have hbound := hstep (-δ) hβε (by rwa [habsδ]) (by rwa [habsδ])
        have hmul : δ * (1 / r₁ + 1 / r₂) ≤ (-(u + u')) / 2 := by
          have := (le_div_iff₀ (by linarith : 0 < 2 * (1 / r₁ + 1 / r₂))).mp hδ_leu
          linarith
        nlinarith
      have hbeta_abs : β * (u + u') = |u + u'| := by
        rcases eq_or_lt_of_le hβ.2 with rfl | hβlt1
        · have hge := hgt_neg1 (by norm_num)
          rw [abs_of_nonneg hge]; ring
        · rcases eq_or_lt_of_le hβ.1 with hβeq | hβgt
          · rw [← hβeq]
            have hle := hlt1 hβlt1
            rw [abs_of_nonpos hle]; ring
          · have h0 : u + u' = 0 := le_antisymm (hlt1 hβlt1) (hgt_neg1 hβgt)
            rw [h0, abs_zero, mul_zero]
      refine ⟨β, hβ, u, u', huabs, hu'abs, ?_⟩
      change r₁ + r₂ = _
      linarith

/-! ### 4. Step 4: Odd-Cycle Inequality -/

/-- Step 4 (Odd-cycle inequality): for any six real slopes `u₁₂, u₂₁, u₂₃, u₃₂, u₃₁, u₁₃`,
with `T = |u₁₂ + u₂₁| + |u₂₃ + u₃₂| + |u₃₁ + u₁₃|` and
`D = |u₁₂ - u₁₃| + |u₂₁ - u₂₃| + |u₃₂ - u₃₁|`, every slope satisfies `2 |uᵢⱼ| ≤ D + T`. -/
theorem odd_cycle_ineq (u12 u21 u23 u32 u31 u13 : ℝ) :
    let T := |u12 + u21| + |u23 + u32| + |u31 + u13|
    let D := |u12 - u13| + |u21 - u23| + |u32 - u31|
    2 * |u12| ≤ D + T ∧ 2 * |u21| ≤ D + T ∧ 2 * |u23| ≤ D + T ∧
    2 * |u32| ≤ D + T ∧ 2 * |u31| ≤ D + T ∧ 2 * |u13| ≤ D + T := by
  have hmain : ∀ a b c d e f : ℝ,
      2 * |a| ≤ (|a - f| + |b - c| + |d - e|) + (|a + b| + |c + d| + |e + f|) := by
    intro a b c d e f
    have htri :=
      calc |2 * a|
          = |(a + b) + (-(b - c)) + (-(c + d)) + (d - e) + (e + f) + (a - f)| := by
            congr 1; ring
        _ ≤ |a + b| + |-(b - c)| + |-(c + d)| + |d - e| + |e + f| + |a - f| := by
            have h1 := abs_add_le ((a + b) + -(b - c) + -(c + d) + (d - e) + (e + f)) (a - f)
            have h2 := abs_add_le ((a + b) + -(b - c) + -(c + d) + (d - e)) (e + f)
            have h3 := abs_add_le ((a + b) + -(b - c) + -(c + d)) (d - e)
            have h4 := abs_add_le ((a + b) + -(b - c)) (-(c + d))
            have h5 := abs_add_le (a + b) (-(b - c))
            linarith
        _ = (|a - f| + |b - c| + |d - e|) + (|a + b| + |c + d| + |e + f|) := by
            simp only [abs_neg]; ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    exact htri
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmain u12 u21 u23 u32 u31 u13
  · have h := hmain u21 u12 u13 u31 u32 u23
    linarith [h, abs_sub_comm u31 u32,
      congrArg abs (add_comm u21 u12), congrArg abs (add_comm u13 u31), congrArg abs (add_comm u32 u23)]
  · have h := hmain u23 u32 u31 u13 u12 u21
    linarith [h, abs_sub_comm u23 u21, abs_sub_comm u13 u12]
  · have h := hmain u32 u23 u21 u12 u13 u31
    linarith [h, abs_sub_comm u23 u21,
      congrArg abs (add_comm u32 u23), congrArg abs (add_comm u21 u12), congrArg abs (add_comm u13 u31)]
  · have h := hmain u31 u13 u12 u21 u23 u32
    linarith [h, abs_sub_comm u31 u32, abs_sub_comm u13 u12]
  · have h := hmain u13 u31 u32 u23 u21 u12
    linarith [h, abs_sub_comm u31 u32, abs_sub_comm u23 u21, abs_sub_comm u13 u12,
      congrArg abs (add_comm u13 u31), congrArg abs (add_comm u32 u23), congrArg abs (add_comm u21 u12)]

/-! ### 5. Steps 5–7: Dual Lower Bound for Both Slope Regimes (Zero Trigonometry!) -/

private lemma dual_tip_bound (z : ℝ × ℝ) (μ h : ℝ × ℝ)
    (h1 : (μ.1 + h.1) ^ 2 + (μ.2 + h.2) ^ 2 ≤ 1)
    (h2 : (μ.1 - h.1) ^ 2 + (μ.2 - h.2) ^ 2 ≤ 1) :
    2 * (μ.1 * z.1 + μ.2 * z.2) + 2 * h.1 ≤ euclidDist z (-1, 0) + euclidDist z (1, 0) := by
  have hcs : ∀ (v w : ℝ × ℝ), v.1 ^ 2 + v.2 ^ 2 ≤ 1 →
      v.1 * w.1 + v.2 * w.2 ≤ Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
    intro v w hv
    by_cases hneg : v.1 * w.1 + v.2 * w.2 ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      have hsq : (v.1 * w.1 + v.2 * w.2) ^ 2 ≤ (v.1 ^ 2 + v.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by
        nlinarith [sq_nonneg (v.1 * w.2 - v.2 * w.1)]
      have hle : (v.1 * w.1 + v.2 * w.2) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
        nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      have hsr := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (le_of_lt hneg)] at hsr
  have hA := hcs (μ.1 + h.1, μ.2 + h.2) (z.1 + 1, z.2) h1
  have hB := hcs (μ.1 - h.1, μ.2 - h.2) (z.1 - 1, z.2) h2
  unfold euclidDist
  simp only [sub_neg_eq_add, sub_zero]
  linarith

private lemma step6_proj_bound {a M u v : ℝ}
    (ha : 0 ≤ a) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    2 * a * (1 - M ^ 2) + M * |u - v| ≤
      Real.sqrt (a ^ 2 * (eta u + eta v) ^ 2 + (u - v) ^ 2) := by
  have hMsq : 0 ≤ 1 - M ^ 2 := by nlinarith
  have heu_ge : Real.sqrt (1 - M ^ 2) ≤ eta u := by
    unfold eta
    apply Real.sqrt_le_sqrt
    have hsq : u ^ 2 ≤ M ^ 2 := by have := abs_le.mp hu; nlinarith
    linarith
  have hev_ge : Real.sqrt (1 - M ^ 2) ≤ eta v := by
    unfold eta
    apply Real.sqrt_le_sqrt
    have hsq : v ^ 2 ≤ M ^ 2 := by have := abs_le.mp hv; nlinarith
    linarith
  have hv2_ge : 2 * Real.sqrt (1 - M ^ 2) ≤ eta u + eta v := by linarith
  have hlhs_le : 2 * a * (1 - M ^ 2) + M * |u - v| ≤
      (a * (eta u + eta v)) * Real.sqrt (1 - M ^ 2) + M * |u - v| := by
    have hmul : 2 * a * (1 - M ^ 2) ≤ a * (eta u + eta v) * Real.sqrt (1 - M ^ 2) := by
      have hsqM : Real.sqrt (1 - M ^ 2) * Real.sqrt (1 - M ^ 2) = 1 - M ^ 2 :=
        Real.mul_self_sqrt hMsq
      have h1 : 2 * Real.sqrt (1 - M ^ 2) * Real.sqrt (1 - M ^ 2) ≤
          (eta u + eta v) * Real.sqrt (1 - M ^ 2) :=
        mul_le_mul_of_nonneg_right hv2_ge (Real.sqrt_nonneg _)
      have h2 : 2 * (1 - M ^ 2) ≤ (eta u + eta v) * Real.sqrt (1 - M ^ 2) := by
        calc 2 * (1 - M ^ 2) = 2 * (Real.sqrt (1 - M ^ 2) * Real.sqrt (1 - M ^ 2)) := by rw [hsqM]
          _ = 2 * Real.sqrt (1 - M ^ 2) * Real.sqrt (1 - M ^ 2) := by ring
          _ ≤ (eta u + eta v) * Real.sqrt (1 - M ^ 2) := h1
      have h3 := mul_le_mul_of_nonneg_left h2 ha
      linarith
    linarith
  have hcs_proj : (a * (eta u + eta v)) * Real.sqrt (1 - M ^ 2) + M * |u - v| ≤
      Real.sqrt (a ^ 2 * (eta u + eta v) ^ 2 + (u - v) ^ 2) := by
    have hnn : 0 ≤ (a * (eta u + eta v)) * Real.sqrt (1 - M ^ 2) + M * |u - v| := by
      have hv2_nn : 0 ≤ eta u + eta v := add_nonneg (eta_nonneg u) (eta_nonneg v)
      positivity
    have hsq : ((a * (eta u + eta v)) * Real.sqrt (1 - M ^ 2) + M * |u - v|) ^ 2 ≤
        a ^ 2 * (eta u + eta v) ^ 2 + (u - v) ^ 2 := by
      have h1 : (Real.sqrt (1 - M ^ 2)) ^ 2 + M ^ 2 = 1 := by
        rw [Real.sq_sqrt hMsq]; ring
      have h2 : |u - v| ^ 2 = (u - v) ^ 2 := sq_abs (u - v)
      have hcs := sq_nonneg (a * (eta u + eta v) * M - |u - v| * Real.sqrt (1 - M ^ 2))
      nlinarith [h1, h2, hcs]
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn] at hsr
  exact le_trans hlhs_le hcs_proj

/-- Algebraic Step 6 helper (zero trigonometry): for any `u, v ∈ [-M, M]` (`M ≤ 1`) and
`β ∈ [0, 1]` with `a = √(1 - β²) ≥ 0`, there is an admissible `h` with
`2 h.1 ≥ 2 a (1 - M²) + M |u - v|`. -/
private lemma step6_tip_admissible {a β M u v : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hrel : a ^ 2 + β ^ 2 = 1)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    let μ : ℝ × ℝ := ((β / 2) * (u + v), (β / 2) * (eta u + eta v))
    ∃ h : ℝ × ℝ,
      (μ.1 + h.1) ^ 2 + (μ.2 + h.2) ^ 2 ≤ 1 ∧
      (μ.1 - h.1) ^ 2 + (μ.2 - h.2) ^ 2 ≤ 1 ∧
      2 * a * (1 - M ^ 2) + M * |u - v| ≤ 2 * h.1 := by
  intro μ
  have hu1 : |u| ≤ 1 := le_trans hu hM1
  have hv1 : |v| ≤ 1 := le_trans hv hM1
  have heu_sq : eta u ^ 2 = 1 - u ^ 2 := eta_sq hu1
  have hev_sq : eta v ^ 2 = 1 - v ^ 2 := eta_sq hv1
  have heu_nn : 0 ≤ eta u := eta_nonneg u
  have hev_nn : 0 ≤ eta v := eta_nonneg v
  let v1 := u + v
  let v2 := eta u + eta v
  let L2 := v1 ^ 2 + v2 ^ 2
  have hL2_le4 : L2 ≤ 4 := by
    have hcs : u * v + eta u * eta v ≤ 1 := by
      have hsq : (u * v + eta u * eta v) ^ 2 ≤ (u ^ 2 + eta u ^ 2) * (v ^ 2 + eta v ^ 2) := by
        nlinarith [sq_nonneg (u * eta v - eta u * v)]
      have h1 : u ^ 2 + eta u ^ 2 = 1 := by linarith
      have h2 : v ^ 2 + eta v ^ 2 = 1 := by linarith
      rw [h1, h2, mul_one] at hsq
      nlinarith
    have hL2_eq : L2 = 2 + 2 * (u * v + eta u * eta v) := by
      dsimp [L2, v1, v2]; nlinarith [heu_sq, hev_sq]
    linarith
  have hμsq : μ.1 ^ 2 + μ.2 ^ 2 = (β ^ 2 / 4) * L2 := by
    dsimp [μ, L2, v1, v2]; ring
  have h1sub : 0 ≤ 1 - (β ^ 2 / 4) * L2 := by
    have hβ2 : β ^ 2 ≤ 1 := by nlinarith
    have hL2_nn : 0 ≤ L2 := by positivity
    nlinarith
  have hproj : 2 * a * (1 - M ^ 2) + M * |u - v| ≤
      Real.sqrt (a ^ 2 * v2 ^ 2 + (u - v) ^ 2) :=
    step6_proj_bound ha hM0 hM1 hu hv
  by_cases hL0 : L2 = 0
  · -- Degenerate case `L2 = 0`: `u + v = 0` and `eta u = eta v = 0`, so `μ = 0` and `h = (1, 0)`.
    have hL0' : v1 ^ 2 + v2 ^ 2 = 0 := hL0
    have hv10 : v1 = 0 := by nlinarith only [hL0', sq_nonneg v1, sq_nonneg v2]
    have hv20 : v2 = 0 := by nlinarith only [hL0', sq_nonneg v1, sq_nonneg v2]
    have hμ10 : μ.1 = 0 := by change β / 2 * v1 = 0; rw [hv10]; ring
    have hμ20 : μ.2 = 0 := by change β / 2 * v2 = 0; rw [hv20]; ring
    refine ⟨(1, 0), ?_, ?_, ?_⟩
    · rw [hμ10, hμ20]; norm_num
    · rw [hμ10, hμ20]; norm_num
    · have habs_le2 : |u - v| ≤ 2 := by
        have h1 := abs_le.mp hu1
        have h2 := abs_le.mp hv1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsr : Real.sqrt (a ^ 2 * v2 ^ 2 + (u - v) ^ 2) = |u - v| := by
        rw [hv20]; simp [Real.sqrt_sq_eq_abs]
      linarith only [hproj, hsr, habs_le2]
  · have hL2_pos : 0 < L2 := lt_of_le_of_ne (by positivity) (Ne.symm hL0)
    let L := Real.sqrt L2
    have hL_pos : 0 < L := Real.sqrt_pos.mpr hL2_pos
    have hL_sq : L ^ 2 = L2 := Real.sq_sqrt (le_of_lt hL2_pos)
    let s := Real.sqrt (1 - (β ^ 2 / 4) * L2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - (β ^ 2 / 4) * L2 := Real.sq_sqrt h1sub
    refine ⟨(s * v2 / L, -(s * v1 / L)), ?_, ?_, ?_⟩
    · have hcross : μ.1 * (s * v2 / L) + μ.2 * (-(s * v1 / L)) = 0 := by
        change (β / 2 * v1) * (s * v2 / L) + (β / 2 * v2) * (-(s * v1 / L)) = 0; ring
      have hhsq : (s * v2 / L) ^ 2 + (-(s * v1 / L)) ^ 2 = s ^ 2 := by
        have hnum : (s * v2) ^ 2 + (-(s * v1)) ^ 2 = s ^ 2 * L ^ 2 := by
          rw [hL_sq]; dsimp only [L2]; ring
        field_simp [ne_of_gt hL_pos]
        linarith only [hnum]
      have hexp : (μ.1 + s * v2 / L) ^ 2 + (μ.2 + -(s * v1 / L)) ^ 2 =
          (μ.1 ^ 2 + μ.2 ^ 2) + ((s * v2 / L) ^ 2 + (-(s * v1 / L)) ^ 2) +
          2 * (μ.1 * (s * v2 / L) + μ.2 * (-(s * v1 / L))) := by ring
      linarith only [hexp, hcross, hhsq, hμsq, hs_sq]
    · have hcross : μ.1 * (s * v2 / L) + μ.2 * (-(s * v1 / L)) = 0 := by
        change (β / 2 * v1) * (s * v2 / L) + (β / 2 * v2) * (-(s * v1 / L)) = 0; ring
      have hhsq : (s * v2 / L) ^ 2 + (-(s * v1 / L)) ^ 2 = s ^ 2 := by
        have hnum : (s * v2) ^ 2 + (-(s * v1)) ^ 2 = s ^ 2 * L ^ 2 := by
          rw [hL_sq]; dsimp only [L2]; ring
        field_simp [ne_of_gt hL_pos]
        linarith only [hnum]
      have hexp : (μ.1 - s * v2 / L) ^ 2 + (μ.2 - -(s * v1 / L)) ^ 2 =
          (μ.1 ^ 2 + μ.2 ^ 2) + ((s * v2 / L) ^ 2 + (-(s * v1 / L)) ^ 2) -
          2 * (μ.1 * (s * v2 / L) + μ.2 * (-(s * v1 / L))) := by ring
      linarith only [hexp, hcross, hhsq, hμsq, hs_sq]
    · -- Key algebraic identity: `(2 * s * v2 / L)² = a² * v2² + (u - v)²`!
      have hv2_nn : 0 ≤ v2 := by dsimp only [v2]; linarith only [heu_nn, hev_nn]
      have h2h_nn : 0 ≤ 2 * (s * v2 / L) := by positivity
      have hid : (2 * (s * v2 / L)) ^ 2 = a ^ 2 * v2 ^ 2 + (u - v) ^ 2 := by
        have hcross_id : v2 ^ 2 * (4 - L2) = L2 * (u - v) ^ 2 := by
          have h1 : 4 - L2 = (u - v) ^ 2 + (eta u - eta v) ^ 2 := by
            have hpoly : 4 - ((u + v) ^ 2 + (eta u + eta v) ^ 2) -
                ((u - v) ^ 2 + (eta u - eta v) ^ 2) =
                2 * (1 - u ^ 2 - eta u ^ 2) + 2 * (1 - v ^ 2 - eta v ^ 2) := by ring
            dsimp only [L2, v1, v2]
            linarith only [hpoly, heu_sq, hev_sq]
          have h2 : v2 * (eta u - eta v) = -(v1 * (u - v)) := by
            have hpoly : (eta u + eta v) * (eta u - eta v) + (u + v) * (u - v) =
                (eta u ^ 2 - (1 - u ^ 2)) - (eta v ^ 2 - (1 - v ^ 2)) := by ring
            dsimp only [v1, v2]
            linarith only [hpoly, heu_sq, hev_sq]
          rw [h1]
          calc v2 ^ 2 * ((u - v) ^ 2 + (eta u - eta v) ^ 2)
              = v2 ^ 2 * (u - v) ^ 2 + (v2 * (eta u - eta v)) ^ 2 := by ring
            _ = v2 ^ 2 * (u - v) ^ 2 + (-(v1 * (u - v))) ^ 2 := by rw [h2]
            _ = (v1 ^ 2 + v2 ^ 2) * (u - v) ^ 2 := by ring
        have hβ_sub : 1 - β ^ 2 = a ^ 2 := by linarith only [hrel]
        have hnum : 4 * s ^ 2 * v2 ^ 2 = L2 * (a ^ 2 * v2 ^ 2 + (u - v) ^ 2) := by
          rw [hs_sq]
          have hrew : 4 * (1 - β ^ 2 / 4 * L2) * v2 ^ 2 =
              v2 ^ 2 * (4 - L2) + L2 * (1 - β ^ 2) * v2 ^ 2 := by ring
          rw [hrew, hcross_id, hβ_sub]
          ring
        have hdiv : (2 * (s * v2 / L)) ^ 2 = (4 * s ^ 2 * v2 ^ 2) / L2 := by
          rw [← hL_sq]; field_simp [ne_of_gt hL_pos]; ring
        rw [hdiv, hnum, mul_div_cancel_left₀ _ (ne_of_gt hL2_pos)]
      have heq : 2 * (s * v2 / L) = Real.sqrt (a ^ 2 * v2 ^ 2 + (u - v) ^ 2) := by
        rw [← hid, Real.sqrt_sq h2h_nn]
      linarith only [hproj, heq]

/-- Step 7 helper: for `M > β`, `s = √(a² + β² M²) - β M ≥ 0` gives an admissible `h`
with `2 h.1 ≥ β |u - v| + 2 s`. -/
private lemma step7_tip_admissible {a β M u v : ℝ}
    (_ha : 0 ≤ a) (hβ : 0 ≤ β) (hrel : a ^ 2 + β ^ 2 = 1)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    let μ : ℝ × ℝ := ((β / 2) * (u + v), (β / 2) * (eta u + eta v))
    let s := Real.sqrt (a ^ 2 + (β * M) ^ 2) - β * M
    ∃ h : ℝ × ℝ,
      (μ.1 + h.1) ^ 2 + (μ.2 + h.2) ^ 2 ≤ 1 ∧
      (μ.1 - h.1) ^ 2 + (μ.2 - h.2) ^ 2 ≤ 1 ∧
      β * |u - v| + 2 * s ≤ 2 * h.1 := by
  intro μ s
  have hu1 : |u| ≤ 1 := le_trans hu hM1
  have hv1 : |v| ≤ 1 := le_trans hv hM1
  have heu_sq : eta u ^ 2 = 1 - u ^ 2 := eta_sq hu1
  have hev_sq : eta v ^ 2 = 1 - v ^ 2 := eta_sq hv1
  have hs_nn : 0 ≤ s := by
    dsimp [s]
    have hle : β * M ≤ Real.sqrt (a ^ 2 + (β * M) ^ 2) := by
      have hsq : (β * M) ^ 2 ≤ a ^ 2 + (β * M) ^ 2 := by nlinarith [sq_nonneg a]
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (mul_nonneg hβ hM0)] at hsr
    linarith
  have hs_id : s ^ 2 + 2 * β * M * s + β ^ 2 = 1 := by
    have hsq : Real.sqrt (a ^ 2 + (β * M) ^ 2) ^ 2 = a ^ 2 + (β * M) ^ 2 :=
      Real.sq_sqrt (by positivity)
    dsimp [s]
    nlinarith [hsq, hrel]
  have hdisk : ∀ w : ℝ, |w| ≤ M → ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      (β * w + sg * s) ^ 2 + (β * eta w) ^ 2 ≤ 1 := by
    intro w hw sg hsg
    have hw1 : |w| ≤ 1 := le_trans hw hM1
    have hew : eta w ^ 2 = 1 - w ^ 2 := eta_sq hw1
    have habs : -M ≤ w ∧ w ≤ M := abs_le.mp hw
    have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have hsgw : sg * w ≤ M := by rcases hsg with rfl | rfl <;> linarith
    have hexp : (β * w + sg * s) ^ 2 + (β * eta w) ^ 2 =
        β ^ 2 + 2 * β * s * (sg * w) + s ^ 2 := by
      nlinarith [hew, hsg2]
    rw [hexp]
    have hmul : 2 * β * s * (sg * w) ≤ 2 * β * s * M :=
      mul_le_mul_of_nonneg_left hsgw (by positivity)
    linarith
  rcases le_total v u with hvu | huv
  · refine ⟨((β / 2) * (u - v) + s, (β / 2) * (eta u - eta v)), ?_, ?_, ?_⟩
    · have h1 : μ.1 + ((β / 2) * (u - v) + s) = β * u + 1 * s := by dsimp [μ]; ring
      have h2 : μ.2 + (β / 2) * (eta u - eta v) = β * eta u := by dsimp [μ]; ring
      rw [h1, h2]; exact hdisk u hu 1 (Or.inl rfl)
    · have h1 : μ.1 - ((β / 2) * (u - v) + s) = β * v + (-1) * s := by dsimp [μ]; ring
      have h2 : μ.2 - (β / 2) * (eta u - eta v) = β * eta v := by dsimp [μ]; ring
      rw [h1, h2]; exact hdisk v hv (-1) (Or.inr rfl)
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]; ring_nf; linarith
  · refine ⟨((β / 2) * (v - u) + s, (β / 2) * (eta v - eta u)), ?_, ?_, ?_⟩
    · have h1 : μ.1 + ((β / 2) * (v - u) + s) = β * v + 1 * s := by dsimp [μ]; ring
      have h2 : μ.2 + (β / 2) * (eta v - eta u) = β * eta v := by dsimp [μ]; ring
      rw [h1, h2]; exact hdisk v hv 1 (Or.inl rfl)
    · have h1 : μ.1 - ((β / 2) * (v - u) + s) = β * u + (-1) * s := by dsimp [μ]; ring
      have h2 : μ.2 - (β / 2) * (eta v - eta u) = β * eta u := by dsimp [μ]; ring
      rw [h1, h2]; exact hdisk u hu (-1) (Or.inr rfl)
    · rw [abs_of_nonpos (sub_nonpos.mpr huv)]; ring_nf; linarith

/-! ### 6. Main Theorem B1: Global CAT(0) Elliptic Frontier & Specializations -/

/-- **Theorem B1 (Global CAT(0) Five-Point Elliptic Frontier, Full Formal Proof):**
For every `α ∈ [0, 1]` and `β = √(1 - α² / 9)` (equivalently `α² + 9 β² = 9` with `α ∈ [0, 1]`),
and any five points `A, B, p₁, p₂, p₃` in any pseudometric space `(X, d)` admitting a
Bridson–Haefliger CAT(0) geodesic segment `[A, B]`,
$$C \ge \alpha\,d(A, B) + \beta\,P,$$
where $C = \sum_{j=1}^3 (d(A, p_j) + d(B, p_j))$ and $P = d(p_1, p_2) + d(p_1, p_3) + d(p_2, p_3)$. -/
theorem cat0_five_point_elliptic_bound {X : Type*} {d : X → X → ℝ}
    (hd : IsPseudometric d) {A B p1 p2 p3 : X}
    (hgeo : HasCAT0Geodesic d A B)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let β := Real.sqrt (1 - α ^ 2 / 9)
    let C := (d A p1 + d B p1) + (d A p2 + d B p2) + (d A p3 + d B p3)
    let P := d p1 p2 + d p1 p3 + d p2 p3
    α * d A B + β * P ≤ C := by
  intro β C P
  have hβ_rad : 0 ≤ 1 - α ^ 2 / 9 := by nlinarith
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hβsq : β ^ 2 = 1 - α ^ 2 / 9 := Real.sq_sqrt hβ_rad
  have hβ1 : β ≤ 1 := by
    have hsq : β ^ 2 ≤ 1 ^ 2 := by nlinarith
    nlinarith
  -- Degenerate case `d A B = 0`
  rcases eq_or_lt_of_le (hd.nonneg A B) with hAB0 | hAB_pos
  · have hP_le_C : P ≤ C := by
      have h12 := hd.triangle p1 A p2
      have h13 := hd.triangle p1 A p3
      have h23 := hd.triangle p2 A p3
      have h12' := hd.triangle p1 B p2
      have h13' := hd.triangle p1 B p3
      have h23' := hd.triangle p2 B p3
      rw [hd.symm p1 A] at h12 h13
      rw [hd.symm p2 A] at h23
      rw [hd.symm p1 B] at h12' h13'
      rw [hd.symm p2 B] at h23'
      dsimp [P, C]; linarith
    have hP_nn : 0 ≤ P := by
      dsimp [P]; linarith [hd.nonneg p1 p2, hd.nonneg p1 p3, hd.nonneg p2 p3]
    rw [← hAB0, mul_zero, zero_add]
    nlinarith
  -- Nondegenerate case `d A B > 0`: rescale by `c = 2 / d A B > 0`
  let c := 2 / d A B
  have hc : 0 < c := div_pos (by norm_num) hAB_pos
  let d' : X → X → ℝ := fun x y => c * d x y
  have hd' : IsPseudometric d' :=
    { nonneg := fun x y => mul_nonneg (le_of_lt hc) (hd.nonneg x y)
      symm := fun x y => by dsimp [d']; rw [hd.symm]
      triangle := fun x y z => by
        dsimp [d']
        have := hd.triangle x y z
        nlinarith }
  have hd'AB : d' A B = 2 := by dsimp [d', c]; field_simp [ne_of_gt hAB_pos]
  obtain ⟨γ, hγ⟩ := hgeo
  have hγ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : X,
      d' p (γ t) ^ 2 ≤ (1 - t) * d' p A ^ 2 + t * d' p B ^ 2 - t * (1 - t) * d' A B ^ 2 := by
    intro t ht p
    dsimp [d']
    have horig := hγ t ht p
    have hmul := mul_le_mul_of_nonneg_left horig (sq_nonneg c)
    nlinarith
  -- Step 1: Comparison points `z1, z2, z3` in upper half-plane
  obtain ⟨z1, hz1t, hz1A, hz1B, hz1g⟩ := comparison_point_exists hd' hd'AB hγ' p1
  obtain ⟨z2, hz2t, hz2A, hz2B, hz2g⟩ := comparison_point_exists hd' hd'AB hγ' p2
  obtain ⟨z3, hz3t, hz3A, hz3B, hz3g⟩ := comparison_point_exists hd' hd'AB hγ' p3
  -- Step 2: Dual slopes on the three pairs
  obtain ⟨β12, hβ12, u12, u21, hu12, hu21, hd12⟩ := planar_segment_dual_slopes z1 z2 hz1t hz2t
  obtain ⟨β23, hβ23, u23, u32, hu23, hu32, hd23⟩ := planar_segment_dual_slopes z2 z3 hz2t hz3t
  obtain ⟨β31, hβ31, u31, u13, hu31, hu13, hd31⟩ := planar_segment_dual_slopes z3 z1 hz3t hz1t
  -- Combine Step 1 and Step 2 for each pair
  have hp12 : d' p1 p2 ≤ u12 * z1.1 + eta u12 * z1.2 + u21 * z2.1 + eta u21 * z2.2 - |u12 + u21| := by
    have htri := hd'.triangle p1 (γ ((1 + β12) / 2)) p2
    rw [hd'.symm (γ ((1 + β12) / 2)) p2] at htri
    linarith [hz1g β12 hβ12, hz2g β12 hβ12, hd12]
  have hp23 : d' p2 p3 ≤ u23 * z2.1 + eta u23 * z2.2 + u32 * z3.1 + eta u32 * z3.2 - |u23 + u32| := by
    have htri := hd'.triangle p2 (γ ((1 + β23) / 2)) p3
    rw [hd'.symm (γ ((1 + β23) / 2)) p3] at htri
    linarith [hz2g β23 hβ23, hz3g β23 hβ23, hd23]
  have hp31 : d' p1 p3 ≤ u31 * z3.1 + eta u31 * z3.2 + u13 * z1.1 + eta u13 * z1.2 - |u31 + u13| := by
    have htri := hd'.triangle p3 (γ ((1 + β31) / 2)) p1
    rw [hd'.symm (γ ((1 + β31) / 2)) p1, hd'.symm p3 p1] at htri
    linarith [hz3g β31 hβ31, hz1g β31 hβ31, hd31]
  -- Step 3: Bookkeeping
  let μ1 : ℝ × ℝ := ((β / 2) * (u12 + u13), (β / 2) * (eta u12 + eta u13))
  let μ2 : ℝ × ℝ := ((β / 2) * (u21 + u23), (β / 2) * (eta u21 + eta u23))
  let μ3 : ℝ × ℝ := ((β / 2) * (u32 + u31), (β / 2) * (eta u32 + eta u31))
  let T := |u12 + u21| + |u23 + u32| + |u31 + u13|
  let D := |u12 - u13| + |u21 - u23| + |u32 - u31|
  let M := max (max |u12| |u21|) (max (max |u23| |u32|) (max |u31| |u13|))
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM1 : M ≤ 1 := by
    dsimp [M]
    exact max_le (max_le hu12 hu21) (max_le (max_le hu23 hu32) (max_le hu31 hu13))
  have hu12M : |u12| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hu21M : |u21| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hu23M : |u23| ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hu32M : |u32| ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hu31M : |u31| ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hu13M : |u13| ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hP'_bound : β * (d' p1 p2 + d' p1 p3 + d' p2 p3) ≤
      2 * (μ1.1 * z1.1 + μ1.2 * z1.2) + 2 * (μ2.1 * z2.1 + μ2.2 * z2.2) +
      2 * (μ3.1 * z3.1 + μ3.2 * z3.2) - β * T := by
    have hsum : d' p1 p2 + d' p1 p3 + d' p2 p3 ≤
        (u12 + u13) * z1.1 + (eta u12 + eta u13) * z1.2 +
        (u21 + u23) * z2.1 + (eta u21 + eta u23) * z2.2 +
        (u32 + u31) * z3.1 + (eta u32 + eta u31) * z3.2 - T := by
      dsimp [T]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hβ0
    dsimp [μ1, μ2, μ3]
    linarith
  -- Step 4: Odd-cycle inequality `2 M ≤ D + T`
  have hodd_all := odd_cycle_ineq u12 u21 u23 u32 u31 u13
  have hodd : 2 * M ≤ D + T := by
    have h1 : 2 * |u12| ≤ D + T := hodd_all.1
    have h2 : 2 * |u21| ≤ D + T := hodd_all.2.1
    have h3 : 2 * |u23| ≤ D + T := hodd_all.2.2.1
    have h4 : 2 * |u32| ≤ D + T := hodd_all.2.2.2.1
    have h5 : 2 * |u31| ≤ D + T := hodd_all.2.2.2.2.1
    have h6 : 2 * |u13| ≤ D + T := hodd_all.2.2.2.2.2
    have hle : M ≤ (D + T) / 2 := by
      dsimp [M]
      exact max_le (max_le (by linarith) (by linarith))
        (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith)))
    linarith
  -- Steps 5–7: prove `2 * α + β * P' ≤ C'`
  let a := α / 3
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith only [hα0]
  have ha13 : a ≤ 1 / 3 := by dsimp only [a]; linarith only [hα1]
  have hrel : a ^ 2 + β ^ 2 = 1 := by
    have hasq : a ^ 2 = α ^ 2 / 9 := by dsimp only [a]; ring
    linarith only [hasq, hβsq]
  have hscaled : 2 * α + β * (d' p1 p2 + d' p1 p3 + d' p2 p3) ≤
      (d' A p1 + d' B p1) + (d' A p2 + d' B p2) + (d' A p3 + d' B p3) := by
    by_cases hMle : M ≤ β
    · -- Step 6: `M ≤ β`
      obtain ⟨h1, h1a, h1b, h1x⟩ := step6_tip_admissible ha0 hβ0 hrel hM0 hM1 hu12M hu13M
      obtain ⟨h2, h2a, h2b, h2x⟩ := step6_tip_admissible ha0 hβ0 hrel hM0 hM1 hu21M hu23M
      obtain ⟨h3, h3a, h3b, h3x⟩ := step6_tip_admissible ha0 hβ0 hrel hM0 hM1 hu32M hu31M
      have hc1 := dual_tip_bound z1 μ1 h1 h1a h1b
      have hc2 := dual_tip_bound z2 μ2 h2 h2a h2b
      have hc3 := dual_tip_bound z3 μ3 h3 h3a h3b
      rw [hz1A, hz1B] at hc1
      rw [hz2A, hz2B] at hc2
      rw [hz3A, hz3B] at hc3
      have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
      have hβT : M * T ≤ β * T := mul_le_mul_of_nonneg_right hMle hT_nn
      have h6a : 6 * a ≤ 6 * a * (1 - M ^ 2) + 2 * M ^ 2 := by
        have hdiff : 6 * a * (1 - M ^ 2) + 2 * M ^ 2 - 6 * a = (2 - 6 * a) * M ^ 2 := by ring
        have hpos : 0 ≤ (2 - 6 * a) * M ^ 2 := mul_nonneg (by linarith only [ha13]) (sq_nonneg M)
        linarith only [hdiff, hpos]
      have hMDT : 2 * M ^ 2 ≤ M * (D + T) := by
        have hm := mul_le_mul_of_nonneg_left hodd hM0
        nlinarith only [hm]
      have h2α : 2 * α = 6 * a := by dsimp only [a]; ring
      have hsumD : M * (D + T) = M * |u12 - u13| + M * |u21 - u23| + M * |u32 - u31| + M * T := by
        dsimp only [D]; ring
      linarith only [hP'_bound, hc1, hc2, hc3, h1x, h2x, h3x, hβT, h6a, hMDT, hsumD, h2α]
    · -- Step 7: `M > β`
      push Not at hMle
      obtain ⟨h1, h1a, h1b, h1x⟩ := step7_tip_admissible ha0 hβ0 hrel hM0 hM1 hu12M hu13M
      obtain ⟨h2, h2a, h2b, h2x⟩ := step7_tip_admissible ha0 hβ0 hrel hM0 hM1 hu21M hu23M
      obtain ⟨h3, h3a, h3b, h3x⟩ := step7_tip_admissible ha0 hβ0 hrel hM0 hM1 hu32M hu31M
      have hc1 := dual_tip_bound z1 μ1 h1 h1a h1b
      have hc2 := dual_tip_bound z2 μ2 h2 h2a h2b
      have hc3 := dual_tip_bound z3 μ3 h3 h3a h3b
      rw [hz1A, hz1B] at hc1
      rw [hz2A, hz2B] at hc2
      rw [hz3A, hz3B] at hc3
      let z := β * M
      let s := Real.sqrt (a ^ 2 + z ^ 2) - z
      have hβ2_ge : 8 / 9 ≤ β ^ 2 := by nlinarith only [hrel, ha0, ha13]
      have hz_gt : 8 / 9 < z := by
        have hβpos : 0 < β := by nlinarith only [hβ0, hβ2_ge]
        have hmul : β * β < β * M := mul_lt_mul_of_pos_left hMle hβpos
        change 8 / 9 < β * M
        nlinarith only [hβ2_ge, hmul]
      have h5z : 12 * a ≤ 5 * z := by linarith only [ha13, hz_gt]
      have hsq_rad : Real.sqrt (a ^ 2 + z ^ 2) ^ 2 = a ^ 2 + z ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hsr_ge : 6 * a + 4 * z ≤ 6 * Real.sqrt (a ^ 2 + z ^ 2) := by
        have hnn1 : 0 ≤ 6 * a + 4 * z := by linarith only [ha0, hz_gt]
        have hnn2 : 0 ≤ 6 * Real.sqrt (a ^ 2 + z ^ 2) := by positivity
        have hdiff : (6 * Real.sqrt (a ^ 2 + z ^ 2)) ^ 2 - (6 * a + 4 * z) ^ 2 =
            4 * z * (5 * z - 12 * a) := by
          have h1 : (6 * Real.sqrt (a ^ 2 + z ^ 2)) ^ 2 = 36 * (a ^ 2 + z ^ 2) := by
            rw [mul_pow, hsq_rad]; ring
          linarith only [h1, show 36 * (a ^ 2 + z ^ 2) - (6 * a + 4 * z) ^ 2 =
              4 * z * (5 * z - 12 * a) by ring]
        have hsq : (6 * a + 4 * z) ^ 2 ≤ (6 * Real.sqrt (a ^ 2 + z ^ 2)) ^ 2 := by
          have hpos : 0 ≤ 4 * z * (5 * z - 12 * a) :=
            mul_nonneg (by linarith only [hz_gt]) (by linarith only [h5z])
          linarith only [hdiff, hpos]
        nlinarith only [hnn1, hnn2, hsq]
      have h2z6s : 6 * a ≤ 2 * z + 6 * s := by dsimp only [s]; linarith only [hsr_ge]
      have hβodd : 2 * z ≤ β * (D + T) := by
        have hm := mul_le_mul_of_nonneg_left hodd hβ0
        change 2 * (β * M) ≤ β * (D + T)
        linarith only [hm]
      have h2α : 2 * α = 6 * a := by dsimp only [a]; ring
      have hsumD : β * (D + T) = β * |u12 - u13| + β * |u21 - u23| + β * |u32 - u31| + β * T := by
        dsimp only [D]; ring
      change β * |u12 - u13| + 2 * s ≤ 2 * h1.1 at h1x
      change β * |u21 - u23| + 2 * s ≤ 2 * h2.1 at h2x
      change β * |u32 - u31| + 2 * s ≤ 2 * h3.1 at h3x
      linarith only [hP'_bound, hc1, hc2, hc3, h1x, h2x, h3x, h2z6s, hβodd, hsumD, h2α]
  -- Undo rescaling by `c = 2 / d A B > 0`
  have hundo : c * (α * d A B + β * P) ≤ c * C := by
    have hAB_c : c * (α * d A B) = 2 * α := by dsimp [c]; field_simp [ne_of_gt hAB_pos]
    have hP_c : c * (β * P) = β * (d' p1 p2 + d' p1 p3 + d' p2 p3) := by
      dsimp [d', P]; ring
    have hC_c : c * C = (d' A p1 + d' B p1) + (d' A p2 + d' B p2) + (d' A p3 + d' B p3) := by
      dsimp [d', C]; ring
    linarith
  exact le_of_mul_le_mul_left hundo hc

/-- **Theorem B1 (Original Specialization, `α = 1`, `β = 2√2/3`):**
For any five points `A, B, p₁, p₂, p₃` in a CAT(0) space,
$$C \ge d(A, B) + \frac{2\sqrt{2}}{3}\,P.$$ -/
theorem cat0_five_point_bound_two_sqrt_two_div_three {X : Type*} {d : X → X → ℝ}
    (hd : IsPseudometric d) {A B p1 p2 p3 : X}
    (hgeo : HasCAT0Geodesic d A B) :
    d A B + (2 * Real.sqrt 2 / 3) * (d p1 p2 + d p1 p3 + d p2 p3) ≤
      (d A p1 + d B p1) + (d A p2 + d B p2) + (d A p3 + d B p3) := by
  have h := cat0_five_point_elliptic_bound hd (p1 := p1) (p2 := p2) (p3 := p3) hgeo
    (α := 1) (by norm_num) (by norm_num)
  have hβ : Real.sqrt (1 - (1 : ℝ) ^ 2 / 9) = 2 * Real.sqrt 2 / 3 := by
    have h1 : (2 * Real.sqrt 2 / 3) ^ 2 = 1 - (1 : ℝ) ^ 2 / 9 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [← h1, Real.sqrt_sq (by positivity)]
  rw [hβ, one_mul] at h
  exact h

/-- **Theorem B1' (Sharp Uniform CAT(0) Five-Point Bound, `α = β = 3/√10`):**
For any five points `A, B, p₁, p₂, p₃` in a CAT(0) space,
$$C \ge \frac{3}{\sqrt{10}}\bigl(d(A, B) + P\bigr).$$ -/
theorem cat0_five_point_uniform_three_div_sqrt_ten {X : Type*} {d : X → X → ℝ}
    (hd : IsPseudometric d) {A B p1 p2 p3 : X}
    (hgeo : HasCAT0Geodesic d A B) :
    (3 / Real.sqrt 10) * (d A B + (d p1 p2 + d p1 p3 + d p2 p3)) ≤
      (d A p1 + d B p1) + (d A p2 + d B p2) + (d A p3 + d B p3) := by
  have h10pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hα0 : 0 ≤ 3 / Real.sqrt 10 := by positivity
  have hα1 : 3 / Real.sqrt 10 ≤ 1 := by
    rw [div_le_one h10pos]
    have : (3 : ℝ) ^ 2 ≤ Real.sqrt 10 ^ 2 := by linarith
    nlinarith
  have h := cat0_five_point_elliptic_bound hd (p1 := p1) (p2 := p2) (p3 := p3) hgeo hα0 hα1
  have hβ : Real.sqrt (1 - (3 / Real.sqrt 10) ^ 2 / 9) = 3 / Real.sqrt 10 := by
    have h1 : (3 / Real.sqrt 10) ^ 2 = 1 - (3 / Real.sqrt 10) ^ 2 / 9 := by
      field_simp [ne_of_gt h10pos]
      nlinarith [h10sq]
    rw [← h1, Real.sqrt_sq hα0]
  rw [hβ] at h
  linarith

/-! ### 7. Sharpness in the Three-Sheet Open Book `B₃` -/

/-- One-parameter symmetric open-book configuration `A = (-1; o)`, `B = (1; o)`,
`pⱼ = (0; j, x)` in `B₃ = ℝ ×_{ℓ₂} T₃` for `x ≥ 0`. -/
def b3Family (x : ℝ) (hx : 0 ≤ x) : Fin 5 → B3Point
  | 0 => ⟨-1, 0, 0, le_refl 0⟩
  | 1 => ⟨1, 0, 0, le_refl 0⟩
  | 2 => ⟨0, 0, x, hx⟩
  | 3 => ⟨0, 1, x, hx⟩
  | 4 => ⟨0, 2, x, hx⟩

/-- Uniform CAT(0) extremizer in `B₃`: `A = (-1; o)`, `B = (1; o)`, `pⱼ = (0; j, 3)`. -/
def b3UniformExtremizer : Fin 5 → B3Point := b3Family 3 (by norm_num)

lemma b3Family_dists (x : ℝ) (hx : 0 ≤ x) :
    dB3 (b3Family x hx 0) (b3Family x hx 1) = 2 ∧
    dB3 (b3Family x hx 0) (b3Family x hx 2) = Real.sqrt (1 + x ^ 2) ∧
    dB3 (b3Family x hx 0) (b3Family x hx 3) = Real.sqrt (1 + x ^ 2) ∧
    dB3 (b3Family x hx 0) (b3Family x hx 4) = Real.sqrt (1 + x ^ 2) ∧
    dB3 (b3Family x hx 1) (b3Family x hx 2) = Real.sqrt (1 + x ^ 2) ∧
    dB3 (b3Family x hx 1) (b3Family x hx 3) = Real.sqrt (1 + x ^ 2) ∧
    dB3 (b3Family x hx 1) (b3Family x hx 4) = Real.sqrt (1 + x ^ 2) ∧
    dB3 (b3Family x hx 2) (b3Family x hx 3) = 2 * x ∧
    dB3 (b3Family x hx 2) (b3Family x hx 4) = 2 * x ∧
    dB3 (b3Family x hx 3) (b3Family x hx 4) = 2 * x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [b3Family, dB3] <;>
    norm_num
  all_goals
    rw [show (2 : ℝ) * x = Real.sqrt ((2 * x) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    congr 1; ring

/-- Exact sharpness of the full elliptic frontier `C = α d(A,B) + β P` on `B₃`
for every `α ∈ (0, 1]` and `β = √(1 - α²/9)` at height `x = 3β/α`. -/
theorem b3_elliptic_extremizer_sharp {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let β := Real.sqrt (1 - α ^ 2 / 9)
    let x := 3 * β / α
    have hx : 0 ≤ x := by positivity
    let f := b3Family x hx
    α * dB3 (f 0) (f 1) + β * (dB3 (f 2) (f 3) + dB3 (f 2) (f 4) + dB3 (f 3) (f 4)) =
      (dB3 (f 0) (f 2) + dB3 (f 1) (f 2)) + (dB3 (f 0) (f 3) + dB3 (f 1) (f 3)) +
      (dB3 (f 0) (f 4) + dB3 (f 1) (f 4)) := by
  intro β x hx f
  have hβsq : β ^ 2 = 1 - α ^ 2 / 9 := Real.sq_sqrt (by nlinarith)
  have hd := b3Family_dists x hx
  rcases hd with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  dsimp only [f]
  rw [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  have hrad : Real.sqrt (1 + x ^ 2) = 3 / α := by
    have hsq : (3 / α) ^ 2 = 1 + x ^ 2 := by
      dsimp [x]
      field_simp [ne_of_gt hα0]
      nlinarith [hβsq]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [hrad]
  dsimp [x]
  field_simp [ne_of_gt hα0]
  nlinarith [hβsq]

/-- Sharpness witness for `3 / √10`: `b3UniformExtremizer` (`x = 3`) has
`(d_{01}, C, P) = (2, 6√10, 18)` and attains exact equality `C = (3/√10)(d_{01} + P)`. -/
theorem b3UniformExtremizer_attains_three_div_sqrt_ten :
    dB3 (b3UniformExtremizer 0) (b3UniformExtremizer 1) = 2 ∧
    (dB3 (b3UniformExtremizer 0) (b3UniformExtremizer 2) +
     dB3 (b3UniformExtremizer 1) (b3UniformExtremizer 2)) +
    (dB3 (b3UniformExtremizer 0) (b3UniformExtremizer 3) +
     dB3 (b3UniformExtremizer 1) (b3UniformExtremizer 3)) +
    (dB3 (b3UniformExtremizer 0) (b3UniformExtremizer 4) +
     dB3 (b3UniformExtremizer 1) (b3UniformExtremizer 4)) = 6 * Real.sqrt 10 ∧
    dB3 (b3UniformExtremizer 2) (b3UniformExtremizer 3) +
    dB3 (b3UniformExtremizer 2) (b3UniformExtremizer 4) +
    dB3 (b3UniformExtremizer 3) (b3UniformExtremizer 4) = 18 ∧
    (3 / Real.sqrt 10) * (2 + 18) = 6 * Real.sqrt 10 := by
  have hd := b3Family_dists 3 (by norm_num)
  rcases hd with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  unfold b3UniformExtremizer
  rw [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  have h10 : (1 : ℝ) + 3 ^ 2 = 10 := by norm_num
  have h10pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  rw [h10]
  refine ⟨rfl, by ring, by ring, ?_⟩
  field_simp [ne_of_gt h10pos]
  nlinarith [h10sq]

/-- Global optimality of `x = 3` in the symmetric open-book family:
`∀ x ≥ 0, 3 / √10 ≤ 6 √(1 + x²) / (2 + 6 x)`, with equality iff `x = 3`. -/
theorem b3_uniform_extremizer_optimal_over_all_x (x : ℝ) (hx : 0 ≤ x) :
    3 / Real.sqrt 10 ≤ (6 * Real.sqrt (1 + x ^ 2)) / (2 + 6 * x) ∧
    (3 / Real.sqrt 10 = (6 * Real.sqrt (1 + x ^ 2)) / (2 + 6 * x) ↔ x = 3) := by
  have h10pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hden : 0 < 2 + 6 * x := by linarith
  have hsq1x : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hnn1 : 0 ≤ 3 * (2 + 6 * x) := by linarith
  have hnn2 : 0 ≤ 6 * Real.sqrt (1 + x ^ 2) * Real.sqrt 10 := by positivity
  have hdiff : (6 * Real.sqrt (1 + x ^ 2) * Real.sqrt 10) ^ 2 - (3 * (2 + 6 * x)) ^ 2 =
      36 * (x - 3) ^ 2 := by
    have hmul : (Real.sqrt (1 + x ^ 2) * Real.sqrt 10) ^ 2 = (1 + x ^ 2) * 10 := by
      rw [mul_pow, hsq1x, h10sq]
    nlinarith [hmul]
  constructor
  · rw [div_le_div_iff₀ h10pos hden]
    have hsq : (3 * (2 + 6 * x)) ^ 2 ≤ (6 * Real.sqrt (1 + x ^ 2) * Real.sqrt 10) ^ 2 := by
      nlinarith [hdiff, sq_nonneg (x - 3)]
    nlinarith
  · rw [div_eq_div_iff (ne_of_gt h10pos) (ne_of_gt hden)]
    constructor
    · intro heq
      have hsq : (6 * Real.sqrt (1 + x ^ 2) * Real.sqrt 10) ^ 2 = (3 * (2 + 6 * x)) ^ 2 := by
        rw [heq]
      have h0 : (x - 3) ^ 2 = 0 := by linarith
      nlinarith
    · rintro rfl
      have h0 : (6 * Real.sqrt (1 + (3 : ℝ) ^ 2) * Real.sqrt 10) ^ 2 = (3 * (2 + 6 * 3)) ^ 2 := by
        linarith
      nlinarith

/-! ### 8. Explicit-Hypothesis Spectral Corollary (Honest ETG Theorem 4.3 Interface) -/

/-- The Okamura–Seymour supply sum `C_F = ∑_{a ∈ {0,1}, j ∈ {2,3,4}} d_F(a, j)`
of a five-site spectral point `F`. -/
noncomputable def spectralC {k : Type*} [CommSemiring k] (F : SpectralPoint k (Fin 5)) : ℝ :=
  (F.wireDist 0 2 + F.wireDist 1 2) +
  (F.wireDist 0 3 + F.wireDist 1 3) +
  (F.wireDist 0 4 + F.wireDist 1 4)

/-- The triangle demand sum `P_F = d_F(2,3) + d_F(2,4) + d_F(3,4)` of a five-site spectral point `F`. -/
noncomputable def spectralP {k : Type*} [CommSemiring k] (F : SpectralPoint k (Fin 5)) : ℝ :=
  F.wireDist 2 3 + F.wireDist 2 4 + F.wireDist 3 4

/-- **Explicit-Hypothesis Spectral Corollary (ETG Theorem 4.3 + Theorem B1'):**
Let `k` be any field and `F : SpectralPoint k (Fin 5)`. Assume as an **explicit hypothesis**
(the geometric content of OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*,
Nov 24, 2026, Cor. 3.4 & Thm. 4.3 — explicitly passed as an argument rather than smuggled as an
axiom) that `F.wireDist` embeds isometrically into a pseudometric space `(X, d)` admitting a
Bridson–Haefliger CAT(0) geodesic segment between the images of sites `0` and `1`. Then
$$C_F \ge \frac{3}{\sqrt{10}}\bigl(d_F(0, 1) + P_F\bigr).$$ -/
theorem spectral_k23_uniform_rate_ge_three_div_sqrt_ten {k : Type*} [CommSemiring k]
    (F : SpectralPoint k (Fin 5))
    {X : Type*} {d : X → X → ℝ} (hd : IsPseudometric d)
    (ι : Fin 5 → X)
    (hEmbed : ∀ i j : Fin 5, F.wireDist i j = d (ι i) (ι j))
    (hCAT0 : HasCAT0Geodesic d (ι 0) (ι 1)) :
    (3 / Real.sqrt 10) * (F.wireDist 0 1 + spectralP F) ≤ spectralC F := by
  unfold spectralC spectralP
  simp_rw [hEmbed]
  exact cat0_five_point_uniform_three_div_sqrt_ten hd hCAT0

/-- **Ratio Form of the Explicit-Hypothesis Spectral Corollary:**
Under the same explicit CAT(0) embedding hypothesis `hCAT0`, whenever `d_F(0,1) + P_F > 0`,
$$\frac{C_F}{d_F(0, 1) + P_F} \ge \frac{3}{\sqrt{10}} \approx 0.948683.$$
Taking the infimum over all spectral points with `d_F(0,1) + P_F > 0` via Strassen duality
(Eq. (5.1) of the paper) yields `R*_k ≥ 3 / √10` over every field `k`. -/
theorem spectral_k23_rate_ratio_ge_three_div_sqrt_ten {k : Type*} [CommSemiring k]
    (F : SpectralPoint k (Fin 5))
    {X : Type*} {d : X → X → ℝ} (hd : IsPseudometric d)
    (ι : Fin 5 → X)
    (hEmbed : ∀ i j : Fin 5, F.wireDist i j = d (ι i) (ι j))
    (hCAT0 : HasCAT0Geodesic d (ι 0) (ι 1))
    (hpos : 0 < F.wireDist 0 1 + spectralP F) :
    3 / Real.sqrt 10 ≤ spectralC F / (F.wireDist 0 1 + spectralP F) := by
  rw [le_div_iff₀ hpos]
  exact spectral_k23_uniform_rate_ge_three_div_sqrt_ten F hd ι hEmbed hCAT0

/-! ### 9. Exact Rate Hierarchy & `ω ≤ 9/4` Arithmetic Checks -/

/-- Exact arithmetic comparisons for the Okamura–Seymour rate hierarchy:
`3/4 < 6/7 < 9/10 < 2√2/3 < 1 / (2 - 2√2/3) < 3/√10 < 1`. -/
theorem okamura_seymour_rate_hierarchy :
    (3 / 4 : ℝ) < 6 / 7 ∧
    (6 / 7 : ℝ) < 9 / 10 ∧
    (9 / 10 : ℝ) < 2 * Real.sqrt 2 / 3 ∧
    2 * Real.sqrt 2 / 3 < 1 / (2 - 2 * Real.sqrt 2 / 3) ∧
    1 / (2 - 2 * Real.sqrt 2 / 3) < 3 / Real.sqrt 10 ∧
    3 / Real.sqrt 10 < 1 := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h10pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h2gt : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith
  have h2lt : Real.sqrt 2 < (1.415 : ℝ) := by nlinarith
  have h10gt : (3.162 : ℝ) < Real.sqrt 10 := by nlinarith
  have h10lt : Real.sqrt 10 < (3.163 : ℝ) := by nlinarith
  have hden_pos : 0 < 2 - 2 * Real.sqrt 2 / 3 := by linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [lt_div_iff₀ hden_pos]
    nlinarith [h2sq]
  · rw [div_lt_div_iff₀ hden_pos h10pos]
    nlinarith [h2lt, h10lt]
  · rw [div_lt_one h10pos]
    nlinarith [h10sq]

/-- Exact `ω = 9/4` evaluations:
- Okamura–Seymour constructive algebraic bound `ω / (2(ω - 1)) = 9/10`;
- Six-site `K_{3,3} → K_3 ⊔ K_3` bound `(ω + 6) / (4ω) = 11/12`;
- `3/√2 < 9/4` (explaining why the v1 conditional `B₃` barrier `ω < 3/√2` is non-binding
  if `ω = 9/4`). -/
theorem omega_nine_fourths_benchmarks :
    ((9 / 4 : ℝ) / (2 * ((9 / 4 : ℝ) - 1)) = 9 / 10) ∧
    (((9 / 4 : ℝ) + 6) / (4 * (9 / 4 : ℝ)) = 11 / 12) ∧
    3 / Real.sqrt 2 < (9 / 4 : ℝ) := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [div_lt_iff₀ h2pos]
  nlinarith

end CAT0FivePoint

end HyperbolicTensorSpectrum
