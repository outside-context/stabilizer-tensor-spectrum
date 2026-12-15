import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Operational Separable / LOCC Exact Postselection Converse (Theorem D.1)

Machine-verifies **Theorem D.1** (exact pure-target separable-operation / LOCC postselection
converse over `ℂ`, Section 6.1) and its exact applications
to `K_{2,3}(d)`, handling **arbitrary (possibly singular) rectangular product Kraus operators**
rigorously via the Hermitian spectral theorem on `M_i = K_i K_iᴴ`, with **0 `sorry`, 0 custom
axioms, 0 `native_decide`**.

*Scope disclosure:* This module formalizes the **exact cut-product pure-target** separable-operation
(`IsSeparableOp`) converse (Theorem D.1, where `|ψ⟩ = |α⟩_L ⊗ |β⟩_R` has zero cut entanglement
`S(ψ_L) = 0`), its exact applications to `K_{2,3}(d) → K_2(a) ∪ K_3(b)` and
`K_{2,3}(d) → E_{01}(d) ⊗ GHZ_{234}(g)`, and the single-copy Strassen `h = 2, R = 7` witness +
numeric rate inequality (Theorem D.5(i),(iii)). The inclusion `LOCC ⊂ SEP` (every finite-round
LOCC protocol with absorbed local ancillas defines a trace-nonincreasing separable operation),
the general non-cut-product entropy form `s² D_in exp(S(ψ_L) - ∑ S(ρ_i))`, the mixed-output
**approximate-fidelity** strong converse (`p_succ f^k` / `p_succ f^2`, Theorem D.2 via Hadamard
Three-Lines interpolation), the 1-way LOCC Fourier-phase syndrome protocol (Theorem D.4), and
the full asymptotic time-sharing assembly of Theorem D.5(ii) (`p_succ = D^{-5.301 - o(1)}`) are
established at the paper level (Section 6 of the accompanying paper).
This module makes no claim excluding unknown abstract points in the full Jensen–Vrana
asymptotic spectrum `Δ(𝒮_5)`.

## Main Theorems
1. **`single_branch_separable_prob_le`**: For any multipartite state `φ` on `I = L ⊔ R` satisfying
   the bipartite Schmidt bound `|⟨u ⊗ v | φ⟩|² ≤ D⁻¹ ‖u‖² ‖v‖²` (i.e. `s² = D⁻¹`), any pure
   product target state `ψ = α ⊗ β` across `L | R` whose individual local marginals satisfy
   `ρ_i(ψ) ⪯ r_i⁻¹ I` (`MarginalSpecBound ψ r`, i.e. `‖ρ_i‖_∞ ≤ r_i⁻¹`), and any product Kraus
   operator `K = ⊗_i K_i` mapping `K |φ⟩ = θ |ψ⟩` with branch probability `p_K = ‖θ‖²`:
   $$p_K \cdot D \cdot \prod_{i \in I} r_i \le \prod_{i \in I} \operatorname{Tr}(K_i K_i^\dagger).$$
2. **`separable_postselection_prob_le` & `maxEntangled_separable_postselection_prob_le`**:
   Summing over all successful branches of any trace-nonincreasing separable quantum operation
   (strict superset of all finite-round LOCC protocols with arbitrary classical communication and
   local ancillas absorbed into Kraus operators on the input support spaces):
   $$p_{\mathrm{succ}} \le \min\!\left(1,\ \frac{\prod_i d_{\mathrm{in}}(i)}{D \prod_i r_i}\right),$$
   and when `φ` is maximally entangled across `L | R` of Schmidt rank `D = ∏_{i∈L} d_i = ∏_{i∈R} d_i`:
   $$p_{\mathrm{succ}} \le \min\!\left(1,\ \frac{D}{\prod_{i \in I} r_i}\right).$$
3. **`k23_to_k2k3_separable_prob_le` & `k23_to_k2k3_deterministic_and_rate_bound`**:
   For the explicit 6-edge `K_{2,3}(d)` network state (`2` centers of dim `d³`, `3` leaves of dim
   `d²`, bipartition `D = d⁶`) targeting `E_{01}(a) ⊗ E_{23}(b) ⊗ E_{24}(b) ⊗ E_{34}(b)`:
   $$p_{\mathrm{succ}} \le \min\!\left(1,\ \frac{d^6}{a^2 b^6}\right).$$
   Deterministic exact SEP/LOCC (`p_succ = 1`) forces `a² b⁶ ≤ d⁶` (rate `r ≤ 3 / 4`), while at
   any rate `r > 3 / 4` (`a, b ≥ d^r`), `p_succ ≤ d^{6 - 8r}` decays exponentially in block length!
4. **`k23_to_epr_ghz_separable_prob_le`**:
   For `K_{2,3}(d) → E_{01}(d) ⊗ GHZ_{234}(g)`:
   $$p_{\mathrm{succ}} \le \min\!\left(1,\ \frac{d^4}{g^3}\right),$$
   yielding `p_succ ≤ d^{-2 + o(1)}` at Behrend's `g = d^{2 - o(1)}`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace HyperbolicTensorSpectrum

namespace LOCCPostselection

/-! ### 0. Elementary Complex & Real Helpers -/

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_star_eq (z : ℂ) : ‖star z‖ = ‖z‖ := by
  rw [Complex.star_def, Complex.norm_conj]

private lemma norm_inv_sqrt_real_sq {x : ℝ} (hx : 0 ≤ x) :
    ‖((Real.sqrt x)⁻¹ : ℂ)‖ ^ 2 = x⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hx]

private lemma real_prod_le_prod {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hle_a
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hle_s : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hle_a hle_s hfs hga

/-! ### 1. Multipartite State Vectors, Bipartitions, and Separable Quantum Operations -/

section CoreSetup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Computational-basis configurations across all sites `I` with local dimensions `d : I → ℕ`. -/
abbrev Cfg (d : I → ℕ) := ∀ i : I, Fin (d i)

/-- Left-side configurations for bipartition `side : I → Bool`. -/
abbrev LeftCfg (d : I → ℕ) (side : I → Bool) :=
  ∀ i : {i : I // side i = true}, Fin (d i.1)

/-- Right-side configurations for bipartition `side : I → Bool`. -/
abbrev RightCfg (d : I → ℕ) (side : I → Bool) :=
  ∀ i : {i : I // side i = false}, Fin (d i.1)

/-- Canonical bijection splitting `Cfg d` into `LeftCfg d side × RightCfg d side`. -/
def splitCfg (d : I → ℕ) (side : I → Bool) :
    Cfg d ≃ LeftCfg d side × RightCfg d side where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i :=
    if h : side i = true then p.1 ⟨i, h⟩
    else p.2 ⟨i, Bool.eq_false_iff.mpr h⟩
  left_inv x := by
    funext i
    by_cases h : side i = true <;> simp [h]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hf : side i.1 ≠ true := by simp [i.2]
      simp [hf]

@[simp]
theorem splitCfg_symm_of_true (d : I → ℕ) (side : I → Bool)
    (xL : LeftCfg d side) (xR : RightCfg d side) {i : I} (hi : side i = true) :
    (splitCfg d side).symm (xL, xR) i = xL ⟨i, hi⟩ := by
  change (if h : side i = true then xL ⟨i, h⟩ else xR ⟨i, Bool.eq_false_iff.mpr h⟩) = xL ⟨i, hi⟩
  rw [dif_pos hi]

@[simp]
theorem splitCfg_symm_of_false (d : I → ℕ) (side : I → Bool)
    (xL : LeftCfg d side) (xR : RightCfg d side) {i : I} (hi : side i = false) :
    (splitCfg d side).symm (xL, xR) i = xR ⟨i, hi⟩ := by
  change (if h : side i = true then xL ⟨i, h⟩ else xR ⟨i, Bool.eq_false_iff.mpr h⟩) = xR ⟨i, hi⟩
  have hne : side i ≠ true := by simp [hi]
  rw [dif_neg hne]

/-- Product of `f i` splits across `side = true` and `side = false`. -/
theorem prod_split_side {α : Type*} [CommMonoid α] (side : I → Bool) (f : I → α) :
    (∏ i : I, f i) =
      (∏ i : {i : I // side i = true}, f i.1) * (∏ i : {i : I // side i = false}, f i.1) := by
  classical
  let e : I ≃ {i : I // side i = true} ⊕ {i : I // side i = false} :=
    { toFun := fun i => if h : side i = true then Sum.inl ⟨i, h⟩
                        else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
      invFun := fun s => Sum.elim Subtype.val Subtype.val s
      left_inv := fun i => by by_cases h : side i = true <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hf : side b.1 ≠ true := by simp [b.2]
          simp [hf] }
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
  rfl

/-- Canonical bijection splitting site `i₀` off from all remaining sites `j ≠ i₀`. -/
def splitSite (d : I → ℕ) (i₀ : I) :
    Cfg d ≃ Fin (d i₀) × (∀ j : {j : I // j ≠ i₀}, Fin (d j.1)) where
  toFun y := (y i₀, fun j => y j.1)
  invFun p j := if h : j = i₀ then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv y := by
    funext j
    by_cases h : j = i₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.2]

/-- Action of a product Kraus operator `K = ⊗_i K_i` on a multipartite state vector `φ`. -/
def applyProdKraus {din dout : I → ℕ}
    (K : ∀ i : I, Matrix (Fin (dout i)) (Fin (din i)) ℂ)
    (φ : Cfg din → ℂ) : Cfg dout → ℂ :=
  fun y => ∑ x : Cfg din, (∏ i : I, K i (y i) (x i)) * φ x

/-- Squared Hilbert–Schmidt / Frobenius norm `Tr(A Aᴴ) = Tr(Aᴴ A) = ∑_{a,b} ‖A a b‖²`. -/
noncomputable def krausFrobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin n, ‖A a b‖ ^ 2

theorem krausFrobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ krausFrobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Trace-nonincreasing **separable quantum operation** (strict superset of all finite-round LOCC
protocols with arbitrary classical communication and local ancillas):
a finite family `{K s : s ∈ Fin S}` of product Kraus operators satisfying
`∑_s (K s)ᴴ (K s) ⪯ I`, equivalently `∑_s ‖K_s φ‖₂² ≤ ‖φ‖₂²` for every state vector `φ`. -/
def IsSeparableOp {din dout : I → ℕ} {S : ℕ}
    (K : Fin S → ∀ i : I, Matrix (Fin (dout i)) (Fin (din i)) ℂ) : Prop :=
  ∀ φ : Cfg din → ℂ,
    ∑ s : Fin S, ∑ y : Cfg dout, ‖applyProdKraus (K s) φ y‖ ^ 2 ≤ ∑ x : Cfg din, ‖φ x‖ ^ 2

/-- Trace completeness bound for any separable quantum operation:
`∑_s ∏_i Tr(K_{s,i} K_{s,i}ᴴ) ≤ ∏_i din(i)`.
Proved by summing the operator inequality `∑_s ‖K_s |x⟩‖² ≤ 1` over all basis states `|x⟩`. -/
theorem separableOp_frob_sum_le {din dout : I → ℕ} {S : ℕ}
    (K : Fin S → ∀ i : I, Matrix (Fin (dout i)) (Fin (din i)) ℂ)
    (hsep : IsSeparableOp K) :
    ∑ s : Fin S, ∏ i : I, krausFrobSq (K s i) ≤ ((∏ i : I, din i : ℕ) : ℝ) := by
  have hbasis : ∀ x : Cfg din,
      ∑ s : Fin S, ∑ y : Cfg dout, ∏ i : I, ‖K s i (y i) (x i)‖ ^ 2 ≤ 1 := by
    intro x
    have h := hsep (Pi.single x (1 : ℂ))
    have hrhs : ∑ x' : Cfg din, ‖(Pi.single x (1 : ℂ) : Cfg din → ℂ) x'‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hbx; simp [Pi.single_eq_of_ne hbx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hlhs : ∀ s : Fin S, ∀ y : Cfg dout,
        ‖applyProdKraus (K s) (Pi.single x (1 : ℂ)) y‖ ^ 2 =
          ∏ i : I, ‖K s i (y i) (x i)‖ ^ 2 := by
      intro s y
      unfold applyProdKraus
      rw [Finset.sum_eq_single x]
      · simp [norm_prod, Finset.prod_pow]
      · intro b _ hbx; simp [Pi.single_eq_of_ne hbx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hlhs] at h
    rw [hrhs] at h
    exact h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hbasis x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_pi, Finset.sum_comm] at hsum
  have hcard : (∏ i : I, Fintype.card (Fin (din i))) = ∏ i : I, din i := by
    refine Finset.prod_congr rfl fun i _ => Fintype.card_fin (din i)
  rw [hcard] at hsum
  have hfact : ∀ s : Fin S,
      (∑ x : Cfg din, ∑ y : Cfg dout, ∏ i : I, ‖K s i (y i) (x i)‖ ^ 2) =
        ∏ i : I, krausFrobSq (K s i) := by
    intro s
    have h1 : ∀ x : Cfg din,
        (∑ y : Cfg dout, ∏ i : I, ‖K s i (y i) (x i)‖ ^ 2) =
          ∏ i : I, ∑ a : Fin (dout i), ‖K s i a (x i)‖ ^ 2 := fun x =>
      (Fintype.prod_sum (fun (i : I) (a : Fin (dout i)) => ‖K s i a (x i)‖ ^ 2)).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (i : I) (b : Fin (din i)) => ∑ a : Fin (dout i), ‖K s i a b‖ ^ 2)]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold krausFrobSq
    rw [Finset.sum_comm]
  simp_rw [hfact] at hsum
  exact hsum

/-- Local marginal spectral bound `ρ_i(ψ) ⪯ r_i⁻¹ I` (i.e., `λ_max(ρ_i(ψ)) ≤ r_i⁻¹`):
for every site `i` and every unit vector `w ∈ ℂ^{dout i}`, `⟨w | ρ_i(ψ) | w⟩ ≤ r_i⁻¹`. -/
def MarginalSpecBound {dout : I → ℕ} (ψ : Cfg dout → ℂ) (r : I → ℝ) : Prop :=
  ∀ (i : I) (w : Fin (dout i) → ℂ), (∑ a : Fin (dout i), ‖w a‖ ^ 2 = 1) →
    ∑ y' : (∀ j : {j : I // j ≠ i}, Fin (dout j.1)),
      ‖∑ a : Fin (dout i), star (w a) * ψ ((splitSite dout i).symm (a, y'))‖ ^ 2 ≤ (r i)⁻¹

/-- Bipartite entanglement (largest Schmidt coefficient) bound across `side`:
for all `u ∈ ℂ^{Left}`, `v ∈ ℂ^{Right}`, `|⟨u ⊗ v | φ⟩|² ≤ D⁻¹ ‖u‖² ‖v‖²` (i.e. `s² ≤ D⁻¹`). -/
def BipartiteSchmidtBound {din : I → ℕ} (side : I → Bool) (φ : Cfg din → ℂ) (D : ℝ) : Prop :=
  ∀ (u : LeftCfg din side → ℂ) (v : RightCfg din side → ℂ),
    ‖∑ x : Cfg din,
        star (u (splitCfg din side x).1) * star (v (splitCfg din side x).2) * φ x‖ ^ 2 ≤
      D⁻¹ * (∑ a : LeftCfg din side, ‖u a‖ ^ 2) * (∑ b : RightCfg din side, ‖v b‖ ^ 2)

/-- Canonical maximally entangled state across bipartition `side` specified by a bijection
`e : LeftCfg din side ≃ RightCfg din side`. -/
noncomputable def maxEntangledState {din : I → ℕ} (side : I → Bool)
    (e : LeftCfg din side ≃ RightCfg din side) : Cfg din → ℂ :=
  fun x =>
    let p := splitCfg din side x
    if e p.1 = p.2 then ((Real.sqrt (Fintype.card (LeftCfg din side) : ℝ))⁻¹ : ℂ) else 0

theorem maxEntangledState_norm_sq {din : I → ℕ} (side : I → Bool)
    (e : LeftCfg din side ≃ RightCfg din side)
    (hD : 0 < Fintype.card (LeftCfg din side)) :
    ∑ x : Cfg din, ‖maxEntangledState side e x‖ ^ 2 = 1 := by
  unfold maxEntangledState
  rw [← Equiv.sum_comp (splitCfg din side).symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have hinner : ∀ a : LeftCfg din side,
      (∑ b : RightCfg din side,
        ‖if e a = b then ((Real.sqrt (Fintype.card (LeftCfg din side) : ℝ))⁻¹ : ℂ) else 0‖ ^ 2) =
        ((Fintype.card (LeftCfg din side) : ℝ))⁻¹ := by
    intro a
    rw [Finset.sum_eq_single (e a)]
    · rw [if_pos rfl]
      exact norm_inv_sqrt_real_sq (Nat.cast_nonneg _)
    · intro b _ hba
      rw [if_neg (Ne.symm hba)]; simp
    · intro h; exact absurd (Finset.mem_univ (e a)) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDpos : (0 : ℝ) < (Fintype.card (LeftCfg din side) : ℝ) := by exact_mod_cast hD
  exact mul_inv_cancel₀ (ne_of_gt hDpos)

theorem maxEntangledState_schmidt_bound {din : I → ℕ} (side : I → Bool)
    (e : LeftCfg din side ≃ RightCfg din side) :
    BipartiteSchmidtBound side (maxEntangledState side e) (Fintype.card (LeftCfg din side) : ℝ) := by
  intro u v
  unfold maxEntangledState
  rw [← Equiv.sum_comp (splitCfg din side).symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have hinner : ∀ a : LeftCfg din side,
      (∑ b : RightCfg din side,
        star (u a) * star (v b) *
          (if e a = b then ((Real.sqrt (Fintype.card (LeftCfg din side) : ℝ))⁻¹ : ℂ) else 0)) =
        ((Real.sqrt (Fintype.card (LeftCfg din side) : ℝ))⁻¹ : ℂ) * (star (u a) * star (v (e a))) := by
    intro a
    rw [Finset.sum_eq_single (e a)]
    · rw [if_pos rfl]; ring
    · intro b _ hba; rw [if_neg (Ne.symm hba)]; simp
    · intro h; exact absurd (Finset.mem_univ (e a)) h
  simp_rw [hinner, ← Finset.mul_sum]
  rw [norm_mul, mul_pow, norm_inv_sqrt_real_sq (Nat.cast_nonneg _)]
  have htri : ‖∑ a : LeftCfg din side, star (u a) * star (v (e a))‖ ≤
      ∑ a : LeftCfg din side, ‖u a‖ * ‖v (e a)‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, norm_star_eq, norm_star_eq]
  have hsq : ‖∑ a : LeftCfg din side, star (u a) * star (v (e a))‖ ^ 2 ≤
      (∑ a : LeftCfg din side, ‖u a‖ * ‖v (e a)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ a : LeftCfg din side, ‖u a‖ * ‖v (e a)‖) ^ 2 ≤
      (∑ a : LeftCfg din side, ‖u a‖ ^ 2) * (∑ a : LeftCfg din side, ‖v (e a)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖u a‖) (fun a => ‖v (e a)‖)
  have hreidx : ∑ a : LeftCfg din side, ‖v (e a)‖ ^ 2 = ∑ b : RightCfg din side, ‖v b‖ ^ 2 :=
    Equiv.sum_comp e (fun b => ‖v b‖ ^ 2)
  rw [hreidx] at hcs
  have hle : ‖∑ a : LeftCfg din side, star (u a) * star (v (e a))‖ ^ 2 ≤
      (∑ a : LeftCfg din side, ‖u a‖ ^ 2) * (∑ b : RightCfg din side, ‖v b‖ ^ 2) :=
    le_trans hsq hcs
  have hinv_nn : (0 : ℝ) ≤ ((Fintype.card (LeftCfg din side) : ℝ))⁻¹ := by positivity
  calc ((Fintype.card (LeftCfg din side) : ℝ))⁻¹ *
        ‖∑ a : LeftCfg din side, star (u a) * star (v (e a))‖ ^ 2
      ≤ ((Fintype.card (LeftCfg din side) : ℝ))⁻¹ *
        ((∑ a : LeftCfg din side, ‖u a‖ ^ 2) * (∑ b : RightCfg din side, ‖v b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hinv_nn
    _ = ((Fintype.card (LeftCfg din side) : ℝ))⁻¹ *
        (∑ a : LeftCfg din side, ‖u a‖ ^ 2) * (∑ b : RightCfg din side, ‖v b‖ ^ 2) := by ring

end CoreSetup

/-! ### 2. Local Unitary Parseval & Spectral Decomposition of `K_i K_iᴴ` -/

section SpectralTools

/-- Column orthogonality of a unitary matrix `U ∈ U(m)`. -/
theorem unitary_col_inner {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) (a b : Fin m) :
    ∑ y : Fin m, star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * (U : Matrix (Fin m) (Fin m) ℂ) y b =
      if a = b then 1 else 0 := by
  have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U.2) a) b
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

/-- Row orthogonality of a unitary matrix `U ∈ U(m)`. -/
theorem unitary_row_inner {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) (y y' : Fin m) :
    ∑ a : Fin m, (U : Matrix (Fin m) (Fin m) ℂ) y a * star ((U : Matrix (Fin m) (Fin m) ℂ) y' a) =
      if y = y' then 1 else 0 := by
  have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U.2) y) y'
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

/-- Multi-site product unitary Parseval identity: for any finite index set `J` and unitary matrices
`U : ∀ j : J, U(d j)`, rotating `f : (∀ j : J, Fin (d j)) → ℂ` preserves `ℓ²` norm! -/
theorem product_unitary_parseval {J : Type*} [Fintype J] [DecidableEq J] {d : J → ℕ}
    (U : ∀ j : J, Matrix.unitaryGroup (Fin (d j)) ℂ)
    (f : (∀ j : J, Fin (d j)) → ℂ) :
    ∑ a : (∀ j : J, Fin (d j)),
        ‖∑ y : (∀ j : J, Fin (d j)), (∏ j : J, star ((U j : Matrix _ _ ℂ) (y j) (a j))) * f y‖ ^ 2 =
      ∑ y : (∀ j : J, Fin (d j)), ‖f y‖ ^ 2 := by
  let uEntry : ∀ j : J, Fin (d j) → Fin (d j) → ℂ := fun j y a => (U j : Matrix _ _ ℂ) y a
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  have hL : ∀ a : (∀ j : J, Fin (d j)),
      ((‖∑ y : (∀ j : J, Fin (d j)), (∏ j : J, star (uEntry j (y j) (a j))) * f y‖ ^ 2 : ℝ) : ℂ) =
      star (∑ y, (∏ j, star (uEntry j (y j) (a j))) * f y) *
        (∑ y', (∏ j, star (uEntry j (y' j) (a j))) * f y') := fun a =>
    (star_mul_self_eq_norm_sq _).symm
  have hR : ∀ y : (∀ j : J, Fin (d j)), ((‖f y‖ ^ 2 : ℝ) : ℂ) = star (f y) * f y := fun y =>
    (star_mul_self_eq_norm_sq _).symm
  change (∑ a : (∀ j : J, Fin (d j)),
      ((‖∑ y, (∏ j, star (uEntry j (y j) (a j))) * f y‖ ^ 2 : ℝ) : ℂ)) =
    ∑ y : (∀ j : J, Fin (d j)), ((‖f y‖ ^ 2 : ℝ) : ℂ)
  simp_rw [hL, hR]
  calc ∑ a : (∀ j : J, Fin (d j)),
        star (∑ y, (∏ j, star (uEntry j (y j) (a j))) * f y) *
          (∑ y', (∏ j, star (uEntry j (y' j) (a j))) * f y')
      = ∑ a : (∀ j : J, Fin (d j)), ∑ y, ∑ y', (star (f y) * f y') *
          ∏ j : J, (uEntry j (y j) (a j) * star (uEntry j (y' j) (a j))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [star_mul', star_prod]
        simp only [star_star]
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
        ring
    _ = ∑ y, ∑ y', (star (f y) * f y') *
          ∑ a : (∀ j : J, Fin (d j)), ∏ j : J, (uEntry j (y j) (a j) * star (uEntry j (y' j) (a j))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ y, ∑ y', (star (f y) * f y') *
          ∏ j : J, (if y j = y' j then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        congr 1
        rw [← Fintype.prod_sum (fun (j : J) (aj : Fin (d j)) =>
          uEntry j (y j) aj * star (uEntry j (y' j) aj))]
        refine Finset.prod_congr rfl fun j _ => unitary_row_inner (U j) (y j) (y' j)
    _ = ∑ y, star (f y) * f y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'y
          have hex : ∃ j : J, y j ≠ y' j := by
            by_contra hall; push Not at hall; exact hy'y (funext hall).symm
          rcases hex with ⟨j₀, hj₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀), mul_zero]
        · intro h; exact absurd (Finset.mem_univ y) h

/-- Spectral data of `M = A * Aᴴ` for ANY matrix `A : Matrix (Fin m) (Fin n) ℂ` (singular or not!):
produces a unitary `U ∈ U(m)`, real eigenvalues `lam : Fin m → ℝ`, and row vectors
`w a := Aᴴ *ᵥ U_col a` satisfying:
1. `0 ≤ lam a` for all `a`;
2. `∑_a lam a = krausFrobSq A`;
3. `∑_x star (w a x) * w b x = if a = b then (lam a : ℂ) else 0` (exact orthogonality!);
4. `∑_y star (U y a) * A y x = star (w a x)`. -/
theorem mul_conjTranspose_spectral_data {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin m) ℂ) (lam : Fin m → ℝ) (w : Fin m → Fin n → ℂ),
      (∀ a : Fin m, 0 ≤ lam a) ∧
      (∑ a : Fin m, lam a = krausFrobSq A) ∧
      (∀ a b : Fin m, ∑ x : Fin n, star (w a x) * w b x = if a = b then (lam a : ℂ) else 0) ∧
      (∀ a : Fin m, ∀ x : Fin n,
        ∑ y : Fin m, star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x = star (w a x)) := by
  let M : Matrix (Fin m) (Fin m) ℂ := A * Aᴴ
  have hM : M.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  let U : Matrix.unitaryGroup (Fin m) ℂ := hM.eigenvectorUnitary
  let lam : Fin m → ℝ := hM.eigenvalues
  let w : Fin m → Fin n → ℂ := fun a x =>
    ∑ y : Fin m, star (A y x) * (U : Matrix (Fin m) (Fin m) ℂ) y a
  have hdiag : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * M * (U : Matrix (Fin m) (Fin m) ℂ) =
      Matrix.diagonal (fun a => (lam a : ℂ)) := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
  have horth : ∀ a b : Fin m,
      ∑ x : Fin n, star (w a x) * w b x = if a = b then (lam a : ℂ) else 0 := by
    intro a b
    have hentry := congr_fun (congr_fun hdiag a) b
    simp only [Matrix.diagonal_apply] at hentry
    rw [← hentry]
    have h1' : ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * M * (U : Matrix (Fin m) (Fin m) ℂ)) a b =
        ∑ y' : Fin m, ∑ y : Fin m, ∑ x : Fin n,
          star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x *
            star (A y' x) * (U : Matrix (Fin m) (Fin m) ℂ) y' b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x : Fin n, star (w a x) * w b x =
        ∑ x : Fin n, ∑ y : Fin m, ∑ y' : Fin m,
          star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x *
            star (A y' x) * (U : Matrix (Fin m) (Fin m) ℂ) y' b := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [w]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [star_mul', star_star]
      ring
    rw [h1', h2]
    calc ∑ x : Fin n, ∑ y : Fin m, ∑ y' : Fin m,
            star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x *
              star (A y' x) * (U : Matrix (Fin m) (Fin m) ℂ) y' b
        = ∑ y : Fin m, ∑ x : Fin n, ∑ y' : Fin m,
            star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x *
              star (A y' x) * (U : Matrix (Fin m) (Fin m) ℂ) y' b := Finset.sum_comm
      _ = ∑ y : Fin m, ∑ y' : Fin m, ∑ x : Fin n,
            star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x *
              star (A y' x) * (U : Matrix (Fin m) (Fin m) ℂ) y' b := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y' : Fin m, ∑ y : Fin m, ∑ x : Fin n,
            star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x *
              star (A y' x) * (U : Matrix (Fin m) (Fin m) ℂ) y' b := Finset.sum_comm
  have hlam_nn : ∀ a : Fin m, 0 ≤ lam a := by
    intro a
    have h := horth a a
    simp only [↓reduceIte] at h
    have hre : lam a = ∑ x : Fin n, ‖w a x‖ ^ 2 := by
      have h1 := congr_arg Complex.re h
      rw [Complex.re_sum, Complex.ofReal_re] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    rw [hre]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htrace : ∑ a : Fin m, lam a = krausFrobSq A := by
    apply Complex.ofReal_injective
    push_cast
    have htr1 : ∑ a : Fin m, (lam a : ℂ) =
        Matrix.trace ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * M * (U : Matrix (Fin m) (Fin m) ℂ)) := by
      rw [hdiag, Matrix.trace_diagonal]
    have htr2 : Matrix.trace ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * M * (U : Matrix (Fin m) (Fin m) ℂ)) =
        Matrix.trace M := by
      have hU : (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    have htr3 : Matrix.trace M = ∑ a : Fin m, ∑ b : Fin n, ((‖A a b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, M, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        mul_star_self_eq_norm_sq (A a b)
    rw [htr1, htr2, htr3]
    unfold krausFrobSq
    push_cast
    rfl
  have hstar : ∀ a : Fin m, ∀ x : Fin n,
      ∑ y : Fin m, star ((U : Matrix (Fin m) (Fin m) ℂ) y a) * A y x = star (w a x) := by
    intro a x
    dsimp only [w]
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [star_mul', star_star]
    ring
  exact ⟨U, lam, w, hlam_nn, htrace, horth, hstar⟩

end SpectralTools

/-! ### 3. Modular AM-GM & Schmidt Bounds for Single-Branch and Full Separable Operations -/

section MainTheorem

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Pure real-analytic weighted AM-GM lemma (Step E of Theorem D.1):
given probability distribution `P : Cfg dout → ℝ` (`∑ P = 1`), nonnegative eigenvalues `lam i a`
with `∑_a lam i a = tr i`, positivity on `supp(P)`, and marginal bounds `marg i a ≤ (r i)⁻¹`:
$$\prod_{i \in I} r_i \le \left(\sum_{c : \mathrm{Cfg}\ \mathrm{dout}} \frac{P(c)}{\prod_i \mathrm{lam}\ i\ (c\ i)}\right) \cdot \prod_{i \in I} \mathrm{tr}(i).$$ -/
private theorem weighted_amgm_marginal_prod_le {dout : I → ℕ}
    (P : Cfg dout → ℝ) (hP_nn : ∀ c, 0 ≤ P c) (hP_sum : ∑ c : Cfg dout, P c = 1)
    (lam : ∀ i : I, Fin (dout i) → ℝ) (hlam_nn : ∀ i a, 0 ≤ lam i a)
    (tr : I → ℝ) (htr_eq : ∀ i, ∑ a : Fin (dout i), lam i a = tr i)
    (hlam_pos : ∀ c : Cfg dout, 0 < P c → ∀ i : I, 0 < lam i (c i))
    (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hmarg_le : ∀ (i : I) (a : Fin (dout i)),
      (∑ y' : (∀ j : {j : I // j ≠ i}, Fin (dout j.1)),
        P ((splitSite dout i).symm (a, y'))) ≤ (r i)⁻¹) :
    (∏ i : I, r i) ≤
      (∑ c : Cfg dout, P c / ∏ i : I, lam i (c i)) * (∏ i : I, tr i) := by
  classical
  let marg : ∀ i : I, Fin (dout i) → ℝ := fun i a =>
    ∑ y' : (∀ j : {j : I // j ≠ i}, Fin (dout j.1)), P ((splitSite dout i).symm (a, y'))
  have hmarg_nn : ∀ i a, 0 ≤ marg i a := fun i a => Finset.sum_nonneg fun _ _ => hP_nn _
  have hmarg_sum : ∀ i : I, ∑ a : Fin (dout i), marg i a = 1 := by
    intro i
    dsimp only [marg]
    rw [← Fintype.sum_prod_type', Equiv.sum_comp (splitSite dout i).symm P]
    exact hP_sum
  have hlam_pos_marg : ∀ i a, 0 < marg i a → 0 < lam i a := by
    intro i a hpos
    by_contra hle; push Not at hle
    have hall0 : ∀ y', P ((splitSite dout i).symm (a, y')) = 0 := by
      intro y'
      rcases eq_or_lt_of_le (hP_nn ((splitSite dout i).symm (a, y'))) with h0 | hgt
      · exact h0.symm
      · have hlp := hlam_pos _ hgt i
        simp [splitSite] at hlp
        linarith
    have hm0 : marg i a = 0 := Finset.sum_eq_zero fun y' _ => hall0 y'
    linarith
  -- Per-site AM-GM: `∏_{a ∈ Si} (lam i a)^(marg i a) ≤ (r i)⁻¹ * tr i`.
  have hsite_amgm : ∀ i : I,
      ∏ a ∈ Finset.univ.filter (fun a => 0 < marg i a), (lam i a) ^ (marg i a) ≤
        (r i)⁻¹ * tr i := by
    intro i
    let Si : Finset (Fin (dout i)) := Finset.univ.filter (fun a => 0 < marg i a)
    have hSi_sum : ∑ a ∈ Si, marg i a = 1 := by
      rw [← hmarg_sum i]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
      simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      exact le_antisymm ha (hmarg_nn i a)
    have hamgm := Real.geom_mean_le_arith_mean_weighted Si (fun a => marg i a)
      (fun a => lam i a / marg i a)
      (fun a _ => hmarg_nn i a) hSi_sum
      (fun a _ => div_nonneg (hlam_nn i a) (hmarg_nn i a))
    have hrhs_le : ∑ a ∈ Si, marg i a * (lam i a / marg i a) ≤ tr i := by
      calc ∑ a ∈ Si, marg i a * (lam i a / marg i a)
          = ∑ a ∈ Si, lam i a := by
            refine Finset.sum_congr rfl fun a ha =>
              mul_div_cancel₀ _ (ne_of_gt (Finset.mem_filter.mp ha).2)
        _ ≤ ∑ a : Fin (dout i), lam i a := Finset.sum_le_univ_sum_of_nonneg (hlam_nn i)
        _ = tr i := htr_eq i
    have hprod_split :
        (∏ a ∈ Si, (lam i a) ^ (marg i a)) =
          (∏ a ∈ Si, (marg i a) ^ (marg i a)) * (∏ a ∈ Si, (lam i a / marg i a) ^ (marg i a)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha => ?_
      have hp : 0 < marg i a := (Finset.mem_filter.mp ha).2
      rw [← Real.mul_rpow (le_of_lt hp) (div_nonneg (hlam_nn i a) (le_of_lt hp)),
          mul_div_cancel₀ _ (ne_of_gt hp)]
    have hmarg_prod_le : ∏ a ∈ Si, (marg i a) ^ (marg i a) ≤ (r i)⁻¹ := by
      calc ∏ a ∈ Si, (marg i a) ^ (marg i a)
          ≤ ∏ a ∈ Si, ((r i)⁻¹) ^ (marg i a) :=
            real_prod_le_prod Si _ _
              (fun a _ => Real.rpow_nonneg (hmarg_nn i a) _)
              (fun a _ => Real.rpow_le_rpow (hmarg_nn i a) (hmarg_le i a) (hmarg_nn i a))
        _ = ((r i)⁻¹) ^ (∑ a ∈ Si, marg i a) :=
            (Real.rpow_sum_of_pos (inv_pos.mpr (hr i)) _ _).symm
        _ = (r i)⁻¹ := by rw [hSi_sum, Real.rpow_one]
    have hge_nn : 0 ≤ ∏ a ∈ Si, (lam i a / marg i a) ^ (marg i a) :=
      Finset.prod_nonneg fun a _ => Real.rpow_nonneg (div_nonneg (hlam_nn i a) (hmarg_nn i a)) _
    rw [hprod_split]
    exact le_trans (mul_le_mul_of_nonneg_right hmarg_prod_le hge_nn)
      (mul_le_mul_of_nonneg_left (le_trans hamgm hrhs_le) (le_of_lt (inv_pos.mpr (hr i))))
  have hsite_pos : ∀ i : I,
      0 < ∏ a ∈ Finset.univ.filter (fun a => 0 < marg i a), (lam i a) ^ (marg i a) := fun i =>
    Finset.prod_pos fun a ha =>
      Real.rpow_pos_of_pos (hlam_pos_marg i a (Finset.mem_filter.mp ha).2) _
  have htr_pos : ∀ i : I, 0 < tr i := by
    intro i
    have hpos_rhs : 0 < (r i)⁻¹ * tr i := lt_of_lt_of_le (hsite_pos i) (hsite_amgm i)
    have htr_nn : 0 ≤ tr i := by rw [← htr_eq i]; exact Finset.sum_nonneg fun _ _ => hlam_nn i _
    rcases eq_or_lt_of_le htr_nn with h0 | hgt
    · rw [← h0, mul_zero] at hpos_rhs; exact absurd hpos_rhs (lt_irrefl 0)
    · exact hgt
  -- Global AM-GM on `Spos = {c | 0 < P c}`:
  let Spos : Finset (Cfg dout) := Finset.univ.filter (fun c => 0 < P c)
  have hSpos_sum : ∑ c ∈ Spos, P c = 1 := by
    rw [← hP_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
    simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
    exact le_antisymm hc (hP_nn c)
  have hglob_amgm :
      (∏ c ∈ Spos, (∏ i : I, lam i (c i))⁻¹ ^ (P c)) ≤
        ∑ c : Cfg dout, P c / ∏ i : I, lam i (c i) := by
    have ham := Real.geom_mean_le_arith_mean_weighted Spos P
      (fun c => (∏ i : I, lam i (c i))⁻¹)
      (fun c _ => hP_nn c) hSpos_sum
      (fun c _ => inv_nonneg.mpr (Finset.prod_nonneg fun i _ => hlam_nn i (c i)))
    have hrhs : ∑ c ∈ Spos, P c * (∏ i : I, lam i (c i))⁻¹ ≤
        ∑ c : Cfg dout, P c / ∏ i : I, lam i (c i) := by
      simp_rw [← div_eq_mul_inv]
      exact Finset.sum_le_univ_sum_of_nonneg fun c =>
        div_nonneg (hP_nn c) (Finset.prod_nonneg fun i _ => hlam_nn i (c i))
    exact le_trans ham hrhs
  -- Factor global geometric mean across sites `i ∈ I`:
  have hgeom_eq :
      (∏ c ∈ Spos, (∏ i : I, lam i (c i))⁻¹ ^ (P c)) =
      ∏ i : I, (∏ a ∈ Finset.univ.filter (fun a => 0 < marg i a), (lam i a) ^ (marg i a))⁻¹ := by
    have hstep1 : ∀ c ∈ Spos,
        ((∏ i : I, lam i (c i))⁻¹ ^ (P c)) = ∏ i : I, ((lam i (c i)) ^ (P c))⁻¹ := by
      intro c _
      rw [Real.inv_rpow (Finset.prod_nonneg fun i _ => hlam_nn i (c i)),
          ← Real.finsetProd_rpow Finset.univ (fun i => lam i (c i)) (fun i _ => hlam_nn i (c i)),
          Finset.prod_inv_distrib]
    rw [Finset.prod_congr rfl hstep1, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_inv_distrib]
    congr 1
    have hfib := (Finset.prod_fiberwise_of_maps_to (s := Spos) (t := Finset.univ)
      (g := fun c : Cfg dout => c i) (fun _ _ => Finset.mem_univ _)
      (fun c => (lam i (c i)) ^ (P c))).symm
    rw [hfib]
    have hdrop :
        (∏ a : Fin (dout i), ∏ c ∈ Spos.filter (fun c => c i = a), (lam i (c i)) ^ (P c)) =
        ∏ a ∈ Finset.univ.filter (fun a => 0 < marg i a),
          ∏ c ∈ Spos.filter (fun c => c i = a), (lam i (c i)) ^ (P c) := by
      refine (Finset.prod_subset (Finset.filter_subset _ _) fun a _ ha => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      have hm0 : marg i a = 0 := le_antisymm ha (hmarg_nn i a)
      have hempty : Spos.filter (fun c => c i = a) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        simp only [Finset.mem_filter, Spos, Finset.mem_univ, true_and] at hc
        rcases hc with ⟨hpos, hci⟩
        have hle : P c ≤ marg i a := by
          dsimp only [marg]
          let y' : ∀ j : {j : I // j ≠ i}, Fin (dout j.1) := fun j => c j.1
          have hceq : (splitSite dout i).symm (a, y') = c := by
            funext k
            by_cases hk : k = i
            · subst hk; simp [splitSite, hci]
            · simp [splitSite, hk, y']
          rw [← hceq]
          exact Finset.single_le_sum (fun _ _ => hP_nn _) (Finset.mem_univ y')
        linarith
      rw [hempty, Finset.prod_empty]
    rw [hdrop]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hmp : 0 < marg i a := (Finset.mem_filter.mp ha).2
    have hlp : 0 < lam i a := hlam_pos_marg i a hmp
    have hconst :
        (∏ c ∈ Spos.filter (fun c => c i = a), (lam i (c i)) ^ (P c)) =
        ∏ c ∈ Spos.filter (fun c => c i = a), (lam i a) ^ (P c) :=
      Finset.prod_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [hconst, ← Real.rpow_sum_of_pos hlp]
    congr 1
    dsimp only [marg]
    have hsum_all :
        (∑ c ∈ Spos.filter (fun c => c i = a), P c) =
        ∑ c ∈ Finset.univ.filter (fun c : Cfg dout => c i = a), P c := by
      refine Finset.sum_subset ?_ fun c hc hnot => ?_
      · intro c hc; simp only [Finset.mem_filter, Spos, Finset.mem_univ, true_and] at hc ⊢; exact hc.2
      · simp only [Finset.mem_filter, Spos, Finset.mem_univ, true_and] at hc hnot
        have hle : ¬ 0 < P c := fun hp => hnot ⟨hp, hc⟩
        exact le_antisymm (not_lt.mp hle) (hP_nn c)
    rw [hsum_all]
    refine (Finset.sum_nbij (fun y' => (splitSite dout i).symm (a, y')) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro y' _; simp [splitSite]
    · intro y₁ _ y₂ _ heq
      have h := congr_arg (splitSite dout i) heq
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h
      exact h.2
    · intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨fun j => c j.1, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp [splitSite, hc]
      · simp [splitSite, hk]
  -- Combine per-site bounds with global AM-GM!
  have hprod_le : (∏ i : I, (r i * (tr i)⁻¹)) ≤ ∑ c : Cfg dout, P c / ∏ i : I, lam i (c i) := by
    have h1 : (∏ i : I, (r i * (tr i)⁻¹)) ≤
        ∏ i : I, (∏ a ∈ Finset.univ.filter (fun a => 0 < marg i a), (lam i a) ^ (marg i a))⁻¹ :=
      real_prod_le_prod Finset.univ _ _
        (fun i _ => mul_nonneg (le_of_lt (hr i)) (inv_nonneg.mpr (le_of_lt (htr_pos i))))
        fun i _ => by
          have hinv := inv_anti₀ (hsite_pos i) (hsite_amgm i)
          rwa [mul_inv, inv_inv] at hinv
    exact le_trans h1 (hgeom_eq ▸ hglob_amgm)
  have hTrProd_pos : 0 < ∏ i : I, tr i := Finset.prod_pos fun i _ => htr_pos i
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib] at hprod_le
  have hmul := mul_le_mul_of_nonneg_right hprod_le (le_of_lt hTrProd_pos)
  have hcancel : ((∏ i : I, r i) * (∏ i : I, tr i)⁻¹) * (∏ i : I, tr i) = ∏ i : I, r i := by
    field_simp [ne_of_gt hTrProd_pos]
  linarith

/-- **Single-Branch Separable Postselection Bound (Theorem D.1 Core)**:
Handles **arbitrary (possibly singular)** local Kraus operators `K_i` rigorously via the Hermitian
spectral theorem on `K_i K_iᴴ` (no matrix inversion or pseudoinverses needed):
$$p_K \cdot D \cdot \prod_{i \in I} r_i \le \prod_{i \in I} \operatorname{Tr}(K_i K_i^\dagger).$$ -/
theorem single_branch_separable_prob_le {din dout : I → ℕ} (side : I → Bool)
    (φ : Cfg din → ℂ) {D : ℝ} (hD : 0 < D) (hφ : BipartiteSchmidtBound side φ D)
    (α : LeftCfg dout side → ℂ) (β : RightCfg dout side → ℂ)
    (hα : ∑ a : LeftCfg dout side, ‖α a‖ ^ 2 = 1)
    (hβ : ∑ b : RightCfg dout side, ‖β b‖ ^ 2 = 1)
    (r : I → ℝ) (hr : ∀ i : I, 0 < r i)
    (hmar : MarginalSpecBound (fun y => α (splitCfg dout side y).1 * β (splitCfg dout side y).2) r)
    (K : ∀ i : I, Matrix (Fin (dout i)) (Fin (din i)) ℂ)
    (θ : ℂ) (pK : ℝ) (hpK : pK = ‖θ‖ ^ 2)
    (hbranch : ∀ y : Cfg dout,
      applyProdKraus K φ y = θ * (α (splitCfg dout side y).1 * β (splitCfg dout side y).2)) :
    pK * D * (∏ i : I, r i) ≤ ∏ i : I, krausFrobSq (K i) := by
  classical
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hp0 : pK = 0 := by simpa using hpK
    rw [hp0, zero_mul, zero_mul]
    exact Finset.prod_nonneg fun i _ => krausFrobSq_nonneg (K i)
  have hpK_pos : 0 < pK := by rw [hpK]; exact sq_pos_of_pos (norm_pos_iff.mpr hθ0)
  choose U lam w hlam_nn hlam_tr hw_orth hw_star using
    fun i : I => mul_conjTranspose_spectral_data (K i)
  let αt : LeftCfg dout side → ℂ := fun aL =>
    ∑ yL : LeftCfg dout side,
      (∏ i : {i : I // side i = true}, star ((U i.1 : Matrix _ _ ℂ) (yL i) (aL i))) * α yL
  let βt : RightCfg dout side → ℂ := fun aR =>
    ∑ yR : RightCfg dout side,
      (∏ i : {i : I // side i = false}, star ((U i.1 : Matrix _ _ ℂ) (yR i) (aR i))) * β yR
  let ψt : Cfg dout → ℂ := fun a => αt (splitCfg dout side a).1 * βt (splitCfg dout side a).2
  have hαt_norm : ∑ aL : LeftCfg dout side, ‖αt aL‖ ^ 2 = 1 := by
    simpa [αt, hα] using product_unitary_parseval (fun i : {i : I // side i = true} => U i.1) α
  have hβt_norm : ∑ aR : RightCfg dout side, ‖βt aR‖ ^ 2 = 1 := by
    simpa [βt, hβ] using product_unitary_parseval (fun i : {i : I // side i = false} => U i.1) β
  have hψt_norm : ∑ a : Cfg dout, ‖ψt a‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp (splitCfg dout side).symm]
    simp only [ψt, Equiv.apply_symm_apply, Fintype.sum_prod_type, norm_mul, mul_pow]
    simp_rw [← Finset.mul_sum, hβt_norm, mul_one]
    exact hαt_norm
  have hψ_rot : ∀ a : Cfg dout,
      ψt a = ∑ y : Cfg dout,
        (∏ i : I, star ((U i : Matrix _ _ ℂ) (y i) (a i))) *
          (α (splitCfg dout side y).1 * β (splitCfg dout side y).2) := by
    intro a
    rw [← Equiv.sum_comp (splitCfg dout side).symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    dsimp only [ψt, αt, βt]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun yL _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yR _ => ?_
    have hps := prod_split_side side
      (fun i : I => star ((U i : Matrix _ _ ℂ) ((splitCfg dout side).symm (yL, yR) i) (a i)))
    have hL : (∏ i : {i : I // side i = true},
        star ((U i.1 : Matrix _ _ ℂ) ((splitCfg dout side).symm (yL, yR) i.1) (a i.1))) =
        ∏ i : {i : I // side i = true},
          star ((U i.1 : Matrix _ _ ℂ) (yL i) ((splitCfg dout side a).1 i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [splitCfg_symm_of_true _ _ _ _ i.2]; rfl
    have hR : (∏ i : {i : I // side i = false},
        star ((U i.1 : Matrix _ _ ℂ) ((splitCfg dout side).symm (yL, yR) i.1) (a i.1))) =
        ∏ i : {i : I // side i = false},
          star ((U i.1 : Matrix _ _ ℂ) (yR i) ((splitCfg dout side a).2 i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [splitCfg_symm_of_false _ _ _ _ i.2]; rfl
    rw [hps, hL, hR]; ring
  have hψt_eq : ∀ a : Cfg dout,
      θ * ψt a = ∑ x : Cfg din, (∏ i : I, star (w i (a i) (x i))) * φ x := by
    intro a
    calc θ * ψt a
        = ∑ y : Cfg dout,
            (∏ i : I, star ((U i : Matrix _ _ ℂ) (y i) (a i))) * applyProdKraus K φ y := by
          rw [hψ_rot a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hbranch y]; ring
      _ = ∑ y : Cfg dout, ∑ x : Cfg din,
            (∏ i : I, star ((U i : Matrix _ _ ℂ) (y i) (a i)) * K i (y i) (x i)) * φ x := by
          refine Finset.sum_congr rfl fun y _ => ?_
          unfold applyProdKraus
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc, ← Finset.prod_mul_distrib]
      _ = ∑ x : Cfg din,
            (∏ i : I, ∑ yi : Fin (dout i), star ((U i : Matrix _ _ ℂ) yi (a i)) * K i yi (x i)) * φ x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul,
              ← Fintype.prod_sum (fun (i : I) (yi : Fin (dout i)) =>
                star ((U i : Matrix _ _ ℂ) yi (a i)) * K i yi (x i))]
      _ = ∑ x : Cfg din, (∏ i : I, star (w i (a i) (x i))) * φ x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1; refine Finset.prod_congr rfl fun i _ => hw_star i (a i) (x i)
  -- Support positivity (handles singular `K_i`!):
  have hlam_pos_of_ψt_ne : ∀ a : Cfg dout, ψt a ≠ 0 → ∀ i : I, 0 < lam i (a i) := by
    intro a hne i
    rcases eq_or_lt_of_le (hlam_nn i (a i)) with h0 | hpos
    · exfalso
      have hw0 : ∀ x : Fin (din i), w i (a i) x = 0 := by
        have h := hw_orth i (a i) (a i)
        simp only [↓reduceIte, ← h0, Complex.ofReal_zero] at h
        have hsum0 : ∑ x : Fin (din i), ‖w i (a i) x‖ ^ 2 = 0 := by
          have hre := congr_arg Complex.re h
          rw [Complex.re_sum, Complex.zero_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
        intro x
        have hx0 : ‖w i (a i) x‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 x (Finset.mem_univ x)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
      have heq := hψt_eq a
      have hzero : ∑ x : Cfg din, (∏ j : I, star (w j (a j) (x j))) * φ x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hw0 (x i)]), zero_mul]
      rw [hzero] at heq
      exact mul_ne_zero hθ0 hne heq
    · exact hpos
  have hex_βt : ∃ aR : RightCfg dout side, βt aR ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ aR : RightCfg dout side, ‖βt aR‖ ^ 2 = 0 := by simp [hall]
    linarith
  have hex_αt : ∃ aL : LeftCfg dout side, αt aL ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ aL : LeftCfg dout side, ‖αt aL‖ ^ 2 = 0 := by simp [hall]
    linarith
  have hlam_pos_L : ∀ aL : LeftCfg dout side, αt aL ≠ 0 →
      ∀ i : {i : I // side i = true}, 0 < lam i.1 (aL i) := by
    intro aL hne i; rcases hex_βt with ⟨aR, hβne⟩
    have hψne : ψt ((splitCfg dout side).symm (aL, aR)) ≠ 0 := by
      dsimp only [ψt]; rw [Equiv.apply_symm_apply]; exact mul_ne_zero hne hβne
    have h := hlam_pos_of_ψt_ne _ hψne i.1
    rwa [splitCfg_symm_of_true _ _ _ _ i.2] at h
  have hlam_pos_R : ∀ aR : RightCfg dout side, βt aR ≠ 0 →
      ∀ i : {i : I // side i = false}, 0 < lam i.1 (aR i) := by
    intro aR hne i; rcases hex_αt with ⟨aL, hαne⟩
    have hψne : ψt ((splitCfg dout side).symm (aL, aR)) ≠ 0 := by
      dsimp only [ψt]; rw [Equiv.apply_symm_apply]; exact mul_ne_zero hαne hne
    have h := hlam_pos_of_ψt_ne _ hψne i.1
    rwa [splitCfg_symm_of_false _ _ _ _ i.2] at h
  -- Whitened test vectors `u`, `v` for bipartite Cauchy–Schwarz / Schmidt bound:
  let cL : LeftCfg dout side → ℂ := fun aL =>
    αt aL / (∏ i : {i : I // side i = true}, (lam i.1 (aL i) : ℂ))
  let cR : RightCfg dout side → ℂ := fun aR =>
    βt aR / (∏ i : {i : I // side i = false}, (lam i.1 (aR i) : ℂ))
  let u : LeftCfg din side → ℂ := fun xL =>
    ∑ aL : LeftCfg dout side, cL aL * ∏ i : {i : I // side i = true}, w i.1 (aL i) (xL i)
  let v : RightCfg din side → ℂ := fun xR =>
    ∑ aR : RightCfg dout side, cR aR * ∏ i : {i : I // side i = false}, w i.1 (aR i) (xR i)
  let S_L : ℝ := ∑ aL : LeftCfg dout side, ‖αt aL‖ ^ 2 / ∏ i : {i : I // side i = true}, lam i.1 (aL i)
  let S_R : ℝ := ∑ aR : RightCfg dout side, ‖βt aR‖ ^ 2 / ∏ i : {i : I // side i = false}, lam i.1 (aR i)
  have hu_norm : ∑ xL : LeftCfg din side, ‖u xL‖ ^ 2 = S_L := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_sum]
    have hL : ∀ xL, ((‖u xL‖ ^ 2 : ℝ) : ℂ) = star (u xL) * u xL := fun xL =>
      (star_mul_self_eq_norm_sq _).symm
    simp_rw [hL]
    calc ∑ xL : LeftCfg din side, star (u xL) * u xL
        = ∑ aL, ∑ aL', (star (cL aL) * cL aL') *
            ∑ xL : LeftCfg din side, ∏ i : {i : I // side i = true},
              star (w i.1 (aL i) (xL i)) * w i.1 (aL' i) (xL i) := by
          dsimp only [u]
          have hexp : ∀ xL : LeftCfg din side,
              star (∑ aL, cL aL * ∏ i : {i : I // side i = true}, w i.1 (aL i) (xL i)) *
                (∑ aL', cL aL' * ∏ i : {i : I // side i = true}, w i.1 (aL' i) (xL i)) =
              ∑ aL, ∑ aL', (star (cL aL) * cL aL') *
                ∏ i : {i : I // side i = true},
                  star (w i.1 (aL i) (xL i)) * w i.1 (aL' i) (xL i) := by
            intro xL
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun aL _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun aL' _ => ?_
            rw [star_mul', star_prod, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
          simp_rw [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun aL _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun aL' _ => (Finset.mul_sum ..).symm
      _ = ∑ aL, (star (cL aL) * cL aL) *
            ∏ i : {i : I // side i = true}, (lam i.1 (aL i) : ℂ) := by
          refine Finset.sum_congr rfl fun aL _ => ?_
          have hinner : ∀ aL' : LeftCfg dout side,
              (∑ xL : LeftCfg din side, ∏ i : {i : I // side i = true},
                star (w i.1 (aL i) (xL i)) * w i.1 (aL' i) (xL i)) =
              if aL = aL' then ∏ i : {i : I // side i = true}, (lam i.1 (aL i) : ℂ) else 0 := by
            intro aL'
            rw [← Fintype.prod_sum (fun (i : {i : I // side i = true}) (xi : Fin (din i.1)) =>
              star (w i.1 (aL i) xi) * w i.1 (aL' i) xi)]
            simp_rw [hw_orth]
            by_cases heq : aL = aL'
            · subst heq; simp
            · rw [if_neg heq]
              have hex : ∃ i : {i : I // side i = true}, aL i ≠ aL' i := by
                by_contra hall; push Not at hall; exact heq (funext hall)
              rcases hex with ⟨i₀, hi₀⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
          simp_rw [hinner]
          rw [Finset.sum_eq_single aL]
          · simp
          · intro aL' _ hne; rw [if_neg (Ne.symm hne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ aL) h
      _ = (S_L : ℂ) := by
          dsimp only [S_L]; push_cast
          refine Finset.sum_congr rfl fun aL _ => ?_
          by_cases hα0 : αt aL = 0
          · simp [cL, hα0]
          · have hprod_pos : (0 : ℝ) < ∏ i : {i : I // side i = true}, lam i.1 (aL i) :=
              Finset.prod_pos fun i _ => hlam_pos_L aL hα0 i
            have hprod_ne : (∏ i : {i : I // side i = true}, (lam i.1 (aL i) : ℂ)) ≠ 0 := by
              rw [← Complex.ofReal_prod]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hprod_pos)
            dsimp only [cL]
            rw [star_div₀, star_prod]
            have hst : ∀ i : {i : I // side i = true}, star ((lam i.1 (aL i) : ℂ)) = (lam i.1 (aL i) : ℂ) :=
              fun i => Complex.conj_ofReal _
            simp_rw [hst]
            have hsq : star (αt aL) * αt aL = ((‖αt aL‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq _
            rw [div_mul_div_comm, hsq]
            push_cast
            field_simp [hprod_ne]
  have hv_norm : ∑ xR : RightCfg din side, ‖v xR‖ ^ 2 = S_R := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_sum]
    have hL : ∀ xR, ((‖v xR‖ ^ 2 : ℝ) : ℂ) = star (v xR) * v xR := fun xR =>
      (star_mul_self_eq_norm_sq _).symm
    simp_rw [hL]
    calc ∑ xR : RightCfg din side, star (v xR) * v xR
        = ∑ aR, ∑ aR', (star (cR aR) * cR aR') *
            ∑ xR : RightCfg din side, ∏ i : {i : I // side i = false},
              star (w i.1 (aR i) (xR i)) * w i.1 (aR' i) (xR i) := by
          dsimp only [v]
          have hexp : ∀ xR : RightCfg din side,
              star (∑ aR, cR aR * ∏ i : {i : I // side i = false}, w i.1 (aR i) (xR i)) *
                (∑ aR', cR aR' * ∏ i : {i : I // side i = false}, w i.1 (aR' i) (xR i)) =
              ∑ aR, ∑ aR', (star (cR aR) * cR aR') *
                ∏ i : {i : I // side i = false},
                  star (w i.1 (aR i) (xR i)) * w i.1 (aR' i) (xR i) := by
            intro xR
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun aR _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun aR' _ => ?_
            rw [star_mul', star_prod, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
          simp_rw [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun aR _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun aR' _ => (Finset.mul_sum ..).symm
      _ = ∑ aR, (star (cR aR) * cR aR) *
            ∏ i : {i : I // side i = false}, (lam i.1 (aR i) : ℂ) := by
          refine Finset.sum_congr rfl fun aR _ => ?_
          have hinner : ∀ aR' : RightCfg dout side,
              (∑ xR : RightCfg din side, ∏ i : {i : I // side i = false},
                star (w i.1 (aR i) (xR i)) * w i.1 (aR' i) (xR i)) =
              if aR = aR' then ∏ i : {i : I // side i = false}, (lam i.1 (aR i) : ℂ) else 0 := by
            intro aR'
            rw [← Fintype.prod_sum (fun (i : {i : I // side i = false}) (xi : Fin (din i.1)) =>
              star (w i.1 (aR i) xi) * w i.1 (aR' i) xi)]
            simp_rw [hw_orth]
            by_cases heq : aR = aR'
            · subst heq; simp
            · rw [if_neg heq]
              have hex : ∃ i : {i : I // side i = false}, aR i ≠ aR' i := by
                by_contra hall; push Not at hall; exact heq (funext hall)
              rcases hex with ⟨i₀, hi₀⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
          simp_rw [hinner]
          rw [Finset.sum_eq_single aR]
          · simp
          · intro aR' _ hne; rw [if_neg (Ne.symm hne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ aR) h
      _ = (S_R : ℂ) := by
          dsimp only [S_R]; push_cast
          refine Finset.sum_congr rfl fun aR _ => ?_
          by_cases hβ0 : βt aR = 0
          · simp [cR, hβ0]
          · have hprod_pos : (0 : ℝ) < ∏ i : {i : I // side i = false}, lam i.1 (aR i) :=
              Finset.prod_pos fun i _ => hlam_pos_R aR hβ0 i
            have hprod_ne : (∏ i : {i : I // side i = false}, (lam i.1 (aR i) : ℂ)) ≠ 0 := by
              rw [← Complex.ofReal_prod]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hprod_pos)
            dsimp only [cR]
            rw [star_div₀, star_prod]
            have hst : ∀ i : {i : I // side i = false}, star ((lam i.1 (aR i) : ℂ)) = (lam i.1 (aR i) : ℂ) :=
              fun i => Complex.conj_ofReal _
            simp_rw [hst]
            have hsq : star (βt aR) * βt aR = ((‖βt aR‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq _
            rw [div_mul_div_comm, hsq]
            push_cast
            field_simp [hprod_ne]
  have huv_inner :
      ∑ x : Cfg din,
        star (u (splitCfg din side x).1) * star (v (splitCfg din side x).2) * φ x =
        θ * ((S_L * S_R : ℝ) : ℂ) := by
    have hexp : ∀ x : Cfg din,
        star (u (splitCfg din side x).1) * star (v (splitCfg din side x).2) * φ x =
        ∑ aL : LeftCfg dout side, ∑ aR : RightCfg dout side,
          (star (cL aL) * star (cR aR)) *
            ((∏ i : I, star (w i ((splitCfg dout side).symm (aL, aR) i) (x i))) * φ x) := by
      intro x
      dsimp only [u, v]
      rw [star_sum, star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun aL _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun aR _ => ?_
      have hps := prod_split_side side
        (fun i : I => star (w i ((splitCfg dout side).symm (aL, aR) i) (x i)))
      have hL : (∏ i : {i : I // side i = true},
          star (w i.1 ((splitCfg dout side).symm (aL, aR) i.1) (x i.1))) =
          ∏ i : {i : I // side i = true}, star (w i.1 (aL i) ((splitCfg din side x).1 i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [splitCfg_symm_of_true _ _ _ _ i.2]; rfl
      have hR : (∏ i : {i : I // side i = false},
          star (w i.1 ((splitCfg dout side).symm (aL, aR) i.1) (x i.1))) =
          ∏ i : {i : I // side i = false}, star (w i.1 (aR i) ((splitCfg din side x).2 i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [splitCfg_symm_of_false _ _ _ _ i.2]; rfl
      rw [hps, hL, hR, star_mul', star_mul', star_prod, star_prod]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ aL : LeftCfg dout side,
        (∑ x : Cfg din, ∑ aR : RightCfg dout side,
          (star (cL aL) * star (cR aR)) *
            ((∏ i : I, star (w i ((splitCfg dout side).symm (aL, aR) i) (x i))) * φ x)) =
        ∑ aR : RightCfg dout side,
          (star (cL aL) * star (cR aR)) * (θ * (αt aL * βt aR)) := by
      intro aL
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun aR _ => ?_
      rw [← Finset.mul_sum, ← hψt_eq ((splitCfg dout side).symm (aL, aR))]
      dsimp only [ψt]; rw [Equiv.apply_symm_apply]
    simp_rw [hswap]
    have hfactor :
        (∑ aL : LeftCfg dout side, ∑ aR : RightCfg dout side,
          (star (cL aL) * star (cR aR)) * (θ * (αt aL * βt aR))) =
        θ * ((∑ aL : LeftCfg dout side, star (cL aL) * αt aL) *
             (∑ aR : RightCfg dout side, star (cR aR) * βt aR)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun aL _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun aR _ => by ring
    rw [hfactor]
    have hSL_eq : ∑ aL : LeftCfg dout side, star (cL aL) * αt aL = (S_L : ℂ) := by
      dsimp only [S_L, cL]; push_cast
      refine Finset.sum_congr rfl fun aL _ => ?_
      rw [star_div₀, star_prod]
      have hst : ∀ i : {i : I // side i = true}, star ((lam i.1 (aL i) : ℂ)) = (lam i.1 (aL i) : ℂ) :=
        fun i => Complex.conj_ofReal _
      simp_rw [hst]
      rw [div_mul_eq_mul_div, star_mul_self_eq_norm_sq]
      push_cast; rfl
    have hSR_eq : ∑ aR : RightCfg dout side, star (cR aR) * βt aR = (S_R : ℂ) := by
      dsimp only [S_R, cR]; push_cast
      refine Finset.sum_congr rfl fun aR _ => ?_
      rw [star_div₀, star_prod]
      have hst : ∀ i : {i : I // side i = false}, star ((lam i.1 (aR i) : ℂ)) = (lam i.1 (aR i) : ℂ) :=
        fun i => Complex.conj_ofReal _
      simp_rw [hst]
      rw [div_mul_eq_mul_div, star_mul_self_eq_norm_sq]
      push_cast; rfl
    rw [hSL_eq, hSR_eq]; push_cast; rfl
  let S_tot : ℝ := ∑ a : Cfg dout, ‖ψt a‖ ^ 2 / ∏ i : I, lam i (a i)
  have hStot_eq : S_tot = S_L * S_R := by
    dsimp only [S_tot, S_L, S_R]
    rw [← Equiv.sum_comp (splitCfg dout side).symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, ψt, norm_mul, mul_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun aL _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun aR _ => ?_
    have hps := prod_split_side side (fun i : I => lam i ((splitCfg dout side).symm (aL, aR) i))
    have hL : (∏ i : {i : I // side i = true}, lam i.1 ((splitCfg dout side).symm (aL, aR) i.1)) =
        ∏ i : {i : I // side i = true}, lam i.1 (aL i) :=
      Finset.prod_congr rfl fun i _ => by rw [splitCfg_symm_of_true _ _ _ _ i.2]
    have hR : (∏ i : {i : I // side i = false}, lam i.1 ((splitCfg dout side).symm (aL, aR) i.1)) =
        ∏ i : {i : I // side i = false}, lam i.1 (aR i) :=
      Finset.prod_congr rfl fun i _ => by rw [splitCfg_symm_of_false _ _ _ _ i.2]
    rw [hps, hL, hR, mul_div_mul_comm]
  have hStot_pos : 0 < S_tot := by
    rcases hex_αt with ⟨aL, hαne⟩; rcases hex_βt with ⟨aR, hβne⟩
    let a₀ : Cfg dout := (splitCfg dout side).symm (aL, aR)
    have hψ0 : ψt a₀ ≠ 0 := by
      dsimp only [ψt, a₀]; rw [Equiv.apply_symm_apply]; exact mul_ne_zero hαne hβne
    have hterm_pos : 0 < ‖ψt a₀‖ ^ 2 / ∏ i : I, lam i (a₀ i) :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hψ0))
        (Finset.prod_pos fun i _ => hlam_pos_of_ψt_ne a₀ hψ0 i)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun a => ‖ψt a‖ ^ 2 / ∏ i : I, lam i (a i))
        (fun a _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => hlam_nn i (a i)))
        (Finset.mem_univ a₀))
  have hmain_schmidt : pK * D * S_tot ≤ 1 := by
    have hbd := hφ u v
    rw [huv_inner, hu_norm, hv_norm, norm_mul, mul_pow, ← hpK, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ← hStot_eq, mul_assoc, ← hStot_eq] at hbd
    have hbd' : (pK * S_tot) * S_tot ≤ D⁻¹ * S_tot := by linarith
    have h1 : pK * S_tot ≤ D⁻¹ := le_of_mul_le_mul_right hbd' hStot_pos
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hD)
    rw [inv_mul_cancel₀ (ne_of_gt hD)] at h2
    linarith
  -- Marginal bounds on `P(c) := ‖ψt c‖²` via Parseval on `I \ {i}`:
  have hmarg_le : ∀ (i : I) (a : Fin (dout i)),
      (∑ y' : (∀ j : {j : I // j ≠ i}, Fin (dout j.1)),
        ‖ψt ((splitSite dout i).symm (a, y'))‖ ^ 2) ≤ (r i)⁻¹ := by
    intro i a
    let ea : Fin (dout i) → ℂ := fun b => (U i : Matrix _ _ ℂ) b a
    have hea_norm : ∑ b : Fin (dout i), ‖ea b‖ ^ 2 = 1 := by
      have h := unitary_col_inner (U i) a a
      simp only [↓reduceIte] at h
      have hre := congr_arg Complex.re h
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [ea]
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    let f_proj : (∀ j : {j : I // j ≠ i}, Fin (dout j.1)) → ℂ := fun y' =>
      ∑ b : Fin (dout i), star (ea b) *
        (α (splitCfg dout side ((splitSite dout i).symm (b, y'))).1 *
         β (splitCfg dout side ((splitSite dout i).symm (b, y'))).2)
    have hparseval_rest := product_unitary_parseval (fun j : {j : I // j ≠ i} => U j.1) f_proj
    have hmatch_ψt : ∀ a' : (∀ j : {j : I // j ≠ i}, Fin (dout j.1)),
        (∑ y' : (∀ j : {j : I // j ≠ i}, Fin (dout j.1)),
          (∏ j : {j : I // j ≠ i}, star ((U j.1 : Matrix _ _ ℂ) (y' j) (a' j))) * f_proj y') =
        ψt ((splitSite dout i).symm (a, a')) := by
      intro a'
      rw [hψ_rot ((splitSite dout i).symm (a, a')), ← Equiv.sum_comp (splitSite dout i).symm,
          Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      dsimp only [f_proj, ea]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hprod_split :
          (∏ k : I, star ((U k : Matrix _ _ ℂ)
            ((splitSite dout i).symm (b, y') k) ((splitSite dout i).symm (a, a') k))) =
          star ((U i : Matrix _ _ ℂ) b a) *
            ∏ j : {j : I // j ≠ i}, star ((U j.1 : Matrix _ _ ℂ) (y' j) (a' j)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp [splitSite]
        · refine (Finset.prod_nbij (fun j : {j : I // j ≠ i} => j.1)
            (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
            (fun j₁ _ j₂ _ h => Subtype.ext h)
            (fun k hk => ⟨⟨k, (Finset.mem_erase.mp (Finset.mem_coe.mp hk)).1⟩,
              Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
            (fun j _ => by simp [splitSite, j.2])).symm
      rw [hprod_split]; ring
    simp_rw [hmatch_ψt] at hparseval_rest
    rw [hparseval_rest]
    exact hmar i ea hea_norm
  -- Invoke modular weighted AM-GM lemma!
  have hamgm := weighted_amgm_marginal_prod_le
    (fun c => ‖ψt c‖ ^ 2) (fun _ => sq_nonneg _) hψt_norm
    lam hlam_nn (fun i => krausFrobSq (K i)) hlam_tr
    (fun c hc => hlam_pos_of_ψt_ne c (norm_pos_iff.mp (by nlinarith [norm_nonneg (ψt c)])))
    r hr hmarg_le
  have h1 : pK * D * (∏ i : I, r i) ≤ pK * D * (S_tot * ∏ i : I, krausFrobSq (K i)) :=
    mul_le_mul_of_nonneg_left hamgm (mul_nonneg (le_of_lt hpK_pos) (le_of_lt hD))
  have h2 : (pK * D * S_tot) * (∏ i : I, krausFrobSq (K i)) ≤
      1 * (∏ i : I, krausFrobSq (K i)) :=
    mul_le_mul_of_nonneg_right hmain_schmidt
      (Finset.prod_nonneg fun i _ => krausFrobSq_nonneg (K i))
  calc pK * D * (∏ i : I, r i)
      ≤ pK * D * (S_tot * ∏ i : I, krausFrobSq (K i)) := h1
    _ = (pK * D * S_tot) * (∏ i : I, krausFrobSq (K i)) := by ring
    _ ≤ 1 * (∏ i : I, krausFrobSq (K i)) := h2
    _ = ∏ i : I, krausFrobSq (K i) := one_mul _

/-- **Full Separable / LOCC Exact Postselection Converse (Theorem D.1 — General Form)**:
For ANY trace-nonincreasing separable quantum operation `{K s : s ∈ Fin S}` transforming a unit
state `φ` (with bipartite Schmidt bound `D⁻¹`, i.e., `s² ≤ D⁻¹`) exactly into a pure product state
`ψ = α ⊗ β` (with local marginal spectral bounds `ρ_i(ψ) ⪯ r_i⁻¹ I`) on a subset of successful
branches `succ ⊆ Fin S` with branch probabilities `p s = ‖θ s‖²`:
$$p_{\mathrm{succ}} = \sum_{s \in \mathrm{succ}} p_s \le \min\!\left(1,\ \frac{\prod_{i \in I} d_{\mathrm{in}}(i)}{D \prod_{i \in I} r_i}\right).$$ -/
theorem separable_postselection_prob_le {din dout : I → ℕ} (side : I → Bool)
    (φ : Cfg din → ℂ) (hφ_norm : ∑ x : Cfg din, ‖φ x‖ ^ 2 = 1)
    {D : ℝ} (hD : 0 < D) (hφ : BipartiteSchmidtBound side φ D)
    (α : LeftCfg dout side → ℂ) (β : RightCfg dout side → ℂ)
    (hα : ∑ a : LeftCfg dout side, ‖α a‖ ^ 2 = 1)
    (hβ : ∑ b : RightCfg dout side, ‖β b‖ ^ 2 = 1)
    (r : I → ℝ) (hr : ∀ i : I, 0 < r i)
    (hmar : MarginalSpecBound (fun y => α (splitCfg dout side y).1 * β (splitCfg dout side y).2) r)
    {S : ℕ} (K : Fin S → ∀ i : I, Matrix (Fin (dout i)) (Fin (din i)) ℂ)
    (hsep : IsSeparableOp K)
    (succ : Finset (Fin S)) (θ : Fin S → ℂ) (p : Fin S → ℝ)
    (hp : ∀ s ∈ succ, p s = ‖θ s‖ ^ 2)
    (hsucc : ∀ s ∈ succ, ∀ y : Cfg dout,
      applyProdKraus (K s) φ y = θ s * (α (splitCfg dout side y).1 * β (splitCfg dout side y).2)) :
    (∑ s ∈ succ, p s) ≤ min 1 (((∏ i : I, din i : ℕ) : ℝ) / (D * ∏ i : I, r i)) := by
  have hψ_norm : ∑ y : Cfg dout,
      ‖α (splitCfg dout side y).1 * β (splitCfg dout side y).2‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp (splitCfg dout side).symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, norm_mul, mul_pow]
    simp_rw [← Finset.mul_sum, hβ, mul_one]
    exact hα
  have hle1 : ∑ s ∈ succ, p s ≤ 1 := by
    have h1 := hsep φ
    rw [hφ_norm] at h1
    have hsub : ∑ s ∈ succ, ∑ y : Cfg dout, ‖applyProdKraus (K s) φ y‖ ^ 2 ≤
        ∑ s : Fin S, ∑ y : Cfg dout, ‖applyProdKraus (K s) φ y‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun s => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heval : ∑ s ∈ succ, ∑ y : Cfg dout, ‖applyProdKraus (K s) φ y‖ ^ 2 = ∑ s ∈ succ, p s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hterm : ∀ y : Cfg dout, ‖applyProdKraus (K s) φ y‖ ^ 2 =
          ‖θ s‖ ^ 2 * ‖α (splitCfg dout side y).1 * β (splitCfg dout side y).2‖ ^ 2 := fun y => by
        rw [hsucc s hs y, norm_mul, mul_pow]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hψ_norm, mul_one, ← hp s hs]
    linarith
  have hsum_br : (∑ s ∈ succ, p s) * (D * ∏ i : I, r i) ≤ ((∏ i : I, din i : ℕ) : ℝ) := by
    calc (∑ s ∈ succ, p s) * (D * ∏ i : I, r i)
        = ∑ s ∈ succ, p s * D * (∏ i : I, r i) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ∑ s ∈ succ, ∏ i : I, krausFrobSq (K s i) :=
          Finset.sum_le_sum fun s hs =>
            single_branch_separable_prob_le side φ hD hφ α β hα hβ r hr hmar (K s)
              (θ s) (p s) (hp s hs) (hsucc s hs)
      _ ≤ ∑ s : Fin S, ∏ i : I, krausFrobSq (K s i) :=
          Finset.sum_le_univ_sum_of_nonneg fun s =>
            Finset.prod_nonneg fun i _ => krausFrobSq_nonneg (K s i)
      _ ≤ ((∏ i : I, din i : ℕ) : ℝ) := separableOp_frob_sum_le K hsep
  have hden_pos : 0 < D * ∏ i : I, r i := mul_pos hD (Finset.prod_pos fun i _ => hr i)
  exact le_min hle1 ((le_div_iff₀ hden_pos).mpr hsum_br)

/-- **Maximally Entangled Specialization (Theorem D.1)**:
When `φ = maxEntangledState side e` has equal bipartition dimension `D = |Left| = |Right|`,
`∏_i din i = D²`, giving:
$$p_{\mathrm{succ}} \le \min\!\left(1,\ \frac{D}{\prod_{i \in I} r_i}\right).$$ -/
theorem maxEntangled_separable_postselection_prob_le {din dout : I → ℕ} (side : I → Bool)
    (e : LeftCfg din side ≃ RightCfg din side)
    (hD : 0 < Fintype.card (LeftCfg din side))
    (α : LeftCfg dout side → ℂ) (β : RightCfg dout side → ℂ)
    (hα : ∑ a : LeftCfg dout side, ‖α a‖ ^ 2 = 1)
    (hβ : ∑ b : RightCfg dout side, ‖β b‖ ^ 2 = 1)
    (r : I → ℝ) (hr : ∀ i : I, 0 < r i)
    (hmar : MarginalSpecBound (fun y => α (splitCfg dout side y).1 * β (splitCfg dout side y).2) r)
    {S : ℕ} (K : Fin S → ∀ i : I, Matrix (Fin (dout i)) (Fin (din i)) ℂ)
    (hsep : IsSeparableOp K)
    (succ : Finset (Fin S)) (θ : Fin S → ℂ) (p : Fin S → ℝ)
    (hp : ∀ s ∈ succ, p s = ‖θ s‖ ^ 2)
    (hsucc : ∀ s ∈ succ, ∀ y : Cfg dout,
      applyProdKraus (K s) (maxEntangledState side e) y =
        θ s * (α (splitCfg dout side y).1 * β (splitCfg dout side y).2)) :
    (∑ s ∈ succ, p s) ≤ min 1 ((Fintype.card (LeftCfg din side) : ℝ) / (∏ i : I, r i)) := by
  have hDpos : (0 : ℝ) < (Fintype.card (LeftCfg din side) : ℝ) := by exact_mod_cast hD
  have hcard_sq : ((∏ i : I, din i : ℕ) : ℝ) =
      (Fintype.card (LeftCfg din side) : ℝ) * (Fintype.card (LeftCfg din side) : ℝ) := by
    have hnat : (∏ i : I, din i) =
        Fintype.card (LeftCfg din side) * Fintype.card (LeftCfg din side) := by
      calc (∏ i : I, din i)
          = ∏ i : I, Fintype.card (Fin (din i)) :=
            Finset.prod_congr rfl fun i _ => (Fintype.card_fin (din i)).symm
        _ = Fintype.card (Cfg din) := (Fintype.card_pi).symm
        _ = Fintype.card (LeftCfg din side × RightCfg din side) :=
            Fintype.card_congr (splitCfg din side)
        _ = Fintype.card (LeftCfg din side) * Fintype.card (RightCfg din side) :=
            Fintype.card_prod _ _
        _ = Fintype.card (LeftCfg din side) * Fintype.card (LeftCfg din side) := by
            rw [Fintype.card_congr e.symm]
    exact_mod_cast hnat
  have hmain := separable_postselection_prob_le side (maxEntangledState side e)
    (maxEntangledState_norm_sq side e hD) hDpos (maxEntangledState_schmidt_bound side e)
    α β hα hβ r hr hmar K hsep succ θ p hp hsucc
  have hsimp : ((∏ i : I, din i : ℕ) : ℝ) / ((Fintype.card (LeftCfg din side) : ℝ) * ∏ i : I, r i) =
      (Fintype.card (LeftCfg din side) : ℝ) / (∏ i : I, r i) := by
    rw [hcard_sq]
    have hr_ne : (∏ i : I, r i) ≠ 0 := ne_of_gt (Finset.prod_pos fun i _ => hr i)
    field_simp [ne_of_gt hDpos, hr_ne]
  rwa [hsimp] at hmain

end MainTheorem

/-! ### 4. Application to Explicit 6-Edge `K_{2,3}(d)` Network State -/

section K23Application

/-- Bipartition of `Fin 5` separating the 2 centers `{0, 1}` (`true`) from the 3 leaves `{2, 3, 4}` (`false`). -/
def k23Side : Fin 5 → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => false

/-- Local input dimensions of the 6-wire `K_{2,3}(d)` network state:
centers `{0, 1}` hold 3 qudits (`d³`); leaves `{2, 3, 4}` hold 2 qudits (`d²`). -/
def k23InDims (d : ℕ) : Fin 5 → ℕ
  | 0 => d ^ 3
  | 1 => d ^ 3
  | 2 => d ^ 2
  | 3 => d ^ 2
  | 4 => d ^ 2

/-- Explicit unpack `Fin (d ^ 2) ≃ Fin d × Fin d` (2 qudits at each leaf). -/
def finSqEquiv (d : ℕ) : Fin (d ^ 2) ≃ Fin d × Fin d :=
  (finCongr (show d ^ 2 = d * d by ring)).trans finProdFinEquiv.symm

/-- Explicit unpack `Fin (d ^ 3) ≃ Fin d × Fin d × Fin d` (3 qudits at each center). -/
def finCubeEquiv (d : ℕ) : Fin (d ^ 3) ≃ Fin d × Fin d × Fin d :=
  (finCongr (show d ^ 3 = d * (d * d) by ring)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm))

/-- Cardinality of the center-side Hilbert space of `K_{2,3}(d)` is `d⁶`. -/
theorem k23_left_card (d : ℕ) :
    Fintype.card (LeftCfg (k23InDims d) k23Side) = d ^ 6 := by
  let eL : LeftCfg (k23InDims d) k23Side ≃ Fin (d ^ 3) × Fin (d ^ 3) :=
    { toFun := fun x => (x ⟨0, rfl⟩, x ⟨1, rfl⟩)
      invFun := fun p i =>
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide)
        | ⟨4, h⟩ => absurd h (by decide)
      left_inv := fun x => by
        funext i; rcases i with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd hi (by decide)
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr eL, Fintype.card_prod]
  simp only [Fintype.card_fin]
  ring

/-- **Explicit 6-Edge Wiring Bijection for `K_{2,3}(d)`**:
Pairs the 3 qudits `(e₀₂, e₀₃, e₀₄)` at center `0` and `(e₁₂, e₁₃, e₁₄)` at center `1` directly
with the 2 qudits `(e₀₂, e₁₂)` at leaf `2`, `(e₀₃, e₁₃)` at leaf `3`, and `(e₀₄, e₁₄)` at leaf `4`!
Thus `k23State d` is literally the exact normalized 6-edge maximally-entangled network state
`|E_{02}(d)⟩ ⊗ |E_{03}(d)⟩ ⊗ |E_{04}(d)⟩ ⊗ |E_{12}(d)⟩ ⊗ |E_{13}(d)⟩ ⊗ |E_{14}(d)⟩`. -/
def k23WireEquiv (d : ℕ) :
    LeftCfg (k23InDims d) k23Side ≃ RightCfg (k23InDims d) k23Side where
  toFun xL j :=
    let p0 := finCubeEquiv d (xL ⟨0, rfl⟩)
    let p1 := finCubeEquiv d (xL ⟨1, rfl⟩)
    match j with
    | ⟨0, h⟩ => absurd h (by decide)
    | ⟨1, h⟩ => absurd h (by decide)
    | ⟨2, _⟩ => (finSqEquiv d).symm (p0.1, p1.1)
    | ⟨3, _⟩ => (finSqEquiv d).symm (p0.2.1, p1.2.1)
    | ⟨4, _⟩ => (finSqEquiv d).symm (p0.2.2, p1.2.2)
  invFun xR i :=
    let q2 := finSqEquiv d (xR ⟨2, rfl⟩)
    let q3 := finSqEquiv d (xR ⟨3, rfl⟩)
    let q4 := finSqEquiv d (xR ⟨4, rfl⟩)
    match i with
    | ⟨0, _⟩ => (finCubeEquiv d).symm (q2.1, q3.1, q4.1)
    | ⟨1, _⟩ => (finCubeEquiv d).symm (q2.2, q3.2, q4.2)
    | ⟨2, h⟩ => absurd h (by decide)
    | ⟨3, h⟩ => absurd h (by decide)
    | ⟨4, h⟩ => absurd h (by decide)
  left_inv xL := by
    funext i; rcases i with ⟨i, hi⟩
    fin_cases i
    · change (finCubeEquiv d).symm ((finSqEquiv d ((finSqEquiv d).symm _)).1,
        (finSqEquiv d ((finSqEquiv d).symm _)).1, (finSqEquiv d ((finSqEquiv d).symm _)).1) = xL ⟨0, rfl⟩
      simp only [Equiv.apply_symm_apply]
      exact (finCubeEquiv d).symm_apply_apply (xL ⟨0, rfl⟩)
    · change (finCubeEquiv d).symm ((finSqEquiv d ((finSqEquiv d).symm _)).2,
        (finSqEquiv d ((finSqEquiv d).symm _)).2, (finSqEquiv d ((finSqEquiv d).symm _)).2) = xL ⟨1, rfl⟩
      simp only [Equiv.apply_symm_apply]
      exact (finCubeEquiv d).symm_apply_apply (xL ⟨1, rfl⟩)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  right_inv xR := by
    funext j; rcases j with ⟨j, hj⟩
    fin_cases j
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · change (finSqEquiv d).symm ((finCubeEquiv d ((finCubeEquiv d).symm _)).1,
        (finCubeEquiv d ((finCubeEquiv d).symm _)).1) = xR ⟨2, rfl⟩
      simp only [Equiv.apply_symm_apply]
      exact (finSqEquiv d).symm_apply_apply (xR ⟨2, rfl⟩)
    · change (finSqEquiv d).symm ((finCubeEquiv d ((finCubeEquiv d).symm _)).2.1,
        (finCubeEquiv d ((finCubeEquiv d).symm _)).2.1) = xR ⟨3, rfl⟩
      simp only [Equiv.apply_symm_apply]
      exact (finSqEquiv d).symm_apply_apply (xR ⟨3, rfl⟩)
    · change (finSqEquiv d).symm ((finCubeEquiv d ((finCubeEquiv d).symm _)).2.2,
        (finCubeEquiv d ((finCubeEquiv d).symm _)).2.2) = xR ⟨4, rfl⟩
      simp only [Equiv.apply_symm_apply]
      exact (finSqEquiv d).symm_apply_apply (xR ⟨4, rfl⟩)

/-- Normalized explicit 6-edge `K_{2,3}(d)` network state (maximally entangled of Schmidt rank
`d⁶` across centers `{0,1}` vs leaves `{2,3,4}`). -/
noncomputable def k23State (d : ℕ) : Cfg (k23InDims d) → ℂ :=
  maxEntangledState k23Side (k23WireEquiv d)

/-! #### 4A. Target `K_2(a) ∪ K_3(b) = E_{01}(a) ⊗ E_{23}(b) ⊗ E_{24}(b) ⊗ E_{34}(b)` -/

/-- Local output dimensions of `K_2(a) ∪ K_3(b)`:
centers `{0, 1}` hold `a`; leaves `{2, 3, 4}` hold `b²` (two `b`-level Bell halves each). -/
def k2k3OutDims (a b : ℕ) : Fin 5 → ℕ
  | 0 => a
  | 1 => a
  | 2 => b * b
  | 3 => b * b
  | 4 => b * b

private lemma k23_right_ne_0 (r : {i : Fin 5 // k23Side i = false}) : r.1 ≠ 0 := by
  rcases r with ⟨r, hr⟩; fin_cases r <;> simp [k23Side] at hr ⊢

private lemma k23_right_ne_1 (r : {i : Fin 5 // k23Side i = false}) : r.1 ≠ 1 := by
  rcases r with ⟨r, hr⟩; fin_cases r <;> simp [k23Side] at hr ⊢

private lemma k23_left_ne_2 (l : {i : Fin 5 // k23Side i = true}) : l.1 ≠ 2 := by
  rcases l with ⟨l, hl⟩; fin_cases l <;> simp [k23Side] at hl ⊢

private lemma k23_left_ne_3 (l : {i : Fin 5 // k23Side i = true}) : l.1 ≠ 3 := by
  rcases l with ⟨l, hl⟩; fin_cases l <;> simp [k23Side] at hl ⊢

private lemma k23_left_ne_4 (l : {i : Fin 5 // k23Side i = true}) : l.1 ≠ 4 := by
  rcases l with ⟨l, hl⟩; fin_cases l <;> simp [k23Side] at hl ⊢

/-- Center-side factor `|E_{01}(a)⟩ = a^{-1/2} ∑_{x < a} |x, x⟩`. -/
noncomputable def epr01Left (a b : ℕ) : LeftCfg (k2k3OutDims a b) k23Side → ℂ :=
  fun xL => if (xL ⟨0, rfl⟩).val = (xL ⟨1, rfl⟩).val then ((Real.sqrt (a : ℝ))⁻¹ : ℂ) else 0

/-- Leaf-side factor `|K_3(b)⟩ = |E_{23}(b)⟩ ⊗ |E_{24}(b)⟩ ⊗ |E_{34}(b)⟩`:
site 2 holds `(e23, e24)`, site 3 holds `(e23, e34)`, site 4 holds `(e24, e34)`. -/
noncomputable def k3Right (a b : ℕ) : RightCfg (k2k3OutDims a b) k23Side → ℂ :=
  fun xR =>
    let p2 := finProdFinEquiv.symm (xR ⟨2, rfl⟩ : Fin (b * b))
    let p3 := finProdFinEquiv.symm (xR ⟨3, rfl⟩ : Fin (b * b))
    let p4 := finProdFinEquiv.symm (xR ⟨4, rfl⟩ : Fin (b * b))
    if p2.1 = p3.1 ∧ p2.2 = p4.1 ∧ p3.2 = p4.2
    then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ)
    else 0

/-- Full product target state `|E_{01}(a)⟩ ⊗ |K_3(b)⟩`. -/
noncomputable def k2k3State (a b : ℕ) : Cfg (k2k3OutDims a b) → ℂ :=
  fun y => epr01Left a b (splitCfg (k2k3OutDims a b) k23Side y).1 *
           k3Right a b (splitCfg (k2k3OutDims a b) k23Side y).2

theorem epr01Left_norm_sq {a b : ℕ} (ha : 0 < a) :
    ∑ xL : LeftCfg (k2k3OutDims a b) k23Side, ‖epr01Left a b xL‖ ^ 2 = 1 := by
  let eL : LeftCfg (k2k3OutDims a b) k23Side ≃ Fin a × Fin a :=
    { toFun := fun x => (x ⟨0, rfl⟩, x ⟨1, rfl⟩)
      invFun := fun p i =>
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide)
        | ⟨4, h⟩ => absurd h (by decide)
      left_inv := fun x => by
        funext i; rcases i with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd hi (by decide)
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp eL.symm, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin a,
      (∑ v : Fin a, ‖epr01Left a b (eL.symm (u, v))‖ ^ 2) = (a : ℝ)⁻¹ := by
    intro u
    rw [Finset.sum_eq_single u]
    · change ‖if u.val = u.val then ((Real.sqrt (a : ℝ))⁻¹ : ℂ) else 0‖ ^ 2 = (a : ℝ)⁻¹
      rw [if_pos rfl]
      exact norm_inv_sqrt_real_sq (Nat.cast_nonneg _)
    · intro v _ hvu
      change ‖if u.val = v.val then ((Real.sqrt (a : ℝ))⁻¹ : ℂ) else 0‖ ^ 2 = 0
      rw [if_neg (fun h => hvu (Fin.ext h).symm)]; simp
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (ne_of_gt (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ)))

theorem k3Right_norm_sq {a b : ℕ} (hb : 0 < b) :
    ∑ xR : RightCfg (k2k3OutDims a b) k23Side, ‖k3Right a b xR‖ ^ 2 = 1 := by
  let eR : RightCfg (k2k3OutDims a b) k23Side ≃ (Fin b × Fin b) × (Fin b × Fin b) × (Fin b × Fin b) :=
    { toFun := fun x => (finProdFinEquiv.symm (x ⟨2, rfl⟩),
                         finProdFinEquiv.symm (x ⟨3, rfl⟩),
                         finProdFinEquiv.symm (x ⟨4, rfl⟩))
      invFun := fun p i =>
        match i with
        | ⟨0, h⟩ => absurd h (by decide)
        | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, _⟩ => finProdFinEquiv p.1
        | ⟨3, _⟩ => finProdFinEquiv p.2.1
        | ⟨4, _⟩ => finProdFinEquiv p.2.2
      left_inv := fun x => by
        funext i; rcases i with ⟨i, hi⟩
        fin_cases i <;> first | (dsimp only; exact finProdFinEquiv.apply_symm_apply _) | exact absurd hi (by decide)
      right_inv := fun ⟨p2, p3, p4⟩ => by
        refine Prod.ext (finProdFinEquiv.symm_apply_apply p2)
          (Prod.ext (finProdFinEquiv.symm_apply_apply p3) (finProdFinEquiv.symm_apply_apply p4)) }
  rw [← Equiv.sum_comp eR.symm]
  simp only [Fintype.sum_prod_type]
  have heval : ∀ (u2 v2 u3 v3 u4 v4 : Fin b),
      ‖k3Right a b (eR.symm ((u2, v2), (u3, v3), (u4, v4)))‖ ^ 2 =
        if u2 = u3 ∧ v2 = u4 ∧ v3 = v4 then ((b : ℝ) ^ 3)⁻¹ else 0 := by
    intro u2 v2 u3 v3 u4 v4
    have hval : k3Right a b (eR.symm ((u2, v2), (u3, v3), (u4, v4))) =
        if u2 = u3 ∧ v2 = u4 ∧ v3 = v4 then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0 := by
      unfold k3Right
      change (if (finProdFinEquiv.symm (finProdFinEquiv (u2, v2))).1 =
                 (finProdFinEquiv.symm (finProdFinEquiv (u3, v3))).1 ∧
                 (finProdFinEquiv.symm (finProdFinEquiv (u2, v2))).2 =
                 (finProdFinEquiv.symm (finProdFinEquiv (u4, v4))).1 ∧
                 (finProdFinEquiv.symm (finProdFinEquiv (u3, v3))).2 =
                 (finProdFinEquiv.symm (finProdFinEquiv (u4, v4))).2
              then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0) = _
      rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply,
          finProdFinEquiv.symm_apply_apply]
    rw [hval]
    split_ifs
    · exact norm_inv_sqrt_real_sq (by positivity)
    · simp
  simp_rw [heval]
  have h1 : ∀ (u2 v2 v3 : Fin b),
      (∑ u3 : Fin b, ∑ u4 : Fin b, ∑ v4 : Fin b,
        if u2 = u3 ∧ v2 = u4 ∧ v3 = v4 then ((b : ℝ) ^ 3)⁻¹ else 0) = ((b : ℝ) ^ 3)⁻¹ := by
    intro u2 v2 v3
    rw [Finset.sum_eq_single u2]
    · rw [Finset.sum_eq_single v2]
      · rw [Finset.sum_eq_single v3]
        · simp
        · intro v4 _ hv; rw [if_neg (fun h => hv h.2.2.symm)]
        · intro h; exact absurd (Finset.mem_univ v3) h
      · intro u4 _ hu; exact Finset.sum_eq_zero fun v4 _ => if_neg (fun h => hu h.2.1.symm)
      · intro h; exact absurd (Finset.mem_univ v2) h
    · intro u3 _ hu
      exact Finset.sum_eq_zero fun u4 _ => Finset.sum_eq_zero fun v4 _ =>
        if_neg (fun h => hu h.1.symm)
    · intro h; exact absurd (Finset.mem_univ u2) h
  have hswap : ∀ u2 v2 : Fin b,
      (∑ u3 : Fin b, ∑ v3 : Fin b, ∑ u4 : Fin b, ∑ v4 : Fin b,
        if u2 = u3 ∧ v2 = u4 ∧ v3 = v4 then ((b : ℝ) ^ 3)⁻¹ else 0) =
      ∑ v3 : Fin b, ∑ u3 : Fin b, ∑ u4 : Fin b, ∑ v4 : Fin b,
        if u2 = u3 ∧ v2 = u4 ∧ v3 = v4 then ((b : ℝ) ^ 3)⁻¹ else 0 := fun _ _ => Finset.sum_comm
  simp_rw [hswap, h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb3 : (0 : ℝ) < (b : ℝ) ^ 3 := pow_pos (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ)) 3
  have hmul : (b : ℝ) * ((b : ℝ) * ((b : ℝ) * ((b : ℝ) ^ 3)⁻¹)) = (b : ℝ) ^ 3 * ((b : ℝ) ^ 3)⁻¹ := by
    ring
  rw [hmul, mul_inv_cancel₀ (ne_of_gt hb3)]

/-- Local marginal ranks of `|E_{01}(a)⟩ ⊗ |K_3(b)⟩`: `(a, a, b², b², b²)`. -/
def k2k3MargRanks (a b : ℕ) : Fin 5 → ℝ
  | 0 => (a : ℝ)
  | 1 => (a : ℝ)
  | 2 => ((b : ℝ) ^ 2)
  | 3 => ((b : ℝ) ^ 2)
  | 4 => ((b : ℝ) ^ 2)

private lemma k2k3_marg_0 {a b : ℕ} (hb : 0 < b) (w : Fin (k2k3OutDims a b 0) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 0}, Fin (k2k3OutDims a b j.1)),
      ‖∑ c : Fin (k2k3OutDims a b 0), star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 0).symm (c, y'))‖ ^ 2
      ≤ (k2k3MargRanks a b 0)⁻¹ := by
  let e0 : (∀ j : {j : Fin 5 // j ≠ 0}, Fin (k2k3OutDims a b j.1)) ≃
      Fin (k2k3OutDims a b 0) × RightCfg (k2k3OutDims a b) k23Side :=
    { toFun := fun y' => (y' ⟨1, by decide⟩, fun r => y' ⟨r.1, k23_right_ne_0 r⟩)
      invFun := fun p j =>
        match j with
        | ⟨0, h⟩ => absurd rfl h
        | ⟨1, _⟩ => p.1
        | ⟨2, _⟩ => p.2 ⟨2, rfl⟩
        | ⟨3, _⟩ => p.2 ⟨3, rfl⟩
        | ⟨4, _⟩ => p.2 ⟨4, rfl⟩
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩; fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun ⟨u, xR⟩ => by
        refine Prod.ext rfl ?_
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl }
  rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
  have hinner : ∀ (u : Fin (k2k3OutDims a b 0)) (xR : RightCfg (k2k3OutDims a b) k23Side),
      (∑ c : Fin (k2k3OutDims a b 0), star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 0).symm (c, e0.symm (u, xR)))) =
      star (w u) * (((Real.sqrt (a : ℝ))⁻¹ : ℂ) * k3Right a b xR) := by
    intro u xR
    rw [Finset.sum_eq_single u]
    · have hR : (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 0).symm (u, e0.symm (u, xR)))).2 = xR := by
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl
      have hL : epr01Left a b (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 0).symm (u, e0.symm (u, xR)))).1 = ((Real.sqrt (a : ℝ))⁻¹ : ℂ) := by
        change (if u.val = u.val then ((Real.sqrt (a : ℝ))⁻¹ : ℂ) else 0) = _
        rw [if_pos rfl]
      unfold k2k3State; rw [hR, hL]
    · intro c _ hcu
      have hL : epr01Left a b (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 0).symm (c, e0.symm (u, xR)))).1 = 0 := by
        change (if c.val = u.val then ((Real.sqrt (a : ℝ))⁻¹ : ℂ) else 0) = 0
        rw [if_neg (fun h => hcu (Fin.ext h))]
      unfold k2k3State; rw [hL, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner, norm_mul, mul_pow, norm_star_eq, norm_inv_sqrt_real_sq (Nat.cast_nonneg _),
    ← Finset.mul_sum, k3Right_norm_sq hb, mul_one, ← Finset.sum_mul, hw, one_mul]
  exact le_refl _

private lemma k2k3_marg_1 {a b : ℕ} (hb : 0 < b) (w : Fin (k2k3OutDims a b 1) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 1}, Fin (k2k3OutDims a b j.1)),
      ‖∑ c : Fin (k2k3OutDims a b 1), star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 1).symm (c, y'))‖ ^ 2
      ≤ (k2k3MargRanks a b 1)⁻¹ := by
  let e1 : (∀ j : {j : Fin 5 // j ≠ 1}, Fin (k2k3OutDims a b j.1)) ≃
      Fin (k2k3OutDims a b 1) × RightCfg (k2k3OutDims a b) k23Side :=
    { toFun := fun y' => (y' ⟨0, by decide⟩, fun r => y' ⟨r.1, k23_right_ne_1 r⟩)
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1
        | ⟨1, h⟩ => absurd rfl h
        | ⟨2, _⟩ => p.2 ⟨2, rfl⟩
        | ⟨3, _⟩ => p.2 ⟨3, rfl⟩
        | ⟨4, _⟩ => p.2 ⟨4, rfl⟩
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩; fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun ⟨u, xR⟩ => by
        refine Prod.ext rfl ?_
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl }
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
  have hinner : ∀ (u : Fin (k2k3OutDims a b 1)) (xR : RightCfg (k2k3OutDims a b) k23Side),
      (∑ c : Fin (k2k3OutDims a b 1), star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 1).symm (c, e1.symm (u, xR)))) =
      star (w u) * (((Real.sqrt (a : ℝ))⁻¹ : ℂ) * k3Right a b xR) := by
    intro u xR
    rw [Finset.sum_eq_single u]
    · have hR : (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 1).symm (u, e1.symm (u, xR)))).2 = xR := by
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl
      have hL : epr01Left a b (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 1).symm (u, e1.symm (u, xR)))).1 = ((Real.sqrt (a : ℝ))⁻¹ : ℂ) := by
        change (if u.val = u.val then ((Real.sqrt (a : ℝ))⁻¹ : ℂ) else 0) = _
        rw [if_pos rfl]
      unfold k2k3State; rw [hR, hL]
    · intro c _ hcu
      have hL : epr01Left a b (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 1).symm (c, e1.symm (u, xR)))).1 = 0 := by
        change (if u.val = c.val then ((Real.sqrt (a : ℝ))⁻¹ : ℂ) else 0) = 0
        rw [if_neg (fun h => hcu (Fin.ext h).symm)]
      unfold k2k3State; rw [hL, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner, norm_mul, mul_pow, norm_star_eq, norm_inv_sqrt_real_sq (Nat.cast_nonneg _),
    ← Finset.mul_sum, k3Right_norm_sq hb, mul_one, ← Finset.sum_mul, hw, one_mul]
  exact le_refl _

private lemma k2k3_marg_2 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w : Fin (k2k3OutDims a b 2) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 2}, Fin (k2k3OutDims a b j.1)),
      ‖∑ c : Fin (k2k3OutDims a b 2), star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 2).symm (c, y'))‖ ^ 2
      ≤ (k2k3MargRanks a b 2)⁻¹ := by
  let e2 : (∀ j : {j : Fin 5 // j ≠ 2}, Fin (k2k3OutDims a b j.1)) ≃
      LeftCfg (k2k3OutDims a b) k23Side × (Fin b × Fin b) × (Fin b × Fin b) :=
    { toFun := fun y' =>
        (fun l => y' ⟨l.1, k23_left_ne_2 l⟩,
         finProdFinEquiv.symm (y' ⟨3, by decide⟩),
         finProdFinEquiv.symm (y' ⟨4, by decide⟩))
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1 ⟨0, rfl⟩
        | ⟨1, _⟩ => p.1 ⟨1, rfl⟩
        | ⟨2, h⟩ => absurd rfl h
        | ⟨3, _⟩ => finProdFinEquiv p.2.1
        | ⟨4, _⟩ => finProdFinEquiv p.2.2
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩
        fin_cases j <;> first | exact absurd rfl hj | rfl | (dsimp only; exact finProdFinEquiv.apply_symm_apply _)
      right_inv := fun ⟨xL, p3, p4⟩ => by
        refine Prod.ext ?_ (Prod.ext (finProdFinEquiv.symm_apply_apply p3) (finProdFinEquiv.symm_apply_apply p4))
        funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  let f2 : Fin b × Fin b ≃ Fin (k2k3OutDims a b 2) := finProdFinEquiv.trans (finCongr rfl)
  rw [← Equiv.sum_comp e2.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u3 v3 u4 v4 : Fin b),
      (∑ c : Fin (k2k3OutDims a b 2),
        star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 2).symm (c, e2.symm (xL, (u3, v3), (u4, v4))))) =
      if v3 = v4 then star (w (f2 (u3, u4))) * (epr01Left a b xL * ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ)) else 0 := by
    intro xL u3 v3 u4 v4
    have hL : ∀ c : Fin (k2k3OutDims a b 2),
        (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 2).symm (c, e2.symm (xL, (u3, v3), (u4, v4))))).1 = xL := by
      intro c; funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have hR : ∀ c : Fin (k2k3OutDims a b 2),
        k3Right a b (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 2).symm (c, e2.symm (xL, (u3, v3), (u4, v4))))).2 =
        if (f2.symm c).1 = u3 ∧ (f2.symm c).2 = u4 ∧ v3 = v4
        then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0 := by
      intro c
      unfold k3Right
      change (if (finProdFinEquiv.symm c).1 = (finProdFinEquiv.symm (finProdFinEquiv (u3, v3))).1 ∧
                 (finProdFinEquiv.symm c).2 = (finProdFinEquiv.symm (finProdFinEquiv (u4, v4))).1 ∧
                 (finProdFinEquiv.symm (finProdFinEquiv (u3, v3))).2 =
                 (finProdFinEquiv.symm (finProdFinEquiv (u4, v4))).2
              then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0) = _
      rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]; rfl
    unfold k2k3State
    simp_rw [hL, hR]
    rw [Finset.sum_eq_single (f2 (u3, u4))]
    · rw [f2.symm_apply_apply]
      by_cases hv : v3 = v4
      · simp [hv]
      · simp [hv]
    · intro c _ hne
      have hfalse : ¬ ((f2.symm c).1 = u3 ∧ (f2.symm c).2 = u4 ∧ v3 = v4) := by
        rintro ⟨h1, h2, _⟩; apply hne
        have hp : f2.symm c = (u3, u4) := Prod.ext h1 h2
        rw [← hp, f2.apply_symm_apply]
      rw [if_neg hfalse]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hnorm : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u3 v3 u4 v4 : Fin b),
      ‖if v3 = v4 then star (w (f2 (u3, u4))) * (epr01Left a b xL * ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ)) else 0‖ ^ 2 =
      if v3 = v4 then ‖epr01Left a b xL‖ ^ 2 * (‖w (f2 (u3, u4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) else 0 := by
    intro xL u3 v3 u4 v4
    split_ifs
    · rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_star_eq, norm_inv_sqrt_real_sq (by positivity)]; ring
    · simp
  simp_rw [hnorm]
  have hsum_v4 : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u3 v3 u4 : Fin b),
      (∑ v4 : Fin b, if v3 = v4 then ‖epr01Left a b xL‖ ^ 2 * (‖w (f2 (u3, u4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) else 0) =
      ‖epr01Left a b xL‖ ^ 2 * (‖w (f2 (u3, u4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) := by
    intro xL u3 v3 u4
    rw [Finset.sum_eq_single v3]
    · simp
    · intro v4 _ hne; rw [if_neg (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ v3) h
  simp_rw [hsum_v4]
  have hw_prod : ∑ u3 : Fin b, ∑ u4 : Fin b, ‖w (f2 (u3, u4))‖ ^ 2 = 1 := by
    rw [← Fintype.sum_prod_type', Equiv.sum_comp f2 (fun c => ‖w c‖ ^ 2), hw]
  have hstep :
      (∑ xL : LeftCfg (k2k3OutDims a b) k23Side, ∑ u3 : Fin b, ∑ _v3 : Fin b, ∑ u4 : Fin b,
        ‖epr01Left a b xL‖ ^ 2 * (‖w (f2 (u3, u4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹)) =
      (∑ xL : LeftCfg (k2k3OutDims a b) k23Side, ‖epr01Left a b xL‖ ^ 2) *
        ((b : ℝ) * (∑ u3 : Fin b, ∑ u4 : Fin b, ‖w (f2 (u3, u4))‖ ^ 2) * ((b : ℝ) ^ 3)⁻¹) := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hstep, epr01Left_norm_sq ha, hw_prod]
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ))
  have hsimp : 1 * ((b : ℝ) * 1 * ((b : ℝ) ^ 3)⁻¹) = (k2k3MargRanks a b 2)⁻¹ := by
    dsimp only [k2k3MargRanks]; field_simp [hb_ne]
  rw [hsimp]

private lemma k2k3_marg_3 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w : Fin (k2k3OutDims a b 3) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 3}, Fin (k2k3OutDims a b j.1)),
      ‖∑ c : Fin (k2k3OutDims a b 3), star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 3).symm (c, y'))‖ ^ 2
      ≤ (k2k3MargRanks a b 3)⁻¹ := by
  let e3 : (∀ j : {j : Fin 5 // j ≠ 3}, Fin (k2k3OutDims a b j.1)) ≃
      LeftCfg (k2k3OutDims a b) k23Side × (Fin b × Fin b) × (Fin b × Fin b) :=
    { toFun := fun y' =>
        (fun l => y' ⟨l.1, k23_left_ne_3 l⟩,
         finProdFinEquiv.symm (y' ⟨2, by decide⟩),
         finProdFinEquiv.symm (y' ⟨4, by decide⟩))
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1 ⟨0, rfl⟩
        | ⟨1, _⟩ => p.1 ⟨1, rfl⟩
        | ⟨2, _⟩ => finProdFinEquiv p.2.1
        | ⟨3, h⟩ => absurd rfl h
        | ⟨4, _⟩ => finProdFinEquiv p.2.2
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩
        fin_cases j <;> first | exact absurd rfl hj | rfl | (dsimp only; exact finProdFinEquiv.apply_symm_apply _)
      right_inv := fun ⟨xL, p2, p4⟩ => by
        refine Prod.ext ?_ (Prod.ext (finProdFinEquiv.symm_apply_apply p2) (finProdFinEquiv.symm_apply_apply p4))
        funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  let f3 : Fin b × Fin b ≃ Fin (k2k3OutDims a b 3) := finProdFinEquiv.trans (finCongr rfl)
  rw [← Equiv.sum_comp e3.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u2 v2 u4 v4 : Fin b),
      (∑ c : Fin (k2k3OutDims a b 3),
        star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 3).symm (c, e3.symm (xL, (u2, v2), (u4, v4))))) =
      if v2 = u4 then star (w (f3 (u2, v4))) * (epr01Left a b xL * ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ)) else 0 := by
    intro xL u2 v2 u4 v4
    have hL : ∀ c : Fin (k2k3OutDims a b 3),
        (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 3).symm (c, e3.symm (xL, (u2, v2), (u4, v4))))).1 = xL := by
      intro c; funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have hR : ∀ c : Fin (k2k3OutDims a b 3),
        k3Right a b (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 3).symm (c, e3.symm (xL, (u2, v2), (u4, v4))))).2 =
        if u2 = (f3.symm c).1 ∧ v2 = u4 ∧ (f3.symm c).2 = v4
        then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0 := by
      intro c
      unfold k3Right
      change (if (finProdFinEquiv.symm (finProdFinEquiv (u2, v2))).1 = (finProdFinEquiv.symm c).1 ∧
                 (finProdFinEquiv.symm (finProdFinEquiv (u2, v2))).2 =
                 (finProdFinEquiv.symm (finProdFinEquiv (u4, v4))).1 ∧
                 (finProdFinEquiv.symm c).2 = (finProdFinEquiv.symm (finProdFinEquiv (u4, v4))).2
              then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0) = _
      rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]; rfl
    unfold k2k3State
    simp_rw [hL, hR]
    rw [Finset.sum_eq_single (f3 (u2, v4))]
    · rw [f3.symm_apply_apply]
      by_cases hv : v2 = u4
      · simp [hv]
      · simp [hv]
    · intro c _ hne
      have hfalse : ¬ (u2 = (f3.symm c).1 ∧ v2 = u4 ∧ (f3.symm c).2 = v4) := by
        rintro ⟨h1, _, h2⟩; apply hne
        have hp : f3.symm c = (u2, v4) := Prod.ext h1.symm h2
        rw [← hp, f3.apply_symm_apply]
      rw [if_neg hfalse]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hnorm : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u2 v2 u4 v4 : Fin b),
      ‖if v2 = u4 then star (w (f3 (u2, v4))) * (epr01Left a b xL * ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ)) else 0‖ ^ 2 =
      if v2 = u4 then ‖epr01Left a b xL‖ ^ 2 * (‖w (f3 (u2, v4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) else 0 := by
    intro xL u2 v2 u4 v4
    split_ifs
    · rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_star_eq, norm_inv_sqrt_real_sq (by positivity)]; ring
    · simp
  simp_rw [hnorm]
  have hsum_u4 : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u2 v2 : Fin b),
      (∑ u4 : Fin b, ∑ v4 : Fin b, if v2 = u4 then ‖epr01Left a b xL‖ ^ 2 * (‖w (f3 (u2, v4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) else 0) =
      ∑ v4 : Fin b, ‖epr01Left a b xL‖ ^ 2 * (‖w (f3 (u2, v4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) := by
    intro xL u2 v2
    rw [Finset.sum_eq_single v2]
    · simp
    · intro u4 _ hne; exact Finset.sum_eq_zero fun v4 _ => if_neg (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ v2) h
  simp_rw [hsum_u4]
  have hw_prod : ∑ u2 : Fin b, ∑ v4 : Fin b, ‖w (f3 (u2, v4))‖ ^ 2 = 1 := by
    rw [← Fintype.sum_prod_type', Equiv.sum_comp f3 (fun c => ‖w c‖ ^ 2), hw]
  have hstep :
      (∑ xL : LeftCfg (k2k3OutDims a b) k23Side, ∑ u2 : Fin b, ∑ _v2 : Fin b, ∑ v4 : Fin b,
        ‖epr01Left a b xL‖ ^ 2 * (‖w (f3 (u2, v4))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹)) =
      (∑ xL : LeftCfg (k2k3OutDims a b) k23Side, ‖epr01Left a b xL‖ ^ 2) *
        ((b : ℝ) * (∑ u2 : Fin b, ∑ v4 : Fin b, ‖w (f3 (u2, v4))‖ ^ 2) * ((b : ℝ) ^ 3)⁻¹) := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hstep, epr01Left_norm_sq ha, hw_prod]
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ))
  have hsimp : 1 * ((b : ℝ) * 1 * ((b : ℝ) ^ 3)⁻¹) = (k2k3MargRanks a b 3)⁻¹ := by
    dsimp only [k2k3MargRanks]; field_simp [hb_ne]
  rw [hsimp]

private lemma k2k3_marg_4 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w : Fin (k2k3OutDims a b 4) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 4}, Fin (k2k3OutDims a b j.1)),
      ‖∑ c : Fin (k2k3OutDims a b 4), star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 4).symm (c, y'))‖ ^ 2
      ≤ (k2k3MargRanks a b 4)⁻¹ := by
  let e4 : (∀ j : {j : Fin 5 // j ≠ 4}, Fin (k2k3OutDims a b j.1)) ≃
      LeftCfg (k2k3OutDims a b) k23Side × (Fin b × Fin b) × (Fin b × Fin b) :=
    { toFun := fun y' =>
        (fun l => y' ⟨l.1, k23_left_ne_4 l⟩,
         finProdFinEquiv.symm (y' ⟨2, by decide⟩),
         finProdFinEquiv.symm (y' ⟨3, by decide⟩))
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1 ⟨0, rfl⟩
        | ⟨1, _⟩ => p.1 ⟨1, rfl⟩
        | ⟨2, _⟩ => finProdFinEquiv p.2.1
        | ⟨3, _⟩ => finProdFinEquiv p.2.2
        | ⟨4, h⟩ => absurd rfl h
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩
        fin_cases j <;> first | exact absurd rfl hj | rfl | (dsimp only; exact finProdFinEquiv.apply_symm_apply _)
      right_inv := fun ⟨xL, p2, p3⟩ => by
        refine Prod.ext ?_ (Prod.ext (finProdFinEquiv.symm_apply_apply p2) (finProdFinEquiv.symm_apply_apply p3))
        funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  let f4 : Fin b × Fin b ≃ Fin (k2k3OutDims a b 4) := finProdFinEquiv.trans (finCongr rfl)
  rw [← Equiv.sum_comp e4.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u2 v2 u3 v3 : Fin b),
      (∑ c : Fin (k2k3OutDims a b 4),
        star (w c) * k2k3State a b ((splitSite (k2k3OutDims a b) 4).symm (c, e4.symm (xL, (u2, v2), (u3, v3))))) =
      if u2 = u3 then star (w (f4 (v2, v3))) * (epr01Left a b xL * ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ)) else 0 := by
    intro xL u2 v2 u3 v3
    have hL : ∀ c : Fin (k2k3OutDims a b 4),
        (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 4).symm (c, e4.symm (xL, (u2, v2), (u3, v3))))).1 = xL := by
      intro c; funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have hR : ∀ c : Fin (k2k3OutDims a b 4),
        k3Right a b (splitCfg (k2k3OutDims a b) k23Side
          ((splitSite (k2k3OutDims a b) 4).symm (c, e4.symm (xL, (u2, v2), (u3, v3))))).2 =
        if u2 = u3 ∧ v2 = (f4.symm c).1 ∧ v3 = (f4.symm c).2
        then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0 := by
      intro c
      unfold k3Right
      change (if (finProdFinEquiv.symm (finProdFinEquiv (u2, v2))).1 =
                 (finProdFinEquiv.symm (finProdFinEquiv (u3, v3))).1 ∧
                 (finProdFinEquiv.symm (finProdFinEquiv (u2, v2))).2 = (finProdFinEquiv.symm c).1 ∧
                 (finProdFinEquiv.symm (finProdFinEquiv (u3, v3))).2 = (finProdFinEquiv.symm c).2
              then ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ) else 0) = _
      rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]; rfl
    unfold k2k3State
    simp_rw [hL, hR]
    rw [Finset.sum_eq_single (f4 (v2, v3))]
    · rw [f4.symm_apply_apply]
      by_cases hu : u2 = u3
      · simp [hu]
      · simp [hu]
    · intro c _ hne
      have hfalse : ¬ (u2 = u3 ∧ v2 = (f4.symm c).1 ∧ v3 = (f4.symm c).2) := by
        rintro ⟨_, h1, h2⟩; apply hne
        have hp : f4.symm c = (v2, v3) := Prod.ext h1.symm h2.symm
        rw [← hp, f4.apply_symm_apply]
      rw [if_neg hfalse]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hnorm : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u2 v2 u3 v3 : Fin b),
      ‖if u2 = u3 then star (w (f4 (v2, v3))) * (epr01Left a b xL * ((Real.sqrt ((b : ℝ) ^ 3))⁻¹ : ℂ)) else 0‖ ^ 2 =
      if u2 = u3 then ‖epr01Left a b xL‖ ^ 2 * (‖w (f4 (v2, v3))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) else 0 := by
    intro xL u2 v2 u3 v3
    split_ifs
    · rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_star_eq, norm_inv_sqrt_real_sq (by positivity)]; ring
    · simp
  simp_rw [hnorm]
  have hsum_u3 : ∀ (xL : LeftCfg (k2k3OutDims a b) k23Side) (u2 v2 : Fin b),
      (∑ u3 : Fin b, ∑ v3 : Fin b, if u2 = u3 then ‖epr01Left a b xL‖ ^ 2 * (‖w (f4 (v2, v3))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) else 0) =
      ∑ v3 : Fin b, ‖epr01Left a b xL‖ ^ 2 * (‖w (f4 (v2, v3))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹) := by
    intro xL u2 v2
    rw [Finset.sum_eq_single u2]
    · simp
    · intro u3 _ hne; exact Finset.sum_eq_zero fun v3 _ => if_neg (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ u2) h
  simp_rw [hsum_u3]
  have hw_prod : ∑ v2 : Fin b, ∑ v3 : Fin b, ‖w (f4 (v2, v3))‖ ^ 2 = 1 := by
    rw [← Fintype.sum_prod_type', Equiv.sum_comp f4 (fun c => ‖w c‖ ^ 2), hw]
  have hstep :
      (∑ xL : LeftCfg (k2k3OutDims a b) k23Side, ∑ _u2 : Fin b, ∑ v2 : Fin b, ∑ v3 : Fin b,
        ‖epr01Left a b xL‖ ^ 2 * (‖w (f4 (v2, v3))‖ ^ 2 * ((b : ℝ) ^ 3)⁻¹)) =
      (∑ xL : LeftCfg (k2k3OutDims a b) k23Side, ‖epr01Left a b xL‖ ^ 2) *
        ((b : ℝ) * (∑ v2 : Fin b, ∑ v3 : Fin b, ‖w (f4 (v2, v3))‖ ^ 2) * ((b : ℝ) ^ 3)⁻¹) := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hstep, epr01Left_norm_sq ha, hw_prod]
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ))
  have hsimp : 1 * ((b : ℝ) * 1 * ((b : ℝ) ^ 3)⁻¹) = (k2k3MargRanks a b 4)⁻¹ := by
    dsimp only [k2k3MargRanks]; field_simp [hb_ne]
  rw [hsimp]

theorem k2k3State_marginal_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    MarginalSpecBound (k2k3State a b) (k2k3MargRanks a b) := by
  intro i w hw
  match i with
  | 0 => exact k2k3_marg_0 hb w hw
  | 1 => exact k2k3_marg_1 hb w hw
  | 2 => exact k2k3_marg_2 ha hb w hw
  | 3 => exact k2k3_marg_3 ha hb w hw
  | 4 => exact k2k3_marg_4 ha hb w hw

/-- **Theorem D.1 Application A — Exact SEP / LOCC Postselection Bound for `K_{2,3}(d) → K_2(a) ∪ K_3(b)`**:
ANY trace-nonincreasing separable quantum operation (hence ANY finite-round LOCC protocol with
arbitrary classical communication and local ancillas) transforming the explicit 6-edge `|K_{2,3}(d)⟩`
state exactly into `|E_{01}(a)⟩ ⊗ |K_3(b)⟩` has exact success probability bounded by:
$$p_{\mathrm{succ}} \le \min\!\left(1,\ \frac{d^6}{a^2 b^6}\right).$$ -/
theorem k23_to_k2k3_separable_prob_le {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    {S : ℕ} (K : Fin S → ∀ i : Fin 5, Matrix (Fin (k2k3OutDims a b i)) (Fin (k23InDims d i)) ℂ)
    (hsep : IsSeparableOp K)
    (succ : Finset (Fin S)) (θ : Fin S → ℂ) (p : Fin S → ℝ)
    (hp : ∀ s ∈ succ, p s = ‖θ s‖ ^ 2)
    (hsucc : ∀ s ∈ succ, ∀ y : Cfg (k2k3OutDims a b),
      applyProdKraus (K s) (k23State d) y = θ s * k2k3State a b y) :
    (∑ s ∈ succ, p s) ≤ min 1 (((d : ℝ) ^ 6) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 6)) := by
  have hD : 0 < Fintype.card (LeftCfg (k23InDims d) k23Side) := by
    rw [k23_left_card]; exact pow_pos hd 6
  have hr : ∀ i : Fin 5, 0 < k2k3MargRanks a b i := by
    intro i; match i with
    | 0 => dsimp only [k2k3MargRanks]; exact_mod_cast ha
    | 1 => dsimp only [k2k3MargRanks]; exact_mod_cast ha
    | 2 => exact pow_pos (by exact_mod_cast hb) 2
    | 3 => exact pow_pos (by exact_mod_cast hb) 2
    | 4 => exact pow_pos (by exact_mod_cast hb) 2
  have hmain := maxEntangled_separable_postselection_prob_le k23Side (k23WireEquiv d) hD
    (epr01Left a b) (k3Right a b) (epr01Left_norm_sq ha) (k3Right_norm_sq hb)
    (k2k3MargRanks a b) hr (k2k3State_marginal_bound ha hb) K hsep succ θ p hp hsucc
  have hcard : (Fintype.card (LeftCfg (k23InDims d) k23Side) : ℝ) = (d : ℝ) ^ 6 := by
    rw [k23_left_card]; push_cast; rfl
  have hprod : (∏ i : Fin 5, k2k3MargRanks a b i) = (a : ℝ) ^ 2 * (b : ℝ) ^ 6 := by
    rw [Fin.prod_univ_five]; dsimp only [k2k3MargRanks]; ring
  rwa [hcard, hprod] at hmain

/-- **Exact Deterministic LOCC Ceiling (`R_{LOCC,exact} ≤ 3/4`) & Exponential Suppression (`r > 3/4`)**:
1. Deterministic exact SEP/LOCC (`p_succ = 1`) on `K_{2,3}(d) → E_{01}(a) ⊗ K_3(b)` forces `a² b⁶ ≤ d⁶`
   (at equal rate `a = b ≥ d^r` with `d ≥ 2`, `r ≤ 3 / 4`).
2. For ANY rate `r` with `a, b ≥ d^r`, exact SEP/LOCC success probability obeys `p_succ ≤ d^{6 - 8r}`
   (exponentially decaying in block length `n` for every `r > 3/4` when `d = d₀^n`). -/
theorem k23_to_k2k3_deterministic_and_rate_bound {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    {S : ℕ} (K : Fin S → ∀ i : Fin 5, Matrix (Fin (k2k3OutDims a b i)) (Fin (k23InDims d i)) ℂ)
    (hsep : IsSeparableOp K)
    (succ : Finset (Fin S)) (θ : Fin S → ℂ) (p : Fin S → ℝ)
    (hp : ∀ s ∈ succ, p s = ‖θ s‖ ^ 2)
    (hsucc : ∀ s ∈ succ, ∀ y : Cfg (k2k3OutDims a b),
      applyProdKraus (K s) (k23State d) y = θ s * k2k3State a b y) :
    ((∑ s ∈ succ, p s) = 1 → a ^ 2 * b ^ 6 ≤ d ^ 6) ∧
    (∀ (r : ℝ), (d : ℝ) ^ r ≤ (a : ℝ) → (d : ℝ) ^ r ≤ (b : ℝ) →
      (∑ s ∈ succ, p s) ≤ (d : ℝ) ^ (6 - 8 * r)) := by
  have hbd := k23_to_k2k3_separable_prob_le hd ha hb K hsep succ θ p hp hsucc
  have hle_frac : (∑ s ∈ succ, p s) ≤ ((d : ℝ) ^ 6) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 6) :=
    le_trans hbd (min_le_right _ _)
  have hab_pos : (0 : ℝ) < (a : ℝ) ^ 2 * (b : ℝ) ^ 6 :=
    mul_pos (pow_pos (by exact_mod_cast ha) 2) (pow_pos (by exact_mod_cast hb) 6)
  constructor
  · intro hdet
    rw [hdet, one_le_div hab_pos] at hle_frac
    exact_mod_cast hle_frac
  · intro r hra hrb
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hpow_le : (d : ℝ) ^ (8 * r) ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 6 := by
      have ha2 : ((d : ℝ) ^ r) ^ 2 ≤ (a : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hd_pos) r) hra 2
      have hb6 : ((d : ℝ) ^ r) ^ 6 ≤ (b : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hd_pos) r) hrb 6
      have hcomb : ((d : ℝ) ^ r) ^ 2 * ((d : ℝ) ^ r) ^ 6 ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 6 :=
        mul_le_mul ha2 hb6 (pow_nonneg (Real.rpow_nonneg (le_of_lt hd_pos) r) 6) (by positivity)
      have hmerge : ((d : ℝ) ^ r) ^ 2 * ((d : ℝ) ^ r) ^ 6 = (d : ℝ) ^ (8 * r) := by
        rw [← pow_add, show 2 + 6 = 8 by norm_num, ← Real.rpow_natCast ((d : ℝ) ^ r) 8,
            ← Real.rpow_mul (le_of_lt hd_pos)]
        congr 1; push_cast; ring
      rwa [hmerge] at hcomb
    have hfrac_le : ((d : ℝ) ^ 6) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 6) ≤ (d : ℝ) ^ (6 - 8 * r) := by
      have hdiv : ((d : ℝ) ^ 6) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 6) ≤
          ((d : ℝ) ^ 6) / ((d : ℝ) ^ (8 * r)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hd_pos _) hpow_le
      have hsub : ((d : ℝ) ^ 6) / ((d : ℝ) ^ (8 * r)) = (d : ℝ) ^ (6 - 8 * r) := by
        rw [← Real.rpow_natCast (d : ℝ) 6, ← Real.rpow_sub hd_pos]; norm_num
      rwa [hsub] at hdiv
    exact le_trans hle_frac hfrac_le

/-! #### 4B. Target `E_{01}(d) ⊗ GHZ_{234}(g)` (Exact Match to `p_optimal = d^{-2 ± o(1)}`) -/

/-- Local output dimensions of `E_{01}(d) ⊗ GHZ_{234}(g)`: `(d, d, g, g, g)`. -/
def eprGhzOutDims (d g : ℕ) : Fin 5 → ℕ
  | 0 => d
  | 1 => d
  | 2 => g
  | 3 => g
  | 4 => g

/-- Center-side factor `|E_{01}(d)⟩`. -/
noncomputable def epr01Factor (d g : ℕ) : LeftCfg (eprGhzOutDims d g) k23Side → ℂ :=
  fun xL => if (xL ⟨0, rfl⟩).val = (xL ⟨1, rfl⟩).val then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0

/-- Leaf-side factor `|GHZ_{234}(g)⟩ = g^{-1/2} ∑_{m < g} |m, m, m⟩`. -/
noncomputable def ghz234Factor (d g : ℕ) : RightCfg (eprGhzOutDims d g) k23Side → ℂ :=
  fun xR =>
    if (xR ⟨2, rfl⟩).val = (xR ⟨3, rfl⟩).val ∧ (xR ⟨3, rfl⟩).val = (xR ⟨4, rfl⟩).val
    then ((Real.sqrt (g : ℝ))⁻¹ : ℂ) else 0

/-- Full target state `|E_{01}(d)⟩ ⊗ |GHZ_{234}(g)⟩`. -/
noncomputable def eprGhzState (d g : ℕ) : Cfg (eprGhzOutDims d g) → ℂ :=
  fun y => epr01Factor d g (splitCfg (eprGhzOutDims d g) k23Side y).1 *
           ghz234Factor d g (splitCfg (eprGhzOutDims d g) k23Side y).2

theorem epr01Factor_norm_sq {d g : ℕ} (hd : 0 < d) :
    ∑ xL : LeftCfg (eprGhzOutDims d g) k23Side, ‖epr01Factor d g xL‖ ^ 2 = 1 := by
  let eL : LeftCfg (eprGhzOutDims d g) k23Side ≃ Fin d × Fin d :=
    { toFun := fun x => (x ⟨0, rfl⟩, x ⟨1, rfl⟩)
      invFun := fun p i =>
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide)
        | ⟨4, h⟩ => absurd h (by decide)
      left_inv := fun x => by
        funext i; rcases i with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd hi (by decide)
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp eL.symm, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin d,
      (∑ v : Fin d, ‖epr01Factor d g (eL.symm (u, v))‖ ^ 2) = (d : ℝ)⁻¹ := by
    intro u
    rw [Finset.sum_eq_single u]
    · change ‖if u.val = u.val then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0‖ ^ 2 = (d : ℝ)⁻¹
      rw [if_pos rfl]; exact norm_inv_sqrt_real_sq (Nat.cast_nonneg _)
    · intro v _ hvu
      change ‖if u.val = v.val then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0‖ ^ 2 = 0
      rw [if_neg (fun h => hvu (Fin.ext h).symm)]; simp
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (ne_of_gt (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ)))

theorem ghz234Factor_norm_sq {d g : ℕ} (hg : 0 < g) :
    ∑ xR : RightCfg (eprGhzOutDims d g) k23Side, ‖ghz234Factor d g xR‖ ^ 2 = 1 := by
  let eR : RightCfg (eprGhzOutDims d g) k23Side ≃ Fin g × Fin g × Fin g :=
    { toFun := fun x => (x ⟨2, rfl⟩, x ⟨3, rfl⟩, x ⟨4, rfl⟩)
      invFun := fun p i =>
        match i with
        | ⟨0, h⟩ => absurd h (by decide)
        | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, _⟩ => p.1
        | ⟨3, _⟩ => p.2.1
        | ⟨4, _⟩ => p.2.2
      left_inv := fun x => by
        funext i; rcases i with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd hi (by decide)
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp eR.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ u : Fin g,
      (∑ v : Fin g, ∑ w : Fin g, ‖ghz234Factor d g (eR.symm (u, v, w))‖ ^ 2) = (g : ℝ)⁻¹ := by
    intro u
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · dsimp only [ghz234Factor, eR]; rw [if_pos ⟨rfl, rfl⟩]
        exact norm_inv_sqrt_real_sq (Nat.cast_nonneg _)
      · intro w _ hwu; dsimp only [ghz234Factor, eR]; rw [if_neg (fun h => hwu (Fin.ext h.2).symm)]; simp
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro v _ hvu
      exact Finset.sum_eq_zero fun w _ => by
        dsimp only [ghz234Factor, eR]; rw [if_neg (fun h => hvu (Fin.ext h.1).symm)]; simp
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (ne_of_gt (by exact_mod_cast hg : (0 : ℝ) < (g : ℝ)))

private lemma eprGhz_marg_0 {d g : ℕ} (hg : 0 < g) (w : Fin (eprGhzOutDims d g 0) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 0}, Fin (eprGhzOutDims d g j.1)),
      ‖∑ c : Fin (eprGhzOutDims d g 0), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 0).symm (c, y'))‖ ^ 2
      ≤ (eprGhzOutDims d g 0 : ℝ)⁻¹ := by
  let e0 : (∀ j : {j : Fin 5 // j ≠ 0}, Fin (eprGhzOutDims d g j.1)) ≃
      Fin (eprGhzOutDims d g 0) × RightCfg (eprGhzOutDims d g) k23Side :=
    { toFun := fun y' => (y' ⟨1, by decide⟩, fun r => y' ⟨r.1, k23_right_ne_0 r⟩)
      invFun := fun p j =>
        match j with
        | ⟨0, h⟩ => absurd rfl h
        | ⟨1, _⟩ => p.1
        | ⟨2, _⟩ => p.2 ⟨2, rfl⟩
        | ⟨3, _⟩ => p.2 ⟨3, rfl⟩
        | ⟨4, _⟩ => p.2 ⟨4, rfl⟩
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩; fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun ⟨u, xR⟩ => by
        refine Prod.ext rfl ?_
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl }
  rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
  have hinner : ∀ (u : Fin (eprGhzOutDims d g 0)) (xR : RightCfg (eprGhzOutDims d g) k23Side),
      (∑ c : Fin (eprGhzOutDims d g 0), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 0).symm (c, e0.symm (u, xR)))) =
      star (w u) * (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ghz234Factor d g xR) := by
    intro u xR
    rw [Finset.sum_eq_single u]
    · have hR : (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 0).symm (u, e0.symm (u, xR)))).2 = xR := by
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl
      have hL : epr01Factor d g (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 0).symm (u, e0.symm (u, xR)))).1 = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) := by
        change (if u.val = u.val then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0) = _
        rw [if_pos rfl]
      unfold eprGhzState; rw [hR, hL]
    · intro c _ hcu
      have hL : epr01Factor d g (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 0).symm (c, e0.symm (u, xR)))).1 = 0 := by
        change (if c.val = u.val then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0) = 0
        rw [if_neg (fun h => hcu (Fin.ext h))]
      unfold eprGhzState; rw [hL, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner, norm_mul, mul_pow, norm_star_eq, norm_inv_sqrt_real_sq (Nat.cast_nonneg _),
    ← Finset.mul_sum, ghz234Factor_norm_sq hg, mul_one, ← Finset.sum_mul, hw, one_mul]
  exact le_refl _

private lemma eprGhz_marg_1 {d g : ℕ} (hg : 0 < g) (w : Fin (eprGhzOutDims d g 1) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 1}, Fin (eprGhzOutDims d g j.1)),
      ‖∑ c : Fin (eprGhzOutDims d g 1), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 1).symm (c, y'))‖ ^ 2
      ≤ (eprGhzOutDims d g 1 : ℝ)⁻¹ := by
  let e1 : (∀ j : {j : Fin 5 // j ≠ 1}, Fin (eprGhzOutDims d g j.1)) ≃
      Fin (eprGhzOutDims d g 1) × RightCfg (eprGhzOutDims d g) k23Side :=
    { toFun := fun y' => (y' ⟨0, by decide⟩, fun r => y' ⟨r.1, k23_right_ne_1 r⟩)
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1
        | ⟨1, h⟩ => absurd rfl h
        | ⟨2, _⟩ => p.2 ⟨2, rfl⟩
        | ⟨3, _⟩ => p.2 ⟨3, rfl⟩
        | ⟨4, _⟩ => p.2 ⟨4, rfl⟩
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩; fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun ⟨u, xR⟩ => by
        refine Prod.ext rfl ?_
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl }
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
  have hinner : ∀ (u : Fin (eprGhzOutDims d g 1)) (xR : RightCfg (eprGhzOutDims d g) k23Side),
      (∑ c : Fin (eprGhzOutDims d g 1), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 1).symm (c, e1.symm (u, xR)))) =
      star (w u) * (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ghz234Factor d g xR) := by
    intro u xR
    rw [Finset.sum_eq_single u]
    · have hR : (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 1).symm (u, e1.symm (u, xR)))).2 = xR := by
        funext r; rcases r with ⟨r, hr⟩; fin_cases r <;> first | exact absurd hr (by decide) | rfl
      have hL : epr01Factor d g (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 1).symm (u, e1.symm (u, xR)))).1 = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) := by
        change (if u.val = u.val then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0) = _
        rw [if_pos rfl]
      unfold eprGhzState; rw [hR, hL]
    · intro c _ hcu
      have hL : epr01Factor d g (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 1).symm (c, e1.symm (u, xR)))).1 = 0 := by
        change (if u.val = c.val then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0) = 0
        rw [if_neg (fun h => hcu (Fin.ext h).symm)]
      unfold eprGhzState; rw [hL, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner, norm_mul, mul_pow, norm_star_eq, norm_inv_sqrt_real_sq (Nat.cast_nonneg _),
    ← Finset.mul_sum, ghz234Factor_norm_sq hg, mul_one, ← Finset.sum_mul, hw, one_mul]
  exact le_refl _

private lemma eprGhz_marg_2 {d g : ℕ} (hd : 0 < d) (w : Fin (eprGhzOutDims d g 2) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 2}, Fin (eprGhzOutDims d g j.1)),
      ‖∑ c : Fin (eprGhzOutDims d g 2), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 2).symm (c, y'))‖ ^ 2
      ≤ (eprGhzOutDims d g 2 : ℝ)⁻¹ := by
  let e2 : (∀ j : {j : Fin 5 // j ≠ 2}, Fin (eprGhzOutDims d g j.1)) ≃
      LeftCfg (eprGhzOutDims d g) k23Side × Fin (eprGhzOutDims d g 2) × Fin (eprGhzOutDims d g 2) :=
    { toFun := fun y' => (fun l => y' ⟨l.1, k23_left_ne_2 l⟩, y' ⟨3, by decide⟩, y' ⟨4, by decide⟩)
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1 ⟨0, rfl⟩
        | ⟨1, _⟩ => p.1 ⟨1, rfl⟩
        | ⟨2, h⟩ => absurd rfl h
        | ⟨3, _⟩ => p.2.1
        | ⟨4, _⟩ => p.2.2
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩; fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun ⟨xL, _, _⟩ => by
        refine Prod.ext ?_ rfl
        funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  rw [← Equiv.sum_comp e2.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (xL : LeftCfg (eprGhzOutDims d g) k23Side) (u3 u4 : Fin (eprGhzOutDims d g 2)),
      (∑ c : Fin (eprGhzOutDims d g 2), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 2).symm (c, e2.symm (xL, u3, u4)))) =
      if u3 = u4 then star (w u3) * (epr01Factor d g xL * ((Real.sqrt (g : ℝ))⁻¹ : ℂ)) else 0 := by
    intro xL u3 u4
    have hL : ∀ c : Fin (eprGhzOutDims d g 2),
        (splitCfg (eprGhzOutDims d g) k23Side ((splitSite (eprGhzOutDims d g) 2).symm (c, e2.symm (xL, u3, u4)))).1 = xL := by
      intro c; funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have hR : ∀ c : Fin (eprGhzOutDims d g 2),
        ghz234Factor d g (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 2).symm (c, e2.symm (xL, u3, u4)))).2 =
        if c.val = u3.val ∧ u3.val = u4.val then ((Real.sqrt (g : ℝ))⁻¹ : ℂ) else 0 := fun _ => rfl
    unfold eprGhzState; simp_rw [hL, hR]
    rw [Finset.sum_eq_single u3]
    · by_cases hu : u3 = u4
      · subst hu; simp
      · have hne : ¬ (u3.val = u3.val ∧ u3.val = u4.val) := fun h => hu (Fin.ext h.2)
        rw [if_neg hne, if_neg hu]; simp
    · intro c _ hne
      rw [if_neg (fun h => hne (Fin.ext h.1))]; simp
    · intro h; exact absurd (Finset.mem_univ u3) h
  simp_rw [hinner]
  have hsum_u4 : ∀ (xL : LeftCfg (eprGhzOutDims d g) k23Side) (u3 : Fin (eprGhzOutDims d g 2)),
      (∑ u4 : Fin (eprGhzOutDims d g 2), ‖if u3 = u4 then star (w u3) * (epr01Factor d g xL * ((Real.sqrt (g : ℝ))⁻¹ : ℂ)) else 0‖ ^ 2) =
      ‖epr01Factor d g xL‖ ^ 2 * (‖w u3‖ ^ 2 * (g : ℝ)⁻¹) := by
    intro xL u3
    rw [Finset.sum_eq_single u3]
    · rw [if_pos rfl, norm_mul, norm_mul, mul_pow, mul_pow, norm_star_eq,
          norm_inv_sqrt_real_sq (Nat.cast_nonneg _)]; ring
    · intro u4 _ hne; rw [if_neg (Ne.symm hne)]; simp
    · intro h; exact absurd (Finset.mem_univ u3) h
  simp_rw [hsum_u4, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul, epr01Factor_norm_sq hd, one_mul]
  exact le_refl _

private lemma eprGhz_marg_3 {d g : ℕ} (hd : 0 < d) (w : Fin (eprGhzOutDims d g 3) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 3}, Fin (eprGhzOutDims d g j.1)),
      ‖∑ c : Fin (eprGhzOutDims d g 3), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 3).symm (c, y'))‖ ^ 2
      ≤ (eprGhzOutDims d g 3 : ℝ)⁻¹ := by
  let e3 : (∀ j : {j : Fin 5 // j ≠ 3}, Fin (eprGhzOutDims d g j.1)) ≃
      LeftCfg (eprGhzOutDims d g) k23Side × Fin (eprGhzOutDims d g 3) × Fin (eprGhzOutDims d g 3) :=
    { toFun := fun y' => (fun l => y' ⟨l.1, k23_left_ne_3 l⟩, y' ⟨2, by decide⟩, y' ⟨4, by decide⟩)
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1 ⟨0, rfl⟩
        | ⟨1, _⟩ => p.1 ⟨1, rfl⟩
        | ⟨2, _⟩ => p.2.1
        | ⟨3, h⟩ => absurd rfl h
        | ⟨4, _⟩ => p.2.2
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩; fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun ⟨xL, _, _⟩ => by
        refine Prod.ext ?_ rfl
        funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  rw [← Equiv.sum_comp e3.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (xL : LeftCfg (eprGhzOutDims d g) k23Side) (u2 u4 : Fin (eprGhzOutDims d g 3)),
      (∑ c : Fin (eprGhzOutDims d g 3), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 3).symm (c, e3.symm (xL, u2, u4)))) =
      if u2 = u4 then star (w u2) * (epr01Factor d g xL * ((Real.sqrt (g : ℝ))⁻¹ : ℂ)) else 0 := by
    intro xL u2 u4
    have hL : ∀ c : Fin (eprGhzOutDims d g 3),
        (splitCfg (eprGhzOutDims d g) k23Side ((splitSite (eprGhzOutDims d g) 3).symm (c, e3.symm (xL, u2, u4)))).1 = xL := by
      intro c; funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have hR : ∀ c : Fin (eprGhzOutDims d g 3),
        ghz234Factor d g (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 3).symm (c, e3.symm (xL, u2, u4)))).2 =
        if u2.val = c.val ∧ c.val = u4.val then ((Real.sqrt (g : ℝ))⁻¹ : ℂ) else 0 := fun _ => rfl
    unfold eprGhzState; simp_rw [hL, hR]
    rw [Finset.sum_eq_single u2]
    · by_cases hu : u2 = u4
      · subst hu; simp
      · have hne : ¬ (u2.val = u2.val ∧ u2.val = u4.val) := fun h => hu (Fin.ext h.2)
        rw [if_neg hne, if_neg hu]; simp
    · intro c _ hne
      rw [if_neg (fun h => hne (Fin.ext h.1).symm)]; simp
    · intro h; exact absurd (Finset.mem_univ u2) h
  simp_rw [hinner]
  have hsum_u4 : ∀ (xL : LeftCfg (eprGhzOutDims d g) k23Side) (u2 : Fin (eprGhzOutDims d g 3)),
      (∑ u4 : Fin (eprGhzOutDims d g 3), ‖if u2 = u4 then star (w u2) * (epr01Factor d g xL * ((Real.sqrt (g : ℝ))⁻¹ : ℂ)) else 0‖ ^ 2) =
      ‖epr01Factor d g xL‖ ^ 2 * (‖w u2‖ ^ 2 * (g : ℝ)⁻¹) := by
    intro xL u2
    rw [Finset.sum_eq_single u2]
    · rw [if_pos rfl, norm_mul, norm_mul, mul_pow, mul_pow, norm_star_eq,
          norm_inv_sqrt_real_sq (Nat.cast_nonneg _)]; ring
    · intro u4 _ hne; rw [if_neg (Ne.symm hne)]; simp
    · intro h; exact absurd (Finset.mem_univ u2) h
  simp_rw [hsum_u4, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul, epr01Factor_norm_sq hd, one_mul]
  exact le_refl _

private lemma eprGhz_marg_4 {d g : ℕ} (hd : 0 < d) (w : Fin (eprGhzOutDims d g 4) → ℂ)
    (hw : ∑ c, ‖w c‖ ^ 2 = 1) :
    ∑ y' : (∀ j : {j : Fin 5 // j ≠ 4}, Fin (eprGhzOutDims d g j.1)),
      ‖∑ c : Fin (eprGhzOutDims d g 4), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 4).symm (c, y'))‖ ^ 2
      ≤ (eprGhzOutDims d g 4 : ℝ)⁻¹ := by
  let e4 : (∀ j : {j : Fin 5 // j ≠ 4}, Fin (eprGhzOutDims d g j.1)) ≃
      LeftCfg (eprGhzOutDims d g) k23Side × Fin (eprGhzOutDims d g 4) × Fin (eprGhzOutDims d g 4) :=
    { toFun := fun y' => (fun l => y' ⟨l.1, k23_left_ne_4 l⟩, y' ⟨2, by decide⟩, y' ⟨3, by decide⟩)
      invFun := fun p j =>
        match j with
        | ⟨0, _⟩ => p.1 ⟨0, rfl⟩
        | ⟨1, _⟩ => p.1 ⟨1, rfl⟩
        | ⟨2, _⟩ => p.2.1
        | ⟨3, _⟩ => p.2.2
        | ⟨4, h⟩ => absurd rfl h
      left_inv := fun y' => by
        funext j; rcases j with ⟨j, hj⟩; fin_cases j <;> first | exact absurd rfl hj | rfl
      right_inv := fun ⟨xL, _, _⟩ => by
        refine Prod.ext ?_ rfl
        funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  rw [← Equiv.sum_comp e4.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (xL : LeftCfg (eprGhzOutDims d g) k23Side) (u2 u3 : Fin (eprGhzOutDims d g 4)),
      (∑ c : Fin (eprGhzOutDims d g 4), star (w c) * eprGhzState d g ((splitSite (eprGhzOutDims d g) 4).symm (c, e4.symm (xL, u2, u3)))) =
      if u2 = u3 then star (w u2) * (epr01Factor d g xL * ((Real.sqrt (g : ℝ))⁻¹ : ℂ)) else 0 := by
    intro xL u2 u3
    have hL : ∀ c : Fin (eprGhzOutDims d g 4),
        (splitCfg (eprGhzOutDims d g) k23Side ((splitSite (eprGhzOutDims d g) 4).symm (c, e4.symm (xL, u2, u3)))).1 = xL := by
      intro c; funext l; rcases l with ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide)
    have hR : ∀ c : Fin (eprGhzOutDims d g 4),
        ghz234Factor d g (splitCfg (eprGhzOutDims d g) k23Side
          ((splitSite (eprGhzOutDims d g) 4).symm (c, e4.symm (xL, u2, u3)))).2 =
        if u2.val = u3.val ∧ u3.val = c.val then ((Real.sqrt (g : ℝ))⁻¹ : ℂ) else 0 := fun _ => rfl
    unfold eprGhzState; simp_rw [hL, hR]
    rw [Finset.sum_eq_single u3]
    · by_cases hu : u2 = u3
      · subst hu; simp
      · have hne : ¬ (u2.val = u3.val ∧ u3.val = u3.val) := fun h => hu (Fin.ext h.1)
        rw [if_neg hne, if_neg hu]; simp
    · intro c _ hne
      rw [if_neg (fun h => hne (Fin.ext h.2).symm)]; simp
    · intro h; exact absurd (Finset.mem_univ u3) h
  simp_rw [hinner]
  have hsum_u3 : ∀ (xL : LeftCfg (eprGhzOutDims d g) k23Side) (u2 : Fin (eprGhzOutDims d g 4)),
      (∑ u3 : Fin (eprGhzOutDims d g 4), ‖if u2 = u3 then star (w u2) * (epr01Factor d g xL * ((Real.sqrt (g : ℝ))⁻¹ : ℂ)) else 0‖ ^ 2) =
      ‖epr01Factor d g xL‖ ^ 2 * (‖w u2‖ ^ 2 * (g : ℝ)⁻¹) := by
    intro xL u2
    rw [Finset.sum_eq_single u2]
    · rw [if_pos rfl, norm_mul, norm_mul, mul_pow, mul_pow, norm_star_eq,
          norm_inv_sqrt_real_sq (Nat.cast_nonneg _)]; ring
    · intro u3 _ hne; rw [if_neg (Ne.symm hne)]; simp
    · intro h; exact absurd (Finset.mem_univ u2) h
  simp_rw [hsum_u3, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul, epr01Factor_norm_sq hd, one_mul]
  exact le_refl _

theorem eprGhzState_marginal_bound {d g : ℕ} (hd : 0 < d) (hg : 0 < g) :
    MarginalSpecBound (eprGhzState d g) (fun i => (eprGhzOutDims d g i : ℝ)) := by
  intro i w hw
  match i with
  | 0 => exact eprGhz_marg_0 hg w hw
  | 1 => exact eprGhz_marg_1 hg w hw
  | 2 => exact eprGhz_marg_2 hd w hw
  | 3 => exact eprGhz_marg_3 hd w hw
  | 4 => exact eprGhz_marg_4 hd w hw

/-- **Theorem D.1 Application B — Exact SEP / LOCC Bound for `K_{2,3}(d) → E_{01}(d) ⊗ GHZ_{234}(g)`**:
Any separable / LOCC protocol transforming `|K_{2,3}(d)⟩` exactly into `|E_{01}(d)⟩ ⊗ |GHZ_{234}(g)⟩`
has exact success probability bounded by:
$$p_{\mathrm{succ}} \le \min\!\left(1,\ \frac{d^4}{g^3}\right),$$
yielding `p_succ ≤ d^{-2 + o(1)}` for our Behrend stabilizer extraction `g = d^{2 - o(1)}`! -/
theorem k23_to_epr_ghz_separable_prob_le {d g : ℕ} (hd : 0 < d) (hg : 0 < g)
    {S : ℕ} (K : Fin S → ∀ i : Fin 5, Matrix (Fin (eprGhzOutDims d g i)) (Fin (k23InDims d i)) ℂ)
    (hsep : IsSeparableOp K)
    (succ : Finset (Fin S)) (θ : Fin S → ℂ) (p : Fin S → ℝ)
    (hp : ∀ s ∈ succ, p s = ‖θ s‖ ^ 2)
    (hsucc : ∀ s ∈ succ, ∀ y : Cfg (eprGhzOutDims d g),
      applyProdKraus (K s) (k23State d) y = θ s * eprGhzState d g y) :
    (∑ s ∈ succ, p s) ≤ min 1 (((d : ℝ) ^ 4) / ((g : ℝ) ^ 3)) := by
  have hD : 0 < Fintype.card (LeftCfg (k23InDims d) k23Side) := by
    rw [k23_left_card]; exact pow_pos hd 6
  have hr : ∀ i : Fin 5, 0 < (eprGhzOutDims d g i : ℝ) := by
    intro i; match i with
    | 0 => exact_mod_cast hd
    | 1 => exact_mod_cast hd
    | 2 => exact_mod_cast hg
    | 3 => exact_mod_cast hg
    | 4 => exact_mod_cast hg
  have hmain := maxEntangled_separable_postselection_prob_le k23Side (k23WireEquiv d) hD
    (epr01Factor d g) (ghz234Factor d g) (epr01Factor_norm_sq hd) (ghz234Factor_norm_sq hg)
    (fun i => (eprGhzOutDims d g i : ℝ)) hr (eprGhzState_marginal_bound hd hg)
    K hsep succ θ p hp hsucc
  have hcard : (Fintype.card (LeftCfg (k23InDims d) k23Side) : ℝ) = (d : ℝ) ^ 6 := by
    rw [k23_left_card]; push_cast; rfl
  have hprod : (∏ i : Fin 5, (eprGhzOutDims d g i : ℝ)) = (d : ℝ) ^ 2 * (g : ℝ) ^ 3 := by
    rw [Fin.prod_univ_five]; dsimp only [eprGhzOutDims]; ring
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hd)
  have hg_ne : (g : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hg)
  have hcancel : (d : ℝ) ^ 6 / ((d : ℝ) ^ 2 * (g : ℝ) ^ 3) = (d : ℝ) ^ 4 / (g : ℝ) ^ 3 := by
    field_simp [hd_ne, hg_ne]
  rwa [hcard, hprod, hcancel] at hmain

end K23Application

/-! ## 5. Constructive Strassen `h = 2, R = 7` Separation Witness (`q₂ = 8 / 875`, `r ≈ 0.7766 > 3/4`)

Machine-verifies the primary finite constructive witness of `THEOREM_D_SPECIFICATION.md` §3:
- Standard Strassen `2 × 2` matrix multiplication factors `A, B, C ∈ {0, ±1}^{4 × 7}` satisfy the
  exact `K_3(2)` tensor identity `∑_{r < 7} A_{i,r} B_{j,r} C_{k,r} = K_3(2)_{i,j,k}` (all 64 entries).
- All three factors share the **exact same Gram matrix** `A Aᵀ = B Bᵀ = C Cᵀ` with
  `5 I₄ - M Mᵀ = v₁ v₁ᵀ + 2 v₂ v₂ᵀ + (3/2) v₃ v₃ᵀ ⪰ 0` (exact Hermitian sum of squares!) and
  tight eigenvector `(1, 0, 0, 1)` achieving eigenvalue `5`, proving `‖A‖_∞ = ‖B‖_∞ = ‖C‖_∞ = √5`.
- Consequently, the normalized local contractions `F_m = (1 / √5) M_m` form a valid trace-nonincreasing
  1-branch separable operation (`IsSeparableOp`) transforming `|GHZ_7⟩` into `|K_3(2)⟩` with exact
  fidelity `1` and exact success probability `q₂ = 8 / (7 · 5³) = 8 / 875`.
- Finally, `3 / 4 < log₂ 7 / (2 (log₂ 7 - 1))` (`≈ 0.776647 > 0.75`), certifying the numeric
  rate separation above the deterministic / exact-LOCC converse ceiling `3 / 4`.
  *(Scope note: `strassen_ghz7_to_k3Two_exact_prob` and `three_fourths_lt_strassen_rate` certify
  the exact single-copy `h = 2, R = 7` separable filter `q₂ = 8 / 875` and the numeric rate
  inequality; the full asymptotic time-sharing protocol assembly `p_succ = D^{-5.301 - o(1)}`
  with Fourier-phase syndrome postselection is proved at the paper level.)* -/

section StrassenWitness

/-- First `4 × 7` Strassen factor matrix `A ∈ {0, ±1}^{4 × 7}`. -/
def strassenAInt : Fin 4 → Fin 7 → ℤ
  | 0 => ![ 1,  0,  1,  0,  1, -1,  0]
  | 1 => ![ 0,  0,  0,  0,  1,  0,  1]
  | 2 => ![ 0,  1,  0,  0,  0,  1,  0]
  | 3 => ![ 1,  1,  0,  1,  0,  0, -1]

/-- Second `4 × 7` Strassen factor matrix `B ∈ {0, ±1}^{4 × 7}`. -/
def strassenBInt : Fin 4 → Fin 7 → ℤ
  | 0 => ![ 1,  1,  0, -1,  0,  1,  0]
  | 1 => ![ 0,  0,  1,  0,  0,  1,  0]
  | 2 => ![ 0,  0,  0,  1,  0,  0,  1]
  | 3 => ![ 1,  0, -1,  0,  1,  0,  1]

/-- Third `4 × 7` Strassen factor matrix `C ∈ {0, ±1}^{4 × 7}`. -/
def strassenCInt : Fin 4 → Fin 7 → ℤ
  | 0 => ![ 1,  0,  0,  1, -1,  0,  1]
  | 1 => ![ 0,  1,  0,  1,  0,  0,  0]
  | 2 => ![ 0,  0,  1,  0,  1,  0,  0]
  | 3 => ![ 1, -1,  1,  0,  0,  1,  0]

/-- Indexed family `(A, B, C)` of integer Strassen factors on `Fin 3`. -/
def strassenInt : Fin 3 → Fin 4 → Fin 7 → ℤ
  | 0 => strassenAInt
  | 1 => strassenBInt
  | 2 => strassenCInt

/-- Indicator of the `2 × 2` matrix multiplication / `K_3(2)` EPR-triangle tensor on `(Fin 4)³`:
vertex 0 holds `(a, b)`, vertex 1 holds `(b, c)`, vertex 2 holds `(c, a)`. -/
def k3TwoIndicator (i j k : Fin 4) : ℤ :=
  if i.val % 2 = j.val / 2 ∧ j.val % 2 = k.val / 2 ∧ k.val % 2 = i.val / 2 then 1 else 0

/-- **Exact Strassen Rank-7 Identity**: `∑_{r < 7} A_{i,r} B_{j,r} C_{k,r} = K_3(2)_{i,j,k}`
across all 64 tensor entries (kernel-verified by `decide`, zero `native_decide`). -/
theorem strassen_k3Two_int_eq :
    ∀ i j k : Fin 4,
      (∑ r : Fin 7, strassenAInt i r * strassenBInt j r * strassenCInt k r) =
        k3TwoIndicator i j k := by
  decide

/-- Real quadratic form bound `∑_r (∑_i M_{i,r} x_i)² ≤ 5 ∑_i x_i²` for `M ∈ {A, B, C}`
via the exact 3-term sum-of-squares certificate
`5 ‖x‖² - ‖Mᵀ x‖² = (x₀ - x₁ + x₂ - x₃)² + 2 (x₁ + x₂/2)² + (3/2) x₂² ≥ 0`. -/
private lemma strassen_real_gram_le (m : Fin 3) (x : Fin 4 → ℝ) :
    (∑ r : Fin 7, (∑ i : Fin 4, (strassenInt m i r : ℝ) * x i) ^ 2) ≤
      5 * ∑ i : Fin 4, (x i) ^ 2 := by
  have hid : 5 * (∑ i : Fin 4, (x i) ^ 2) -
      (∑ r : Fin 7, (∑ i : Fin 4, (strassenInt m i r : ℝ) * x i) ^ 2) =
      (x 0 - x 1 + x 2 - x 3) ^ 2 + 2 * (x 1 + x 2 / 2) ^ 2 + (3 / 2) * (x 2) ^ 2 := by
    fin_cases m <;>
      simp [strassenInt, strassenAInt, strassenBInt, strassenCInt, Fin.sum_univ_four, Fin.sum_univ_succ] <;>
      ring
  nlinarith [sq_nonneg (x 0 - x 1 + x 2 - x 3), sq_nonneg (x 1 + x 2 / 2), sq_nonneg (x 2)]

/-- **Exact Hermitian Gram Bound (`M Mᴴ ⪯ 5 I₄`) over `ℂ`**:
for all `m ∈ {0, 1, 2}` and all `z : Fin 4 → ℂ`, `‖M_mᴴ z‖² ≤ 5 ‖z‖²`. -/
theorem strassen_adjoint_norm_sq_le (m : Fin 3) (z : Fin 4 → ℂ) :
    (∑ r : Fin 7, ‖∑ i : Fin 4, (strassenInt m i r : ℂ) * z i‖ ^ 2) ≤
      5 * ∑ i : Fin 4, ‖z i‖ ^ 2 := by
  have hre : ∀ r : Fin 7,
      (∑ i : Fin 4, (strassenInt m i r : ℂ) * z i).re =
        ∑ i : Fin 4, (strassenInt m i r : ℝ) * (z i).re := by
    intro r; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (strassenInt m i r : ℂ) = ((strassenInt m i r : ℝ) : ℂ) by norm_cast,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have him : ∀ r : Fin 7,
      (∑ i : Fin 4, (strassenInt m i r : ℂ) * z i).im =
        ∑ i : Fin 4, (strassenInt m i r : ℝ) * (z i).im := by
    intro r; rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (strassenInt m i r : ℂ) = ((strassenInt m i r : ℝ) : ℂ) by norm_cast,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hsplit : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hsplit, hre, him, Finset.sum_add_distrib]
  have hr := strassen_real_gram_le m (fun i => (z i).re)
  have hi := strassen_real_gram_le m (fun i => (z i).im)
  linarith

/-- **Tightness of `‖M_m‖_∞ = √5`**: for all three factors `A, B, C`, the eigenvector
`z = (1, 0, 0, 1)` attains `‖M_mᴴ z‖² = 5 ‖z‖² = 10`. -/
theorem strassen_adjoint_norm_sq_tight (m : Fin 3) :
    let z : Fin 4 → ℂ := ![1, 0, 0, 1]
    (∑ r : Fin 7, ‖∑ i : Fin 4, (strassenInt m i r : ℂ) * z i‖ ^ 2) =
      5 * ∑ i : Fin 4, ‖z i‖ ^ 2 := by
  intro z
  have hsplit : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  fin_cases m <;>
    simp [z, strassenInt, strassenAInt, strassenBInt, strassenCInt,
      Fin.sum_univ_four, Fin.sum_univ_succ, hsplit] <;>
    norm_num

/-- **Forward Operator Norm Bound (`‖M_m x‖² ≤ 5 ‖x‖²` for all `x : Fin 7 → ℂ`)**:
deduced directly from `strassen_adjoint_norm_sq_le` by Cauchy–Schwarz on `z = M_m x`. -/
theorem strassen_forward_norm_sq_le (m : Fin 3) (x : Fin 7 → ℂ) :
    (∑ i : Fin 4, ‖∑ r : Fin 7, (strassenInt m i r : ℂ) * x r‖ ^ 2) ≤
      5 * ∑ r : Fin 7, ‖x r‖ ^ 2 := by
  let z : Fin 4 → ℂ := fun i => ∑ r : Fin 7, (strassenInt m i r : ℂ) * x r
  set S : ℝ := ∑ i : Fin 4, ‖z i‖ ^ 2
  by_cases hS0 : S = 0
  · change S ≤ 5 * ∑ r : Fin 7, ‖x r‖ ^ 2
    rw [hS0]; positivity
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
  have hswap : ((S : ℝ) : ℂ) =
      ∑ r : Fin 7, (∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)) * x r := by
    dsimp only [S]
    rw [Complex.ofReal_sum]
    have hL : ∀ i : Fin 4, ((‖z i‖ ^ 2 : ℝ) : ℂ) = star (z i) * z i := fun i =>
      (star_mul_self_eq_norm_sq _).symm
    simp_rw [hL]
    calc ∑ i : Fin 4, star (z i) * z i
        = ∑ i : Fin 4, ∑ r : Fin 7, ((strassenInt m i r : ℂ) * star (z i)) * x r := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rhs; dsimp only [z]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin 7, (∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)) * x r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul ..).symm
  have hcs : S ^ 2 ≤
      (∑ r : Fin 7, ‖∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)‖ ^ 2) *
        (∑ r : Fin 7, ‖x r‖ ^ 2) := by
    have h1 : S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]
    calc S ^ 2
        = ‖∑ r : Fin 7, (∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)) * x r‖ ^ 2 := by
          rw [← hswap, ← h1]
      _ ≤ (∑ r : Fin 7, ‖∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)‖ * ‖x r‖) ^ 2 := by
          have htri : ‖∑ r : Fin 7, (∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)) * x r‖ ≤
              ∑ r : Fin 7, ‖∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)‖ * ‖x r‖ := by
            simpa [norm_mul] using norm_sum_le Finset.univ
              (fun r : Fin 7 => (∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)) * x r)
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ r : Fin 7, ‖∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)‖ ^ 2) *
            (∑ r : Fin 7, ‖x r‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hadj := strassen_adjoint_norm_sq_le m (fun i => star (z i))
  have hstar_norm : (∑ i : Fin 4, ‖star (z i)‖ ^ 2) = S := by
    simp only [norm_star_eq]; rfl
  rw [hstar_norm] at hadj
  have hcomb : S * S ≤ S * (5 * ∑ r : Fin 7, ‖x r‖ ^ 2) := by
    calc S * S = S ^ 2 := (sq S).symm
      _ ≤ (∑ r : Fin 7, ‖∑ i : Fin 4, (strassenInt m i r : ℂ) * star (z i)‖ ^ 2) *
            (∑ r : Fin 7, ‖x r‖ ^ 2) := hcs
      _ ≤ (5 * S) * (∑ r : Fin 7, ‖x r‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hadj (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = S * (5 * ∑ r : Fin 7, ‖x r‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hcomb hS_pos

/-- Normalized Strassen local contraction operators `F_m = (1 / √5) M_m : ℂ^7 → ℂ^4`. -/
noncomputable def strassenKraus : ∀ _m : Fin 3, Matrix (Fin 4) (Fin 7) ℂ :=
  fun m i r => ((Real.sqrt 5)⁻¹ : ℂ) * (strassenInt m i r : ℂ)

/-- Each Strassen local filter `F_m` is a contraction (`‖F_m x‖² ≤ ‖x‖²`). -/
theorem strassenKraus_contraction (m : Fin 3) (x : Fin 7 → ℂ) :
    (∑ i : Fin 4, ‖∑ r : Fin 7, strassenKraus m i r * x r‖ ^ 2) ≤
      ∑ r : Fin 7, ‖x r‖ ^ 2 := by
  have hpull : ∀ i : Fin 4,
      ‖∑ r : Fin 7, strassenKraus m i r * x r‖ ^ 2 =
        (5 : ℝ)⁻¹ * ‖∑ r : Fin 7, (strassenInt m i r : ℂ) * x r‖ ^ 2 := by
    intro i
    have hsum : (∑ r : Fin 7, strassenKraus m i r * x r) =
        ((Real.sqrt 5)⁻¹ : ℂ) * ∑ r : Fin 7, (strassenInt m i r : ℂ) * x r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by dsimp only [strassenKraus]; ring
    rw [hsum, norm_mul, mul_pow, norm_inv_sqrt_real_sq (by norm_num)]
  simp_rw [hpull, ← Finset.mul_sum]
  have hbd := strassen_forward_norm_sq_le m x
  nlinarith

/-- The 1-branch separable operation `K 0 = (F_0, F_1, F_2)` is trace-nonincreasing (`IsSeparableOp`). -/
theorem strassenKraus_isSeparableOp :
    IsSeparableOp (din := fun _ : Fin 3 => 7) (dout := fun _ : Fin 3 => 4) (S := 1)
      (fun _ => strassenKraus) := by
  intro φ
  rw [Fin.sum_univ_one]
  -- Apply the single-site contraction bound sequentially on sites 0, 1, 2:
  let eOut : Cfg (fun _ : Fin 3 => 4) ≃ Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun y => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let eIn : Cfg (fun _ : Fin 3 => 7) ≃ Fin 7 × Fin 7 × Fin 7 :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let g1 : Fin 4 → Fin 7 → Fin 7 → ℂ := fun y0 x1 x2 =>
    ∑ x0 : Fin 7, strassenKraus 0 y0 x0 * φ (eIn.symm (x0, x1, x2))
  let g2 : Fin 4 → Fin 4 → Fin 7 → ℂ := fun y0 y1 x2 =>
    ∑ x1 : Fin 7, strassenKraus 1 y1 x1 * g1 y0 x1 x2
  -- Direct step-by-step contraction via clean factorized sums:
  rw [← Equiv.sum_comp eOut.symm, ← Equiv.sum_comp eIn.symm]
  simp only [Fintype.sum_prod_type]
  have hmatch : ∀ y0 y1 y2 : Fin 4,
      applyProdKraus strassenKraus φ (eOut.symm (y0, y1, y2)) =
        ∑ x2 : Fin 7, strassenKraus 2 y2 x2 * g2 y0 y1 x2 := by
    intro y0 y1 y2
    unfold applyProdKraus
    rw [← Equiv.sum_comp eIn.symm]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_three]
    have hrhs : (∑ x2 : Fin 7, strassenKraus 2 y2 x2 * g2 y0 y1 x2) =
        ∑ x0 : Fin 7, ∑ x1 : Fin 7, ∑ x2 : Fin 7,
          strassenKraus 0 y0 x0 * strassenKraus 1 y1 x1 * strassenKraus 2 y2 x2 *
            φ (eIn.symm (x0, x1, x2)) := by
      dsimp only [g2, g1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ x1 : Fin 7, ∑ x0 : Fin 7, ∑ x2 : Fin 7,
        strassenKraus 2 y2 x2 * (strassenKraus 1 y1 x1 * (strassenKraus 0 y0 x0 * φ (eIn.symm (x0, x1, x2)))))
      · refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
          Finset.sum_congr rfl fun x2 _ => by ring
    rw [hrhs]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun x2 _ => rfl
  simp_rw [hmatch]
  have hstep2 :
      (∑ y0 : Fin 4, ∑ y1 : Fin 4, ∑ y2 : Fin 4, ‖∑ x2 : Fin 7, strassenKraus 2 y2 x2 * g2 y0 y1 x2‖ ^ 2) ≤
      ∑ y0 : Fin 4, ∑ y1 : Fin 4, ∑ x2 : Fin 7, ‖g2 y0 y1 x2‖ ^ 2 :=
    Finset.sum_le_sum fun y0 _ => Finset.sum_le_sum fun y1 _ =>
      strassenKraus_contraction 2 (fun x2 => g2 y0 y1 x2)
  have hstep1 :
      (∑ y0 : Fin 4, ∑ y1 : Fin 4, ∑ x2 : Fin 7, ‖g2 y0 y1 x2‖ ^ 2) ≤
      ∑ y0 : Fin 4, ∑ x2 : Fin 7, ∑ x1 : Fin 7, ‖g1 y0 x1 x2‖ ^ 2 := by
    refine Finset.sum_le_sum fun y0 _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x2 _ => strassenKraus_contraction 1 (fun x1 => g1 y0 x1 x2)
  have hstep0 :
      (∑ y0 : Fin 4, ∑ x2 : Fin 7, ∑ x1 : Fin 7, ‖g1 y0 x1 x2‖ ^ 2) ≤
      ∑ x0 : Fin 7, ∑ x1 : Fin 7, ∑ x2 : Fin 7, ‖φ (eIn.symm (x0, x1, x2))‖ ^ 2 := by
    calc (∑ y0 : Fin 4, ∑ x2 : Fin 7, ∑ x1 : Fin 7, ‖g1 y0 x1 x2‖ ^ 2)
        = ∑ x1 : Fin 7, ∑ x2 : Fin 7, ∑ y0 : Fin 4, ‖g1 y0 x1 x2‖ ^ 2 := by
          rw [Finset.sum_comm]
          trans (∑ x2 : Fin 7, ∑ x1 : Fin 7, ∑ y0 : Fin 4, ‖g1 y0 x1 x2‖ ^ 2)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ ≤ ∑ x1 : Fin 7, ∑ x2 : Fin 7, ∑ x0 : Fin 7, ‖φ (eIn.symm (x0, x1, x2))‖ ^ 2 :=
          Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun x2 _ =>
            strassenKraus_contraction 0 (fun x0 => φ (eIn.symm (x0, x1, x2)))
      _ = ∑ x0 : Fin 7, ∑ x1 : Fin 7, ∑ x2 : Fin 7, ‖φ (eIn.symm (x0, x1, x2))‖ ^ 2 := by
          rw [Finset.sum_comm]
          trans (∑ x2 : Fin 7, ∑ x0 : Fin 7, ∑ x1 : Fin 7, ‖φ (eIn.symm (x0, x1, x2))‖ ^ 2)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  linarith

/-- Normalized 3-party `|GHZ_7⟩ = 7^{-1/2} ∑_{r < 7} |r, r, r⟩`. -/
noncomputable def ghz7State : Cfg (fun _ : Fin 3 => 7) → ℂ :=
  fun x => if x 0 = x 1 ∧ x 1 = x 2 then ((Real.sqrt 7)⁻¹ : ℂ) else 0

/-- Normalized 3-party `|K_3(2)⟩ = 8^{-1/2} ∑_{a,b,c < 2} |(a,b), (b,c), (c,a)⟩`. -/
noncomputable def k3TwoState : Cfg (fun _ : Fin 3 => 4) → ℂ :=
  fun y => ((Real.sqrt 8)⁻¹ : ℂ) * (k3TwoIndicator (y 0) (y 1) (y 2) : ℂ)

theorem ghz7State_norm_sq : ∑ x : Cfg (fun _ : Fin 3 => 7), ‖ghz7State x‖ ^ 2 = 1 := by
  let eIn : Cfg (fun _ : Fin 3 => 7) ≃ Fin 7 × Fin 7 × Fin 7 :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp eIn.symm]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ u : Fin 7,
      (∑ v : Fin 7, ∑ w : Fin 7, ‖ghz7State (eIn.symm (u, v, w))‖ ^ 2) = (7 : ℝ)⁻¹ := by
    intro u
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · dsimp only [ghz7State, eIn]; rw [if_pos ⟨rfl, rfl⟩]; exact norm_inv_sqrt_real_sq (by norm_num)
      · intro w _ hwu; dsimp only [ghz7State, eIn]; rw [if_neg (fun h => hwu h.2.symm)]; simp
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro v _ hvu
      exact Finset.sum_eq_zero fun w _ => by
        dsimp only [ghz7State, eIn]; rw [if_neg (fun h => hvu h.1.symm)]; simp
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem k3TwoState_norm_sq : ∑ y : Cfg (fun _ : Fin 3 => 4), ‖k3TwoState y‖ ^ 2 = 1 := by
  let eOut : Cfg (fun _ : Fin 3 => 4) ≃ Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun y => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp eOut.symm]
  simp only [Fintype.sum_prod_type]
  have hcnt : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (k3TwoIndicator i j k) ^ 2) = (8 : ℤ) := by
    decide
  have hterm : ∀ i j k : Fin 4,
      ‖k3TwoState (eOut.symm (i, j, k))‖ ^ 2 = (8 : ℝ)⁻¹ * (((k3TwoIndicator i j k) ^ 2 : ℤ) : ℝ) := by
    intro i j k
    change ‖((Real.sqrt 8)⁻¹ : ℂ) * (k3TwoIndicator i j k : ℂ)‖ ^ 2 = _
    rw [norm_mul, mul_pow, norm_inv_sqrt_real_sq (by norm_num)]
    congr 1
    rw [show (k3TwoIndicator i j k : ℂ) = (((k3TwoIndicator i j k : ℤ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast; rfl
  simp_rw [hterm, ← Finset.mul_sum]
  have hcast : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (((k3TwoIndicator i j k) ^ 2 : ℤ) : ℝ)) = 8 := by
    exact_mod_cast hcnt
  rw [hcast]; norm_num

/-- **Constructive Strassen `|GHZ_7⟩ → |K_3(2)⟩` Exact Postselection Protocol (`q₂ = 8 / 875`)**:
The valid separable contraction `strassenKraus` maps the unit state `|GHZ_7⟩` with exact fidelity `1`
and exact probability `p = 8 / 875` onto the unit state `|K_3(2)⟩`! -/
theorem strassen_ghz7_to_k3Two_exact_prob :
    let θ : ℂ := ((Real.sqrt (8 / 875)) : ℂ)
    IsSeparableOp (din := fun _ : Fin 3 => 7) (dout := fun _ : Fin 3 => 4) (S := 1)
      (fun _ => strassenKraus) ∧
    ‖θ‖ ^ 2 = (8 : ℝ) / 875 ∧
    ∀ y : Cfg (fun _ : Fin 3 => 4),
      applyProdKraus strassenKraus ghz7State y = θ * k3TwoState y := by
  intro θ
  refine ⟨strassenKraus_isSeparableOp, ?_, ?_⟩
  · dsimp only [θ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num)]
  · intro y
    let eIn : Cfg (fun _ : Fin 3 => 7) ≃ Fin 7 × Fin 7 × Fin 7 :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    unfold applyProdKraus
    rw [← Equiv.sum_comp eIn.symm]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_three]
    have hdiag : ∀ r : Fin 7,
        (∑ s : Fin 7, ∑ t : Fin 7,
          strassenKraus 0 (y 0) (eIn.symm (r, s, t) 0) *
            strassenKraus 1 (y 1) (eIn.symm (r, s, t) 1) *
            strassenKraus 2 (y 2) (eIn.symm (r, s, t) 2) *
            ghz7State (eIn.symm (r, s, t))) =
        (((Real.sqrt 5)⁻¹ : ℂ) ^ 3 * ((Real.sqrt 7)⁻¹ : ℂ)) *
          ((strassenAInt (y 0) r * strassenBInt (y 1) r * strassenCInt (y 2) r : ℤ) : ℂ) := by
      intro r
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · change strassenKraus 0 (y 0) r * strassenKraus 1 (y 1) r * strassenKraus 2 (y 2) r *
            (if r = r ∧ r = r then ((Real.sqrt 7)⁻¹ : ℂ) else 0) = _
          dsimp only [strassenKraus, strassenInt]
          rw [if_pos ⟨rfl, rfl⟩]; push_cast; ring
        · intro t _ htr
          change strassenKraus 0 (y 0) r * strassenKraus 1 (y 1) r * strassenKraus 2 (y 2) t *
            (if r = r ∧ r = t then ((Real.sqrt 7)⁻¹ : ℂ) else 0) = 0
          rw [if_neg (fun h => htr h.2.symm), mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro s _ hsr
        exact Finset.sum_eq_zero fun t _ => by
          change strassenKraus 0 (y 0) r * strassenKraus 1 (y 1) s * strassenKraus 2 (y 2) t *
            (if r = s ∧ s = t then ((Real.sqrt 7)⁻¹ : ℂ) else 0) = 0
          rw [if_neg (fun h => hsr h.1.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    simp_rw [hdiag, ← Finset.mul_sum]
    have hint : (∑ r : Fin 7, ((strassenAInt (y 0) r * strassenBInt (y 1) r * strassenCInt (y 2) r : ℤ) : ℂ)) =
        (k3TwoIndicator (y 0) (y 1) (y 2) : ℂ) := by
      rw [← Int.cast_sum, strassen_k3Two_int_eq (y 0) (y 1) (y 2)]
    rw [hint]
    dsimp only [θ, k3TwoState]
    have hscalar : ((Real.sqrt 5)⁻¹ : ℂ) ^ 3 * ((Real.sqrt 7)⁻¹ : ℂ) =
        ((Real.sqrt (8 / 875)) : ℂ) * ((Real.sqrt 8)⁻¹ : ℂ) := by
      have hreal : (Real.sqrt 5)⁻¹ ^ 3 * (Real.sqrt 7)⁻¹ =
          Real.sqrt (8 / 875) * (Real.sqrt 8)⁻¹ := by
        have h1 : 0 ≤ (Real.sqrt 5)⁻¹ ^ 3 * (Real.sqrt 7)⁻¹ := by positivity
        have h2 : 0 ≤ Real.sqrt (8 / 875) * (Real.sqrt 8)⁻¹ := by positivity
        have hsq : ((Real.sqrt 5)⁻¹ ^ 3 * (Real.sqrt 7)⁻¹) ^ 2 =
            (Real.sqrt (8 / 875) * (Real.sqrt 8)⁻¹) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, inv_pow, inv_pow, inv_pow,
              show (3 * 2 : ℕ) = 2 * 3 by norm_num, pow_mul,
              Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [sq_nonneg ((Real.sqrt 5)⁻¹ ^ 3 * (Real.sqrt 7)⁻¹ -
          Real.sqrt (8 / 875) * (Real.sqrt 8)⁻¹)]
      exact_mod_cast hreal
    rw [hscalar, mul_assoc]

/-- **Strict Asymptotic Rate Separation Above the `3 / 4` LOCC Converse Ceiling**:
For Strassen's `2 × 2` rank-7 algorithm (`τ = log₂ 7`), the polynomial-postselection rate
`r_Strassen = log₂ 7 / (2 (log₂ 7 - 1)) ≈ 0.776647` strictly exceeds `R_LOCC,exact = 3 / 4`! -/
theorem three_fourths_lt_strassen_rate :
    (3 : ℝ) / 4 < Real.logb 2 7 / (2 * (Real.logb 2 7 - 1)) := by
  have hlog_gt1 : (1 : ℝ) < Real.logb 2 7 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hlog_lt3 : Real.logb 2 7 < 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have hden_pos : 0 < 2 * (Real.logb 2 7 - 1) := by linarith
  rw [div_lt_div_iff₀ (by norm_num) hden_pos]
  linarith

end StrassenWitness

end LOCCPostselection

end HyperbolicTensorSpectrum
