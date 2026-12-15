import HyperbolicTensorSpectrum.SiteTensor
import HyperbolicTensorSpectrum.MetricGeometry
import HyperbolicTensorSpectrum.UnboundedBeyondCut
import HyperbolicTensorSpectrum.LaminarMonotonicity
import HyperbolicTensorSpectrum.LaminarCroftonStrassen
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Scaled Characteristic-2 Hub-Routing Undercut on `hypEquilateral4 ⊂ ℍ²`

Machine-verifies the scaled characteristic-2 theorem:
Over ANY field `k` of characteristic 2 (e.g. `ZMod 2`), on the 4-point hyperbolic configuration
`hypEquilateral4 = {p₀, p₁, p₂, O} ⊂ ℍ²` at circumradius `R = 4 ln 2`, the 3-party abelian
subgroup code `C₂ = {(a,b,c) ∈ 𝔽₂³ : a + b + c = 0}` strictly undercuts the GHZ / Crofton value
`(3/2) * L` via center-routing through `O`.

Important geometric scope:
Because `0 < hypL < 2 * hypR` (`hypL_lt_two_hypR`), the 4-point metric on `{p₀, p₁, p₂, O}` is
isometric to a 4-leaf weighted star tree (leg weights `w = hypL/2` on `{0,1,2}` and
`u = hypR - hypL/2` on `{3}`, total scale `c = hypR + hypL > 0`). Thus `hmatch` is non-vacuously
realized over EVERY field `k` (`hypEquilateral4_scaled_spectralPoint_exists`), AND this theorem
establishes a scaled hub-routing undercut on the non-monomial char-2 code `T_{C₂}` (valid
identically in trees), NOT a specifically hyperbolic non-realizability obstruction.

Main results (0 `sorry`, ZERO numerical approximations):
1. `codeC2Pad_equiv_w3Pad`: Over ANY field `k` of characteristic 2 (including `ZMod 2`),
   the 3-party abelian subgroup code `T_{C_2}` (padded onto `Fin 4` with trivial leg at site `3`)
   is explicitly `GL₂(k)³`-equivalent (`≈ₜ`) to `W₃ = |100⟩ + |010⟩ + |001⟩`.
2. `w3Pad_center_routing_price_bound` & `w3Pad_scaled_center_routing_price_bound`: Over EVERY
   field `k`, for ANY `c > 0` and `F : SpectralPoint k (Fin 4)` with
   `scaledPrice F c (wireTensor k 3 j 2) ≤ R` (`j ∈ {0, 1, 2}`, `0 ≤ R`), type-block routing
   through site `3` gives:
   `scaledPrice F c (w3Pad k) ≤ R * log₂(27 / 4) = 3 R * h₂(1 / 3)`.
3. `hypEquilateral4`: Concrete equilateral triangle `{p₀, p₁, p₂}` plus its hyperbolic
   circumcenter `O` inside our Lorentz hyperboloid model `HyperbolicSpace 2` (`MetricGeometry.lean`)
   at circumradius `R = 4 ln 2`, with exact distances `hypDist O p_i = R`, `hypDist p_i p_j = L`,
   and `hypL_lt_two_hypR : hypL < 2 * hypR`.
4. **`hyperbolic_char2_crofton_no_go`**: Over ANY field `k` of characteristic 2, ANY `(c > 0, F)`
   whose scaled wire distances match `hypEquilateral4 ⊂ ℍ²` satisfies
   `scaledPrice F c (codeC2Pad k) ≤ hypR * log₂(27 / 4) < (3 / 2) * hypL`.
5. **`hypEquilateral4_scaled_spectralPoint_exists`** & **`hypEquilateral4_char2_nonvacuous_strict_gap`**:
   Explicit non-vacuity witness `(c > 0, F)` over every field `k` (and char 2) satisfying ALL 16
   wire equations of `hmatch`, `scaledPrice F c (ghzTensor k {0, 1, 2} 2) = (3 / 2) * hypL`, and
   `scaledPrice F c (codeC2Pad k) ≤ hypR * log₂(27 / 4) < scaledPrice F c (ghzTensor k {0, 1, 2} 2)`.
-/

open scoped BigOperators
open HyperbolicTensorSpectrum.SiteTensor
open HyperbolicTensorSpectrum.LaminarMonotonicity
open HyperbolicTensorSpectrum.HyperbolicSpace

namespace HyperbolicTensorSpectrum

namespace HyperbolicCharPNoGo

/-! ### 1. Exact `GL₂(𝔽₂)³`-Equivalence `T_{C_2} ≈ₜ W₃` in Characteristic 2 -/

section Char2Equiv

variable (k : Type*) [Field k]

/-- Padded 3-party abelian subgroup code `C₂ = {(a,b,c) ∈ 𝔽₂³ : a + b + c = 0}` on sites `{0,1,2}`
with trivial 1D leg at circumcenter site `3`. -/
def codeC2Pad : SiteTensor k (Fin 4) where
  dims j := if j = 3 then 1 else 2
  coeff idx :=
    if ((idx 0).val + (idx 1).val + (idx 2).val) % 2 = 0 then 1 else 0

/-- Padded 3-qubit `W₃ = |100⟩ + |010⟩ + |001⟩` tensor on sites `{0,1,2}` with trivial 1D leg at `3`. -/
def w3Pad : SiteTensor k (Fin 4) where
  dims j := if j = 3 then 1 else 2
  coeff idx :=
    if (idx 0).val + (idx 1).val + (idx 2).val = 1 then 1 else 0

theorem w3Pad_not_isZero : ¬ (w3Pad k).IsZero := by
  intro hz
  let idx0 : ∀ j : Fin 4, Fin ((w3Pad k).dims j) := fun j =>
    match j with
    | ⟨0, _⟩ => ⟨1, Nat.lt_succ_self 1⟩
    | ⟨1, _⟩ => ⟨0, Nat.zero_lt_two⟩
    | ⟨2, _⟩ => ⟨0, Nat.zero_lt_two⟩
    | ⟨3, _⟩ => ⟨0, Nat.one_pos⟩
  have h1 : (w3Pad k).coeff idx0 = 1 := by simp [w3Pad, idx0]
  have h0 := hz idx0
  rw [h1] at h0
  exact one_ne_zero h0

/-- Over ANY field `k` of characteristic 2, `codeC2Pad k ≈ₜ w3Pad k` via explicit `GL₂(𝔽₂)³` maps:
`A₀ = [[0,1],[1,1]]`, `A₁ = A₂ = [[1,0],[1,1]]`, inverse `B₀ = [[1,1],[1,0]]`, `B₁ = B₂ = A₁`! -/
theorem codeC2Pad_equiv_w3Pad [CharP k 2] : codeC2Pad k ≈ₜ w3Pad k := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hfin1 : ∀ x : Fin ((codeC2Pad k).dims 3), x = ⟨0, Nat.one_pos⟩ := fun x => by
    apply Fin.ext; have := x.isLt; dsimp [codeC2Pad] at this ⊢; omega
  have hfin1' : ∀ x : Fin ((w3Pad k).dims 3), x = ⟨0, Nat.one_pos⟩ := fun x => by
    apply Fin.ext; have := x.isLt; dsimp [w3Pad] at this ⊢; omega
  constructor
  · -- `codeC2Pad ≤ₜ w3Pad` via `B₀ = [[1,1],[1,0]]`, `B₁ = B₂ = [[1,0],[1,1]]`, `B₃ = [[1]]`!
    refine ⟨fun j r c =>
      match j with
      | ⟨0, _⟩ => if r.val = 1 ∧ c.val = 1 then 0 else 1
      | ⟨1, _⟩ | ⟨2, _⟩ => if r.val = 0 ∧ c.val = 1 then 0 else 1
      | ⟨3, _⟩ => 1, fun idx => ?_⟩
    -- Unroll the finite sum over `Fin 2 × Fin 2 × Fin 2 × Fin 1`!
    let e4 : (∀ j : Fin 4, Fin ((w3Pad k).dims j)) ≃ Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun p j => match j with
          | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2 | ⟨3, _⟩ => ⟨0, Nat.one_pos⟩
        left_inv := fun f => by
          funext j; fin_cases j <;> try rfl
          exact (hfin1' (f 3)).symm
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e4 _ (fun p : Fin 2 × Fin 2 × Fin 2 =>
      (if (idx 0).val = 1 ∧ p.1.val = 1 then (0 : k) else 1) *
      (if (idx 1).val = 0 ∧ p.2.1.val = 1 then (0 : k) else 1) *
      (if (idx 2).val = 0 ∧ p.2.2.val = 1 then (0 : k) else 1) *
      (if p.1.val + p.2.1.val + p.2.2.val = 1 then (1 : k) else 0)) (fun f => by
        rw [Fin.prod_univ_four]
        simp only [mul_one]
        rfl)]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, codeC2Pad]
    have h0 : idx 0 = ⟨0, Nat.zero_lt_two⟩ ∨ idx 0 = ⟨1, Nat.lt_succ_self 1⟩ := by
      have hlt : (idx 0).val < 2 := (idx 0).isLt
      by_cases hv : (idx 0).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by dsimp; omega)
    have h1 : idx 1 = ⟨0, Nat.zero_lt_two⟩ ∨ idx 1 = ⟨1, Nat.lt_succ_self 1⟩ := by
      have hlt : (idx 1).val < 2 := (idx 1).isLt
      by_cases hv : (idx 1).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by dsimp; omega)
    have h2i : idx 2 = ⟨0, Nat.zero_lt_two⟩ ∨ idx 2 = ⟨1, Nat.lt_succ_self 1⟩ := by
      have hlt : (idx 2).val < 2 := (idx 2).isLt
      by_cases hv : (idx 2).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by dsimp; omega)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2i with h2i | h2i <;>
      rw [h0, h1, h2i] <;> norm_num <;>
      linear_combination -h2
  · -- `w3Pad ≤ₜ codeC2Pad` via `A₀ = [[0,1],[1,1]]`, `A₁ = A₂ = [[1,0],[1,1]]`, `A₃ = [[1]]`!
    refine ⟨fun j r c =>
      match j with
      | ⟨0, _⟩ => if r.val = 0 ∧ c.val = 0 then 0 else 1
      | ⟨1, _⟩ | ⟨2, _⟩ => if r.val = 0 ∧ c.val = 1 then 0 else 1
      | ⟨3, _⟩ => 1, fun idx => ?_⟩
    let e4 : (∀ j : Fin 4, Fin ((codeC2Pad k).dims j)) ≃ Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun p j => match j with
          | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2 | ⟨3, _⟩ => ⟨0, Nat.one_pos⟩
        left_inv := fun f => by
          funext j; fin_cases j <;> try rfl
          exact (hfin1 (f 3)).symm
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e4 _ (fun p : Fin 2 × Fin 2 × Fin 2 =>
      (if (idx 0).val = 0 ∧ p.1.val = 0 then (0 : k) else 1) *
      (if (idx 1).val = 0 ∧ p.2.1.val = 1 then (0 : k) else 1) *
      (if (idx 2).val = 0 ∧ p.2.2.val = 1 then (0 : k) else 1) *
      (if (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0 then (1 : k) else 0)) (fun f => by
        rw [Fin.prod_univ_four]
        simp only [mul_one]
        rfl)]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, w3Pad]
    have h0 : idx 0 = ⟨0, Nat.zero_lt_two⟩ ∨ idx 0 = ⟨1, Nat.lt_succ_self 1⟩ := by
      have hlt : (idx 0).val < 2 := (idx 0).isLt
      by_cases hv : (idx 0).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by dsimp; omega)
    have h1 : idx 1 = ⟨0, Nat.zero_lt_two⟩ ∨ idx 1 = ⟨1, Nat.lt_succ_self 1⟩ := by
      have hlt : (idx 1).val < 2 := (idx 1).isLt
      by_cases hv : (idx 1).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by dsimp; omega)
    have h2i : idx 2 = ⟨0, Nat.zero_lt_two⟩ ∨ idx 2 = ⟨1, Nat.lt_succ_self 1⟩ := by
      have hlt : (idx 2).val < 2 := (idx 2).isLt
      by_cases hv : (idx 2).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by dsimp; omega)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2i with h2i | h2i <;>
      rw [h0, h1, h2i] <;> norm_num <;>
      first | linear_combination -h2 | linear_combination h2 | linear_combination -2 * h2

end Char2Equiv

/-! ### 2. Type-Block Center-Routing Bound `H(W₃) ≤ R * log₂(27/4)` (Every Field `k`) -/

section CenterRouting

variable {k : Type*} [Field k]

/-- Exact 3-line binomial inequality: if `a + b + c = n`, then
`(n.choose a) * (n.choose b) * (n.choose c) ≤ (27 / 4)^n`! -/
theorem choose_triple_le (n a b c : ℕ) (habc : a + b + c = n) :
    (n.choose a : ℝ) * (n.choose b : ℝ) * (n.choose c : ℝ) ≤ ((27 : ℝ) / 4) ^ n := by
  have hsingle : ∀ m : ℕ, m ≤ n → (n.choose m : ℝ) * ((1 : ℝ) / 2) ^ m ≤ ((3 : ℝ) / 2) ^ n := by
    intro m hm
    have hpow : ((3 : ℝ) / 2) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((1 : ℝ) / 2) ^ i := by
      have h1 : ((3 : ℝ) / 2) ^ n = ((1 : ℝ) / 2 + 1) ^ n := by norm_num
      rw [h1, add_pow]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpow]
    exact Finset.single_le_sum (f := fun i => (n.choose i : ℝ) * ((1 : ℝ) / 2) ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have ha := hsingle a (by omega)
  have hb := hsingle b (by omega)
  have hc := hsingle c (by omega)
  have hprod :
      ((n.choose a : ℝ) * ((1 : ℝ) / 2) ^ a) *
      ((n.choose b : ℝ) * ((1 : ℝ) / 2) ^ b) *
      ((n.choose c : ℝ) * ((1 : ℝ) / 2) ^ c) ≤
      ((3 : ℝ) / 2) ^ n * ((3 : ℝ) / 2) ^ n * ((3 : ℝ) / 2) ^ n := by
    have h1 := mul_le_mul ha hb (by positivity) (by positivity)
    exact mul_le_mul h1 hc (by positivity) (by positivity)
  have hhalf : ((1 : ℝ) / 2) ^ a * ((1 : ℝ) / 2) ^ b * ((1 : ℝ) / 2) ^ c = ((1 : ℝ) / 2) ^ n := by
    rw [← pow_add, ← pow_add, habc]
  have hLHS :
      ((n.choose a : ℝ) * ((1 : ℝ) / 2) ^ a) *
      ((n.choose b : ℝ) * ((1 : ℝ) / 2) ^ b) *
      ((n.choose c : ℝ) * ((1 : ℝ) / 2) ^ c) =
      ((n.choose a : ℝ) * (n.choose b : ℝ) * (n.choose c : ℝ)) * ((1 : ℝ) / 2) ^ n := by
    rw [← hhalf]; ring
  have hRHS :
      ((3 : ℝ) / 2) ^ n * ((3 : ℝ) / 2) ^ n * ((3 : ℝ) / 2) ^ n =
      ((27 : ℝ) / 4) ^ n * ((1 : ℝ) / 2) ^ n := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; norm_num
  rw [hLHS, hRHS] at hprod
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
  exact le_of_mul_le_mul_right hprod hpos

/-- Hamming weight of a Boolean string `x : Fin n → Bool`. -/
def hammingWt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin n => x t = true).card

theorem card_hammingWt_eq_choose (n m : ℕ) :
    Fintype.card {x : Fin n → Bool // hammingWt x = m} = n.choose m := by
  let e : {x : Fin n → Bool // hammingWt x = m} ≃ {s : Finset (Fin n) // s.card = m} :=
    { toFun := fun ⟨x, hx⟩ => ⟨Finset.univ.filter fun t => x t = true, hx⟩
      invFun := fun ⟨s, hs⟩ => ⟨fun t => decide (t ∈ s), by
        unfold hammingWt
        have h : (Finset.univ.filter fun t : Fin n => decide (t ∈ s) = true) = s := by
          ext t; simp
        rw [h]; exact hs⟩
      left_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext; funext t; cases hx : x t <;> simp [hx]
      right_inv := fun ⟨s, _⟩ => by
        apply Subtype.ext; ext t; simp }
  rw [Fintype.card_congr e]
  have h1 : Fintype.card {s : Finset (Fin n) // s.card = m} = (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Canonical bijection `(Fin n → Bool) ≃ Fin (2 ^ n)`. -/
noncomputable def bitEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Direct `n`-th tensor power `W₃^{⊗ n}` on `Fin 4` in Boolean-string coordinates. -/
noncomputable def w3BitPow (k : Type*) [Field k] (n : ℕ) : SiteTensor k (Fin 4) where
  dims j := if j = 3 then 1 else 2 ^ n
  coeff idx :=
    let x := (bitEquiv n).symm (idx 0)
    let y := (bitEquiv n).symm (idx 1)
    let z := (bitEquiv n).symm (idx 2)
    if ∀ t : Fin n, (if x t then (1 : ℕ) else 0) + (if y t then 1 else 0) + (if z t then 1 else 0) = 1
    then 1 else 0

/-- `w3BitPow k n` is equivalent to `tensorProdIdx (fun _ : Fin n => w3Pad k)`! -/
theorem w3BitPow_equiv_tensorProdIdx (n : ℕ) :
    w3BitPow k n ≈ₜ tensorProdIdx (fun _ : Fin n => w3Pad k) := by
  let eB : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun i => decide (i.val = 1)
      left_inv := fun b => by cases b <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  let eSite : ∀ j : Fin 4,
      Fin ((w3BitPow k n).dims j) ≃ Fin ((tensorProdIdx (fun _ : Fin n => w3Pad k)).dims j) :=
    fun j =>
      match j with
      | ⟨0, _⟩ => (bitEquiv n).symm.trans ((Equiv.piCongrRight (fun _ => eB)).trans (prodSiteEquiv (fun _ : Fin n => w3Pad k) 0))
      | ⟨1, _⟩ => (bitEquiv n).symm.trans ((Equiv.piCongrRight (fun _ => eB)).trans (prodSiteEquiv (fun _ : Fin n => w3Pad k) 1))
      | ⟨2, _⟩ => (bitEquiv n).symm.trans ((Equiv.piCongrRight (fun _ => eB)).trans (prodSiteEquiv (fun _ : Fin n => w3Pad k) 2))
      | ⟨3, _⟩ =>
          ({ toFun := fun _ _ => ⟨0, Nat.one_pos⟩
             invFun := fun _ => ⟨0, Nat.one_pos⟩
             left_inv := fun a => by apply Fin.ext; have := a.isLt; dsimp [w3BitPow] at this ⊢; omega
             right_inv := fun f => by
               funext t; apply Fin.ext; have := (f t).isLt; dsimp [w3Pad] at this ⊢; omega } :
            Fin ((w3BitPow k n).dims 3) ≃ (Fin n → Fin ((w3Pad k).dims 3))).trans
            (prodSiteEquiv (fun _ : Fin n => w3Pad k) 3)
  refine equiv_of_siteBijection eSite fun idx => ?_
  have h0 : ∀ t : Fin n, (((prodSiteEquiv (fun _ : Fin n => w3Pad k) 0).symm (eSite 0 (idx 0))) t).val =
      if (bitEquiv n).symm (idx 0) t then (1 : ℕ) else 0 := fun t => by
    have ha : (prodSiteEquiv (fun _ : Fin n => w3Pad k) 0).symm (eSite 0 (idx 0)) =
        fun s => eB ((bitEquiv n).symm (idx 0) s) := by
      apply (prodSiteEquiv (fun _ : Fin n => w3Pad k) 0).injective
      exact (Equiv.apply_symm_apply _ _).trans rfl
    rw [ha]; dsimp only; cases (bitEquiv n).symm (idx 0) t <;> rfl
  have h1 : ∀ t : Fin n, (((prodSiteEquiv (fun _ : Fin n => w3Pad k) 1).symm (eSite 1 (idx 1))) t).val =
      if (bitEquiv n).symm (idx 1) t then (1 : ℕ) else 0 := fun t => by
    have ha : (prodSiteEquiv (fun _ : Fin n => w3Pad k) 1).symm (eSite 1 (idx 1)) =
        fun s => eB ((bitEquiv n).symm (idx 1) s) := by
      apply (prodSiteEquiv (fun _ : Fin n => w3Pad k) 1).injective
      exact (Equiv.apply_symm_apply _ _).trans rfl
    rw [ha]; dsimp only; cases (bitEquiv n).symm (idx 1) t <;> rfl
  have h2 : ∀ t : Fin n, (((prodSiteEquiv (fun _ : Fin n => w3Pad k) 2).symm (eSite 2 (idx 2))) t).val =
      if (bitEquiv n).symm (idx 2) t then (1 : ℕ) else 0 := fun t => by
    have ha : (prodSiteEquiv (fun _ : Fin n => w3Pad k) 2).symm (eSite 2 (idx 2)) =
        fun s => eB ((bitEquiv n).symm (idx 2) s) := by
      apply (prodSiteEquiv (fun _ : Fin n => w3Pad k) 2).injective
      exact (Equiv.apply_symm_apply _ _).trans rfl
    rw [ha]; dsimp only; cases (bitEquiv n).symm (idx 2) t <;> rfl
  have hprod : (∏ t : Fin n,
      (if ((((prodSiteEquiv (fun _ : Fin n => w3Pad k) 0).symm (eSite 0 (idx 0))) t).val +
           (((prodSiteEquiv (fun _ : Fin n => w3Pad k) 1).symm (eSite 1 (idx 1))) t).val +
           (((prodSiteEquiv (fun _ : Fin n => w3Pad k) 2).symm (eSite 2 (idx 2))) t).val) = 1
       then (1 : k) else 0)) =
      ∏ t : Fin n,
        (if (if (bitEquiv n).symm (idx 0) t then (1 : ℕ) else 0) +
            (if (bitEquiv n).symm (idx 1) t then 1 else 0) +
            (if (bitEquiv n).symm (idx 2) t then 1 else 0) = 1
         then (1 : k) else 0) :=
    Finset.prod_congr rfl fun t _ => by rw [h0 t, h1 t, h2 t]
  change (if ∀ t : Fin n,
      (if (bitEquiv n).symm (idx 0) t then (1 : ℕ) else 0) +
      (if (bitEquiv n).symm (idx 1) t then 1 else 0) +
      (if (bitEquiv n).symm (idx 2) t then 1 else 0) = 1
    then (1 : k) else 0) = _
  refine Eq.trans ?_ hprod.symm
  by_cases hall : ∀ t : Fin n,
      (if (bitEquiv n).symm (idx 0) t then (1 : ℕ) else 0) +
      (if (bitEquiv n).symm (idx 1) t then 1 else 0) +
      (if (bitEquiv n).symm (idx 2) t then 1 else 0) = 1
  · rw [ite_eq_left hall]
    symm
    exact Finset.prod_eq_one fun t _ => ite_eq_left (hall t)
  · rw [ite_eq_right hall]
    push Not at hall
    rcases hall with ⟨t₀, ht₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)

/-- Helper: `F (tensorProdIdx (fun _ : Fin n => T)) = (F T) ^ n` for any `SpectralPoint` `F`. -/
theorem spectralPoint_tensorProdIdx_const {J : Type*} [Fintype J] [DecidableEq J]
    (F : SpectralPoint k J) (T : SiteTensor k J) (n : ℕ) :
    F (tensorProdIdx (fun _ : Fin n => T)) = (F T) ^ n := by
  induction n with
  | zero =>
    have heq : tensorProdIdx (fun _ : Fin 0 => T) ≈ₜ (SiteTensor.one : SiteTensor k J) := by
      refine equiv_of_siteBijection (fun j =>
        { toFun := fun _ => ⟨0, Nat.one_pos⟩
          invFun := fun _ => prodSiteEquiv (fun _ : Fin 0 => T) j Fin.elim0
          left_inv := fun r => by
            apply (prodSiteEquiv (fun _ : Fin 0 => T) j).symm.injective
            funext t; exact Fin.elim0 t
          right_inv := fun a => by apply Fin.ext; exact (Nat.lt_one_iff.mp a.isLt).symm }) fun idx => by
        simp [tensorProdIdx, SiteTensor.one]
    rw [F.map_equiv heq, F.map_one, pow_zero]
  | succ m ih =>
    have heq : tensorProdIdx (fun _ : Fin (m + 1) => T) ≈ₜ
        T ⊗ₛ tensorProdIdx (fun _ : Fin m => T) := by
      let eRaw (j : J) :
          (Fin (m + 1) → Fin (T.dims j)) ≃ Fin (T.dims j) × (Fin m → Fin (T.dims j)) :=
        { toFun := fun f => (f 0, fun t => f t.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext t; refine Fin.cases rfl (fun _ => rfl) t
          right_inv := fun ⟨a, g⟩ => rfl }
      let eSite (j : J) :
          Fin ((tensorProdIdx (fun _ : Fin (m + 1) => T)).dims j) ≃
          Fin ((T ⊗ₛ tensorProdIdx (fun _ : Fin m => T)).dims j) :=
        (prodSiteEquiv _ j).symm.trans
          ((eRaw j).trans
            ((Equiv.prodCongr (Equiv.refl _) (prodSiteEquiv _ j)).trans finProdFinEquiv))
      refine equiv_of_siteBijection eSite fun idx => ?_
      have hsplit : ∀ j : J, finProdFinEquiv.symm (eSite j (idx j)) =
          (((prodSiteEquiv (fun _ : Fin (m + 1) => T) j).symm (idx j)) 0,
           prodSiteEquiv (fun _ : Fin m => T) j
             (fun t => ((prodSiteEquiv (fun _ : Fin (m + 1) => T) j).symm (idx j)) t.succ)) := fun j => by
        apply finProdFinEquiv.injective
        exact (finProdFinEquiv.apply_symm_apply _).trans rfl
      simp only [tensorProdIdx, tensorProd, Fin.prod_univ_succ]
      congr 1
      · congr 1; funext j; exact (congrArg Prod.fst (hsplit j)).symm
      · refine Finset.prod_congr rfl fun t _ => ?_
        congr 1; funext j
        have hsnd := congrArg (fun p => (prodSiteEquiv (fun _ : Fin m => T) j).symm p.2 t) (hsplit j)
        rw [Equiv.symm_apply_apply] at hsnd
        exact hsnd.symm
    rw [F.map_equiv heq, F.map_mul, ih, pow_succ']

/-- **Type-Block Center-Routing Upper Bound (Every Field `k`)**:
For ANY `F : SpectralPoint k (Fin 4)` with `F.wireDist 3 j ≤ R` (`j ∈ {0, 1, 2}`, `0 ≤ R`),
$$F.\mathrm{price}(\mathrm{w3Pad}\ k) \le R \cdot \log_2\!\left(\frac{27}{4}\right)!$$ -/
theorem w3Pad_center_routing_price_bound (F : SpectralPoint k (Fin 4)) {R : ℝ} (hR : 0 ≤ R)
    (hd0 : F.wireDist 3 0 ≤ R) (hd1 : F.wireDist 3 1 ≤ R) (hd2 : F.wireDist 3 2 ≤ R) :
    F.price (w3Pad k) ≤ R * Real.logb 2 ((27 : ℝ) / 4) := by
  -- Step 1: For EVERY `n ≥ 1`, prove `F (w3Pad k) ^ n ≤ (n + 1)^3 * (27 / 4)^(n * R)`!
  have hpow_bound : ∀ n : ℕ, 1 ≤ n →
      (F (w3Pad k)) ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (((27 : ℝ) / 4) ^ n) ^ R := by
    intro n hn
    rw [← spectralPoint_tensorProdIdx_const F (w3Pad k) n,
        ← F.map_equiv (w3BitPow_equiv_tensorProdIdx (k := k) n)]
    -- Type index set: triples `(a, b, c) ∈ Fin (n+1)³` with `a + b + c = n`!
    let Triples := {t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // t.1.val + t.2.1.val + t.2.2.val = n}
    -- Define the `(a, b, c)`-type block tensor `B t` of same dims as `w3BitPow k n`!
    let B : Triples → SiteTensor k (Fin 4) := fun t =>
      { dims := (w3BitPow k n).dims
        coeff := fun idx =>
          if hammingWt ((bitEquiv n).symm (idx 0)) = t.1.1.val ∧
             hammingWt ((bitEquiv n).symm (idx 1)) = t.1.2.1.val ∧
             hammingWt ((bitEquiv n).symm (idx 2)) = t.1.2.2.val
          then (w3BitPow k n).coeff idx else 0 }
    -- Show `w3BitPow k n` is the entrywise sum of `B t` over `t : Triples`!
    have hsum_B : ∀ idx : ∀ j : Fin 4, Fin ((w3BitPow k n).dims j),
        (w3BitPow k n).coeff idx = ∑ t : Triples, (B t).coeff idx := by
      intro idx
      by_cases hsupp : ∀ i : Fin n,
          (if (bitEquiv n).symm (idx 0) i then (1 : ℕ) else 0) +
          (if (bitEquiv n).symm (idx 1) i then 1 else 0) +
          (if (bitEquiv n).symm (idx 2) i then 1 else 0) = 1
      · -- On the support, the three Hamming weights sum to `n`!
        have hwt_sum :
            hammingWt ((bitEquiv n).symm (idx 0)) +
            hammingWt ((bitEquiv n).symm (idx 1)) +
            hammingWt ((bitEquiv n).symm (idx 2)) = n := by
          unfold hammingWt
          have hcard_eq : ∀ f : Fin n → Bool,
              (Finset.univ.filter fun i : Fin n => f i = true).card =
              ∑ i : Fin n, if f i then (1 : ℕ) else 0 := by
            intro f; rw [Finset.sum_boole]; simp
          rw [hcard_eq, hcard_eq, hcard_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          calc
            ∑ i : Fin n, ((if (bitEquiv n).symm (idx 0) i then (1 : ℕ) else 0) +
                          (if (bitEquiv n).symm (idx 1) i then 1 else 0) +
                          (if (bitEquiv n).symm (idx 2) i then 1 else 0))
              = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => hsupp i
            _ = n := by simp
        let t₀ : Triples :=
          ⟨(⟨hammingWt ((bitEquiv n).symm (idx 0)), by omega⟩,
            ⟨hammingWt ((bitEquiv n).symm (idx 1)), by omega⟩,
            ⟨hammingWt ((bitEquiv n).symm (idx 2)), by omega⟩), hwt_sum⟩
        symm
        rw [Finset.sum_eq_single t₀]
        · simp [B, t₀]
        · intro t _ hne
          dsimp only [B]
          rw [ite_eq_right]; rintro ⟨h0, h1, h2⟩
          apply hne; apply Subtype.ext
          exact Prod.ext (Fin.ext h0.symm) (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        · intro h; exact absurd (Finset.mem_univ t₀) h
      · have hz : (w3BitPow k n).coeff idx = 0 := by
          simp [w3BitPow, hsupp]
        rw [hz]
        symm
        refine Finset.sum_eq_zero fun t _ => by simp [B, hz]
    -- Route each block `B t` through center site `3`:
    -- `B t ≤ₜ (E_{30}(C(n,a)) ⊗ₛ E_{31}(C(n,b))) ⊗ₛ E_{32}(C(n,c))`!
    have hblock_F : ∀ t : Triples, F (B t) ≤ (((27 : ℝ) / 4) ^ n) ^ R := by
      intro t
      let a := t.1.1.val; let b := t.1.2.1.val; let c := t.1.2.2.val
      have habc : a + b + c = n := t.2
      have ha_pos : 1 ≤ n.choose a := Nat.choose_pos (by omega)
      have hb_pos : 1 ≤ n.choose b := Nat.choose_pos (by omega)
      have hc_pos : 1 ≤ n.choose c := Nat.choose_pos (by omega)
      let W := (wireTensor k (3 : Fin 4) 0 (n.choose a) ⊗ₛ wireTensor k (3 : Fin 4) 1 (n.choose b)) ⊗ₛ
                wireTensor k (3 : Fin 4) 2 (n.choose c)
      -- Bijections between fixed-Hamming-weight strings and `Fin (n.choose _)`!
      let eA : {x : Fin n → Bool // hammingWt x = a} ≃ Fin (n.choose a) :=
        Fintype.equivFinOfCardEq (card_hammingWt_eq_choose n a)
      let eB : {x : Fin n → Bool // hammingWt x = b} ≃ Fin (n.choose b) :=
        Fintype.equivFinOfCardEq (card_hammingWt_eq_choose n b)
      let eC : {x : Fin n → Bool // hammingWt x = c} ≃ Fin (n.choose c) :=
        Fintype.equivFinOfCardEq (card_hammingWt_eq_choose n c)
      -- Prove `B t ≤ₜ W` by mapping each wire leg to its weight-`a/b/c` basis vector and
      -- applying the coefficient covector at center site `3`!
      have hB_res : B t ≤ₜ W := by
        have hdA0 : (wireTensor k (3 : Fin 4) 0 (n.choose a)).dims 0 = n.choose a := by
          simp [wireTensor, ghzTensor]
        have hdB1 : (wireTensor k (3 : Fin 4) 1 (n.choose b)).dims 1 = n.choose b := by
          simp [wireTensor, ghzTensor]
        have hdC2 : (wireTensor k (3 : Fin 4) 2 (n.choose c)).dims 2 = n.choose c := by
          simp [wireTensor, ghzTensor]
        have hdA3 : (wireTensor k (3 : Fin 4) 0 (n.choose a)).dims 3 = n.choose a := by
          simp [wireTensor, ghzTensor]
        have hdB3 : (wireTensor k (3 : Fin 4) 1 (n.choose b)).dims 3 = n.choose b := by
          simp [wireTensor, ghzTensor]
        have hdC3 : (wireTensor k (3 : Fin 4) 2 (n.choose c)).dims 3 = n.choose c := by
          simp [wireTensor, ghzTensor]
        let getA0 (i : Fin (W.dims 0)) : Fin (n.choose a) :=
          ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1).cast hdA0
        let getB1 (i : Fin (W.dims 1)) : Fin (n.choose b) :=
          ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2).cast hdB1
        let getC2 (i : Fin (W.dims 2)) : Fin (n.choose c) :=
          ((finProdFinEquiv.symm i).2).cast hdC2
        let get3 (i : Fin (W.dims 3)) : Fin (n.choose a) × Fin (n.choose b) × Fin (n.choose c) :=
          let p := finProdFinEquiv.symm i
          let q := finProdFinEquiv.symm p.1
          (q.1.cast hdA3, q.2.cast hdB3, p.2.cast hdC3)
        let mkIdx (u : Fin (n.choose a)) (v : Fin (n.choose b)) (w : Fin (n.choose c)) :
            ∀ j : Fin 4, Fin ((w3BitPow k n).dims j) := fun j =>
          match j with
          | ⟨0, _⟩ => bitEquiv n (eA.symm u).1
          | ⟨1, _⟩ => bitEquiv n (eB.symm v).1
          | ⟨2, _⟩ => bitEquiv n (eC.symm w).1
          | ⟨3, _⟩ => ⟨0, Nat.one_pos⟩
        let M : ∀ j : Fin 4, Fin ((B t).dims j) → Fin (W.dims j) → k := fun j r c_in =>
          match j with
          | ⟨0, _⟩ => if r.val = (bitEquiv n (eA.symm (getA0 c_in)).1).val then 1 else 0
          | ⟨1, _⟩ => if r.val = (bitEquiv n (eB.symm (getB1 c_in)).1).val then 1 else 0
          | ⟨2, _⟩ => if r.val = (bitEquiv n (eC.symm (getC2 c_in)).1).val then 1 else 0
          | ⟨3, _⟩ => let t3 := get3 c_in; (w3BitPow k n).coeff (mkIdx t3.1 t3.2.1 t3.2.2)
        refine ⟨M, fun idx => ?_⟩
        -- Support of `W` is parametrized bijectively by `(u, v, w) : Fin C(n,a) × Fin C(n,b) × Fin C(n,c)`!
        let embW : Fin (n.choose a) × Fin (n.choose b) × Fin (n.choose c) →
            (∀ j : Fin 4, Fin (W.dims j)) := fun uvw j =>
          finProdFinEquiv
            (finProdFinEquiv (ghzIdx k ({3, 0} : Finset (Fin 4)) uvw.1 j,
                              ghzIdx k ({3, 1} : Finset (Fin 4)) uvw.2.1 j),
             ghzIdx k ({3, 2} : Finset (Fin 4)) uvw.2.2 j)
        have hg0 : ∀ p, getA0 (embW p 0) = p.1 := fun ⟨u, v, w⟩ => by
          apply Fin.ext
          simp only [getA0, embW, Equiv.symm_apply_apply]
          exact ghzIdx_val_of_mem u (by simp)
        have hg1 : ∀ p, getB1 (embW p 1) = p.2.1 := fun ⟨u, v, w⟩ => by
          apply Fin.ext
          simp only [getB1, embW, Equiv.symm_apply_apply]
          exact ghzIdx_val_of_mem v (by simp)
        have hg2 : ∀ p, getC2 (embW p 2) = p.2.2 := fun ⟨u, v, w⟩ => by
          apply Fin.ext
          simp only [getC2, embW, Equiv.symm_apply_apply]
          exact ghzIdx_val_of_mem w (by simp)
        have hg3 : ∀ p, get3 (embW p 3) = p := fun ⟨u, v, w⟩ => by
          refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
          · simp only [get3, embW, Equiv.symm_apply_apply]
            exact ghzIdx_val_of_mem u (by simp)
          · simp only [get3, embW, Equiv.symm_apply_apply]
            exact ghzIdx_val_of_mem v (by simp)
          · simp only [get3, embW, Equiv.symm_apply_apply]
            exact ghzIdx_val_of_mem w (by simp)
        have hembW_inj : Function.Injective embW := by
          intro p1 p2 heq
          have h3' : get3 (embW p1 3) = get3 (embW p2 3) := congrArg get3 (congrFun heq 3)
          rw [hg3 p1, hg3 p2] at h3'; exact h3'
        have hW_coeff_emb : ∀ p, W.coeff (embW p) = 1 := by
          rintro ⟨u, v, w⟩
          have h1 : (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (embW (u, v, w) j)).1).1) =
              ghzIdx k ({3, 0} : Finset (Fin 4)) u := by
            funext j; dsimp only [embW]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          have h2 : (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (embW (u, v, w) j)).1).2) =
              ghzIdx k ({3, 1} : Finset (Fin 4)) v := by
            funext j; dsimp only [embW]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          have h3 : (fun j => (finProdFinEquiv.symm (embW (u, v, w) j)).2) =
              ghzIdx k ({3, 2} : Finset (Fin 4)) w := by
            funext j; dsimp only [embW]; rw [Equiv.symm_apply_apply]
          change (ghzTensor k ({3, 0} : Finset (Fin 4)) (n.choose a)).coeff _ *
                 (ghzTensor k ({3, 1} : Finset (Fin 4)) (n.choose b)).coeff _ *
                 (ghzTensor k ({3, 2} : Finset (Fin 4)) (n.choose c)).coeff _ = 1
          rw [h1, h2, h3, ghzTensor_coeff_ghzIdx, ghzTensor_coeff_ghzIdx, ghzTensor_coeff_ghzIdx]
          ring
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embW))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hembW_inj h)]
          have hterm_emb : ∀ p : Fin (n.choose a) × Fin (n.choose b) × Fin (n.choose c),
              (∏ j : Fin 4, M j (idx j) (embW p j)) * W.coeff (embW p) =
              if (idx 0).val = (bitEquiv n (eA.symm p.1).1).val ∧
                 (idx 1).val = (bitEquiv n (eB.symm p.2.1).1).val ∧
                 (idx 2).val = (bitEquiv n (eC.symm p.2.2).1).val
              then (w3BitPow k n).coeff (mkIdx p.1 p.2.1 p.2.2) else 0 := by
            rintro ⟨u, v, w⟩
            rw [hW_coeff_emb, mul_one, Fin.prod_univ_four]
            dsimp only [M]
            rw [hg0 (u, v, w), hg1 (u, v, w), hg2 (u, v, w), hg3 (u, v, w)]
            split_ifs <;> simp_all
          refine (Finset.sum_congr rfl fun p _ => hterm_emb p).trans ?_
          dsimp only [B]
          by_cases hwt :
              hammingWt ((bitEquiv n).symm (idx 0)) = a ∧
              hammingWt ((bitEquiv n).symm (idx 1)) = b ∧
              hammingWt ((bitEquiv n).symm (idx 2)) = c
          · rw [ite_eq_left hwt]
            let p₀ : Fin (n.choose a) × Fin (n.choose b) × Fin (n.choose c) :=
              (eA ⟨(bitEquiv n).symm (idx 0), hwt.1⟩,
               eB ⟨(bitEquiv n).symm (idx 1), hwt.2.1⟩,
               eC ⟨(bitEquiv n).symm (idx 2), hwt.2.2⟩)
            rw [Finset.sum_eq_single p₀]
            · have hm0 : bitEquiv n (eA.symm p₀.1).1 = idx 0 := by
                dsimp only [p₀]; rw [Equiv.symm_apply_apply]; exact Equiv.apply_symm_apply (bitEquiv n) (idx 0)
              have hm1 : bitEquiv n (eB.symm p₀.2.1).1 = idx 1 := by
                dsimp only [p₀]; rw [Equiv.symm_apply_apply]; exact Equiv.apply_symm_apply (bitEquiv n) (idx 1)
              have hm2 : bitEquiv n (eC.symm p₀.2.2).1 = idx 2 := by
                dsimp only [p₀]; rw [Equiv.symm_apply_apply]; exact Equiv.apply_symm_apply (bitEquiv n) (idx 2)
              rw [ite_eq_left ⟨congrArg Fin.val hm0.symm, congrArg Fin.val hm1.symm, congrArg Fin.val hm2.symm⟩]
              congr 1; funext j; fin_cases j
              · exact hm0
              · exact hm1
              · exact hm2
              · apply Fin.ext; have := (idx 3).isLt; dsimp [B, w3BitPow] at this; dsimp [mkIdx]; omega
            · rintro ⟨u, v, w⟩ _ hne
              rw [ite_eq_right]; rintro ⟨h0, h1, h2⟩
              apply hne; refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · apply eA.symm.injective; apply Subtype.ext; dsimp only [p₀]
                rw [Equiv.symm_apply_apply]
                exact (bitEquiv n).injective ((Fin.ext h0.symm).trans (Equiv.apply_symm_apply (bitEquiv n) (idx 0)).symm)
              · apply eB.symm.injective; apply Subtype.ext; dsimp only [p₀]
                rw [Equiv.symm_apply_apply]
                exact (bitEquiv n).injective ((Fin.ext h1.symm).trans (Equiv.apply_symm_apply (bitEquiv n) (idx 1)).symm)
              · apply eC.symm.injective; apply Subtype.ext; dsimp only [p₀]
                rw [Equiv.symm_apply_apply]
                exact (bitEquiv n).injective ((Fin.ext h2.symm).trans (Equiv.apply_symm_apply (bitEquiv n) (idx 2)).symm)
            · intro h; exact absurd (Finset.mem_univ p₀) h
          · rw [ite_eq_right hwt]
            refine Finset.sum_eq_zero fun ⟨u, v, w⟩ _ => ?_
            rw [ite_eq_right]; rintro ⟨h0, h1, h2⟩
            apply hwt
            have h0' : (idx 0 : Fin (2 ^ n)) = bitEquiv n (eA.symm u).1 := Fin.ext h0
            have h1' : (idx 1 : Fin (2 ^ n)) = bitEquiv n (eB.symm v).1 := Fin.ext h1
            have h2' : (idx 2 : Fin (2 ^ n)) = bitEquiv n (eC.symm w).1 := Fin.ext h2
            refine ⟨?_, ?_, ?_⟩
            · rw [h0', Equiv.symm_apply_apply]; exact (eA.symm u).2
            · rw [h1', Equiv.symm_apply_apply]; exact (eB.symm v).2
            · rw [h2', Equiv.symm_apply_apply]; exact (eC.symm w).2
        · intro i' _ hnot
          by_cases hz : W.coeff i' = 0
          · rw [hz, mul_zero]
          · exfalso; apply hnot
            -- Every nonzero entry of `W` lies in `range embW`!
            have h01 : (wireTensor k (3 : Fin 4) 0 (n.choose a)).coeff
                (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (i' j)).1).1) ≠ 0 := by
              intro h0; apply hz; change _ * _ * _ = 0; rw [h0]; simp
            have h02 : (wireTensor k (3 : Fin 4) 1 (n.choose b)).coeff
                (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (i' j)).1).2) ≠ 0 := by
              intro h0; apply hz; change _ * _ * _ = 0; rw [h0]; simp
            have h03 : (wireTensor k (3 : Fin 4) 2 (n.choose c)).coeff
                (fun j => (finProdFinEquiv.symm (i' j)).2) ≠ 0 := by
              intro h0; apply hz; change _ * _ * _ = 0; rw [h0]; simp
            rcases ghzTensor_coeff_ne_zero h01 with ⟨u, hu⟩
            rcases ghzTensor_coeff_ne_zero h02 with ⟨v, hv⟩
            rcases ghzTensor_coeff_ne_zero h03 with ⟨w, hw⟩
            rw [Finset.mem_image]
            refine ⟨(u, v, w), Finset.mem_univ _, ?_⟩
            funext j
            apply finProdFinEquiv.symm.injective
            refine Prod.ext ?_ ?_
            · apply finProdFinEquiv.symm.injective
              refine Prod.ext ?_ ?_
              · simp only [embW, Equiv.symm_apply_apply]
                apply Fin.ext
                by_cases hj : j ∈ ({3, 0} : Finset (Fin 4))
                · rw [ghzIdx_val_of_mem u hj, hu j hj]
                · rw [ghzIdx_val_of_not_mem u hj]
                  have hlt : ((finProdFinEquiv.symm (finProdFinEquiv.symm (i' j)).1).1).val < 1 := by
                    have h := ((finProdFinEquiv.symm (finProdFinEquiv.symm (i' j)).1).1).isLt
                    simpa [wireTensor, ghzTensor, hj] using h
                  exact (Nat.lt_one_iff.mp hlt).symm
              · simp only [embW, Equiv.symm_apply_apply]
                apply Fin.ext
                by_cases hj : j ∈ ({3, 1} : Finset (Fin 4))
                · rw [ghzIdx_val_of_mem v hj, hv j hj]
                · rw [ghzIdx_val_of_not_mem v hj]
                  have hlt : ((finProdFinEquiv.symm (finProdFinEquiv.symm (i' j)).1).2).val < 1 := by
                    have h := ((finProdFinEquiv.symm (finProdFinEquiv.symm (i' j)).1).2).isLt
                    simpa [wireTensor, ghzTensor, hj] using h
                  exact (Nat.lt_one_iff.mp hlt).symm
            · simp only [embW, Equiv.symm_apply_apply]
              apply Fin.ext
              by_cases hj : j ∈ ({3, 2} : Finset (Fin 4))
              · rw [ghzIdx_val_of_mem w hj, hw j hj]
              · rw [ghzIdx_val_of_not_mem w hj]
                have hlt : ((finProdFinEquiv.symm (i' j)).2).val < 1 := by
                  have h := ((finProdFinEquiv.symm (i' j)).2).isLt
                  simpa [wireTensor, ghzTensor, hj] using h
                exact (Nat.lt_one_iff.mp hlt).symm
      -- Bound `F W` via `F.wireDist 3 j ≤ R` and `choose_triple_le`!
      have hFW : F W ≤ (((27 : ℝ) / 4) ^ n) ^ R := by
        have hwire_le : ∀ (j : Fin 4) (m : ℕ), 1 ≤ m → F.wireDist 3 j ≤ R →
            F (wireTensor k 3 j m) ≤ (m : ℝ) ^ R := by
          intro j m hm hdj
          have hpos : 0 < F (wireTensor k 3 j m) := F.pos_of_not_isZero (ghzTensor_not_isZero _ hm)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hp := F.price_ghzTensor_eq ({3, j} : Finset (Fin 4)) hm
          have hlog_le : Real.logb 2 (F (wireTensor k 3 j m)) ≤ R * Real.logb 2 m := by
            have h1 : F.price (wireTensor k 3 j m) = F.wireDist 3 j * Real.logb 2 m := hp
            have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
            unfold SpectralPoint.price at h1
            rw [h1]
            exact mul_le_mul_of_nonneg_right hdj hlog_nn
          have hrpow : (m : ℝ) ^ R = (2 : ℝ) ^ (R * Real.logb 2 (m : ℝ)) := by
            rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm_pos]
          rw [hrpow, ← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hpos]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
        dsimp only [W]
        rw [F.map_mul, F.map_mul]
        have hA := hwire_le 0 (n.choose a) ha_pos hd0
        have hB := hwire_le 1 (n.choose b) hb_pos hd1
        have hC := hwire_le 2 (n.choose c) hc_pos hd2
        calc
          F (wireTensor k 3 0 (n.choose a)) * F (wireTensor k 3 1 (n.choose b)) *
              F (wireTensor k 3 2 (n.choose c))
            ≤ (n.choose a : ℝ) ^ R * (n.choose b : ℝ) ^ R * (n.choose c : ℝ) ^ R := by
              have h1 := mul_le_mul hA hB (F.nonneg _) (by positivity)
              exact mul_le_mul h1 hC (F.nonneg _) (by positivity)
          _ = ((n.choose a : ℝ) * (n.choose b : ℝ) * (n.choose c : ℝ)) ^ R := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                  ← Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ (((27 : ℝ) / 4) ^ n) ^ R :=
              Real.rpow_le_rpow (by positivity) (choose_triple_le n a b c habc) hR
      exact le_trans (F.mono hB_res) hFW
    -- Apply `spectralPoint_sumSameDims_le` over `Triples` (`|Triples| ≤ (n + 1)^3`)!
    let D := (w3BitPow k n).dims
    let tList : List Triples := (Finset.univ : Finset Triples).toList
    have heq_sum : w3BitPow k n = sumSameDims D (tList.map B) := by
      change SiteTensor.mk D (w3BitPow k n).coeff = SiteTensor.mk D (sumSameDims D (tList.map B)).coeff
      congr 1; funext idx
      have hsum : (sumSameDims D (tList.map B)).coeff idx = ∑ t : Triples, (B t).coeff idx := by
        simp only [sumSameDims, List.map_map]
        have hmap : List.map ((fun T : SiteTensor k (Fin 4) =>
              letI := Classical.decEq (Fin 4 → ℕ)
              if h : T.dims = D then T.coeff (fun j => (idx j).cast (congrFun h.symm j)) else 0) ∘ B) tList =
            tList.map (fun t => (B t).coeff idx) := by
          refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp_def, B, D, ↓reduceDIte, Fin.cast_refl, id_eq]
        rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe]
        change ((tList : Multiset Triples).map _).sum = _
        rw [Finset.coe_toList]; rfl
      rw [hsum, hsum_B idx]
    have hsum_F : F (w3BitPow k n) ≤ ∑ t : Triples, F (B t) := by
      rw [heq_sum]
      have hle := spectralPoint_sumSameDims_le F D (tList.map B) (fun T hT => by
        rcases List.mem_map.mp hT with ⟨t, _, rfl⟩; rfl)
      refine le_trans hle ?_
      rw [List.map_map]
      have hsumR : ∑ t : Triples, F (B t) = (tList.map fun t => F (B t)).sum := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsumR]
      exact le_rfl
    calc
      F (w3BitPow k n) ≤ ∑ t : Triples, F (B t) := hsum_F
      _ ≤ ∑ _t : Triples, (((27 : ℝ) / 4) ^ n) ^ R := Finset.sum_le_sum fun t _ => hblock_F t
      _ = (Fintype.card Triples : ℝ) * (((27 : ℝ) / 4) ^ n) ^ R := by simp
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (((27 : ℝ) / 4) ^ n) ^ R := by
          have hcard : Fintype.card Triples ≤ (n + 1) ^ 3 := by
            calc
              Fintype.card Triples
                ≤ Fintype.card (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) := Fintype.card_subtype_le _
              _ = (n + 1) ^ 3 := by simp [pow_succ]; ring
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  -- Step 2: Take `log₂`, divide by `n = 2^m`, and let `m → ∞`!
  by_contra hgt
  push Not at hgt
  set ε : ℝ := F.price (w3Pad k) - R * Real.logb 2 ((27 : ℝ) / 4)
  have hε : 0 < ε := by dsimp only [ε]; linarith
  -- Choose `m ≥ 6` with `m > 12 / ε + 6`, so `(m * (m - 1) / 2) * ε > 3 * (m + 1)`.
  obtain ⟨m0, hm0⟩ := exists_nat_gt (12 / ε + 6)
  let m : ℕ := m0 + 2
  have hm_pos : 2 ≤ m := by omega
  have h2m_ge : (m * (m - 1) : ℝ) / 2 ≤ (2 : ℝ) ^ m := by
    have hbin : (m.choose 2 : ℝ) ≤ (1 + 1 : ℝ) ^ m := by
      rw [add_pow]
      have h1 := Finset.single_le_sum (f := fun i => (1 : ℝ) ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : 2 < m + 1))
      simpa using h1
    have hch : (m.choose 2 : ℝ) = (m * (m - 1) : ℝ) / 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdiv
      have hcast2 : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith
    have h2 : (1 + 1 : ℝ) ^ m = (2 : ℝ) ^ m := by norm_num
    linarith
  let n : ℕ := 2 ^ m
  have hn1 : 1 ≤ n := Nat.one_le_pow m 2 (by decide)
  have hFpos : 0 < F (w3Pad k) := F.pos_of_not_isZero (w3Pad_not_isZero k)
  have hFn_pos : 0 < (F (w3Pad k)) ^ n := pow_pos hFpos n
  have hb := hpow_bound n hn1
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hFn_pos hb
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow] at hlog
  -- Bound `logb 2 (n + 1) ≤ m + 1` since `n + 1 = 2^m + 1 ≤ 2^(m + 1)`!
  have hlog_n1 : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by
    have hle : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have hnat : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        rw [pow_succ 2 m]; linarith
      exact_mod_cast hnat
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    exact_mod_cast h1
  -- So `n * ε ≤ 3 * (m + 1)`!
  have hn_eps : (n : ℝ) * ε ≤ 3 * ((m : ℝ) + 1) := by
    have h1 : (n : ℝ) * F.price (w3Pad k) ≤ 3 * ((m : ℝ) + 1) + (n : ℝ) * (R * Real.logb 2 ((27 : ℝ) / 4)) := by
      unfold SpectralPoint.price; nlinarith
    dsimp only [ε]; linarith
  -- Yet `n = 2^m ≥ m * (m - 1) / 2` and `m > 12 / ε + 8` forces `3 * (m + 1) < (m * (m - 1) / 2) * ε ≤ n * ε`!
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast rfl
  have hm_gt : 12 / ε + 6 < (m : ℝ) := by
    have : (m : ℝ) = (m0 : ℝ) + 2 := by exact_mod_cast rfl
    linarith
  have hm_eps : 12 < (m : ℝ) * ε := by
    have h1 : 12 / ε < (m : ℝ) := by linarith
    exact (div_lt_iff₀ hε).mp h1
  have hm_ge6 : (6 : ℝ) ≤ (m : ℝ) := by
    have hpos : (0 : ℝ) < 12 / ε := by positivity
    linarith
  have hstrict : 3 * ((m : ℝ) + 1) < ((m : ℝ) * ((m : ℝ) - 1) / 2) * ε := by
    nlinarith
  rw [hn_cast] at hn_eps
  nlinarith

end CenterRouting

/-! ### 3. Concrete Equilateral Triangle + Circumcenter in `HyperbolicSpace 2` (`R = 4 ln 2`) -/

section HyperbolicNoGo

/-- Hyperbolic circumradius `R = 4 ln 2`. -/
noncomputable def hypR : ℝ := 4 * Real.log 2

/-- Exact hyperbolic side length `L = arcosh (197123 / 2048)` of the equilateral triangle of radius `4 ln 2`. -/
noncomputable def hypL : ℝ := Real.arcosh ((197123 : ℝ) / 2048)

theorem cosh_hypR : Real.cosh hypR = (257 : ℝ) / 32 := by
  unfold hypR
  rw [Real.cosh_eq]
  have he1 : Real.exp (4 * Real.log 2) = 16 := by
    rw [show (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4) by rw [Real.log_pow]; norm_num]
    rw [Real.exp_log (by norm_num)]; norm_num
  have he2 : Real.exp (-(4 * Real.log 2)) = 1 / 16 := by
    rw [Real.exp_neg, he1]; norm_num
  rw [he1, he2]; norm_num

/-- Concrete 4-point equilateral triangle + circumcenter `{p₀, p₁, p₂, O}` in `HyperbolicSpace 2`
at circumradius `R = 4 ln 2` (`cosh R = 257/32`, `sinh R = 255/32`). -/
noncomputable def hypEquilateral4 : Fin 4 → HyperbolicSpace 2
  | ⟨0, _⟩ =>
      { t := 257 / 32
        x := ![255 / 32, 0]
        t_pos := by norm_num
        hyperboloid := by simp [Fin.sum_univ_two]; norm_num }
  | ⟨1, _⟩ =>
      { t := 257 / 32
        x := ![-(255 / 64), (Real.sqrt 3 / 2) * (255 / 32)]
        t_pos := by norm_num
        hyperboloid := by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith }
  | ⟨2, _⟩ =>
      { t := 257 / 32
        x := ![-(255 / 64), -((Real.sqrt 3 / 2) * (255 / 32))]
        t_pos := by norm_num
        hyperboloid := by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith }
  | ⟨3, _⟩ => HyperbolicSpace.origin 2

theorem hypEquilateral4_center_dist (j : Fin 4) (hj : j ≠ 3) :
    hypDist (hypEquilateral4 3) (hypEquilateral4 j) = hypR := by
  have hinner : -minkowskiInner (hypEquilateral4 3) (hypEquilateral4 j) = (257 : ℝ) / 32 := by
    fin_cases j
    · simp [hypEquilateral4, HyperbolicSpace.origin, minkowskiInner]
    · simp [hypEquilateral4, HyperbolicSpace.origin, minkowskiInner]
    · simp [hypEquilateral4, HyperbolicSpace.origin, minkowskiInner]
    · exact absurd rfl hj
  unfold hypDist
  rw [hinner, ← cosh_hypR]
  exact Real.arcosh_cosh (by unfold hypR; positivity)

theorem hypEquilateral4_side_dist (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hne : i ≠ j) :
    hypDist (hypEquilateral4 i) (hypEquilateral4 j) = hypL := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinner : -minkowskiInner (hypEquilateral4 i) (hypEquilateral4 j) = (197123 : ℝ) / 2048 := by
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hi
    all_goals try exact absurd rfl hj
    all_goals try exact absurd rfl hne
    all_goals
      simp only [hypEquilateral4, minkowskiInner, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith
  unfold hypDist hypL
  rw [hinner]

/-- Exact rational-exponential proof (ZERO numerical approximations!) that at `R = 4 ln 2`,
`R * log₂(27 / 4) < (3 / 2) * L`! -/
theorem hypR_log_lt_three_halves_hypL :
    hypR * Real.logb 2 ((27 : ℝ) / 4) < (3 / 2 : ℝ) * hypL := by
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hLHS : hypR * Real.logb 2 ((27 : ℝ) / 4) = 4 * Real.log ((27 : ℝ) / 4) := by
    unfold hypR Real.logb
    field_simp
  rw [hLHS]
  -- Compare `exp (8 * log (27/4)) = (27/4)^8` with `exp (3 * hypL) = (exp hypL)^3`!
  have hL_nn : 0 ≤ hypL := Real.arcosh_nonneg (by norm_num)
  have hcoshL : Real.cosh hypL = (197123 : ℝ) / 2048 := Real.cosh_arcosh (by norm_num)
  have hexp_neg_le : Real.exp (-hypL) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexpL_ge : (190 : ℝ) < Real.exp hypL := by
    have h1 := Real.cosh_eq hypL
    rw [hcoshL] at h1
    linarith
  have hexp_cmp : Real.exp (2 * (4 * Real.log ((27 : ℝ) / 4))) < Real.exp (3 * hypL) := by
    have hL_exp : Real.exp (2 * (4 * Real.log ((27 : ℝ) / 4))) = ((27 : ℝ) / 4) ^ 8 := by
      have harg : 2 * (4 * Real.log ((27 : ℝ) / 4)) = Real.log (((27 : ℝ) / 4) ^ 8) := by
        rw [Real.log_pow]; ring
      rw [harg, Real.exp_log (by positivity)]
    have hR_exp : Real.exp (3 * hypL) = (Real.exp hypL) ^ 3 := by
      rw [show (3 : ℝ) * hypL = ((3 : ℕ) : ℝ) * hypL by norm_num, Real.exp_nat_mul]
    rw [hL_exp, hR_exp]
    have h190 : (190 : ℝ) ^ 3 < (Real.exp hypL) ^ 3 := by
      nlinarith [sq_nonneg (Real.exp hypL - 190)]
    have hrat : ((27 : ℝ) / 4) ^ 8 < (190 : ℝ) ^ 3 := by norm_num
    linarith
  have hlin := Real.exp_lt_exp.mp hexp_cmp
  linarith

/-- Exact hyperbolic triangle inequality check `hypL < 2 * hypR`
(via `cosh (2 * hypR) = 2 * (257/32)^2 - 1 = 262148/2048 > 197123/2048 = cosh hypL`),
needed to realize `hypEquilateral4` non-vacuously as a 4-leaf star tree over EVERY field `k`! -/
theorem hypL_lt_two_hypR : hypL < 2 * hypR := by
  have hL_nn : 0 ≤ hypL := Real.arcosh_nonneg (by norm_num)
  have hR_nn : 0 ≤ hypR := by unfold hypR; positivity
  have hcoshL : Real.cosh hypL = (197123 : ℝ) / 2048 := Real.cosh_arcosh (by norm_num)
  have hcosh2R : Real.cosh (2 * hypR) = (262148 : ℝ) / 2048 := by
    have hsq := Real.cosh_sq_sub_sinh_sq hypR
    rw [Real.cosh_two_mul, cosh_hypR] at *
    linarith
  by_contra hle
  push Not at hle
  have hmono : Real.cosh (2 * hypR) ≤ Real.cosh hypL :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by linarith), abs_of_nonneg hL_nn]; exact hle)
  linarith

/-- **Scaled Type-Block Center-Routing Upper Bound (Every Field `k`, Every Scale `c > 0`)**:
Because raw `F.wireDist ≤ 1` universally, matching hyperbolic distances with `R > 1` requires a
common positive scale factor `c > 0` (`scaledPrice F c`). By homogeneity of `w3Pad_center_routing_price_bound`:
`scaledPrice F c (w3Pad k) ≤ R * log₂(27/4)` whenever `scaledPrice F c (wireTensor k 3 j 2) ≤ R`! -/
theorem w3Pad_scaled_center_routing_price_bound {k : Type*} [Field k]
    (c : ℝ) (hc : 0 < c) (F : SpectralPoint k (Fin 4)) {R : ℝ} (hR : 0 ≤ R)
    (hd0 : scaledPrice F c (wireTensor k 3 0 2) ≤ R)
    (hd1 : scaledPrice F c (wireTensor k 3 1 2) ≤ R)
    (hd2 : scaledPrice F c (wireTensor k 3 2 2) ≤ R) :
    scaledPrice F c (w3Pad k) ≤ R * Real.logb 2 ((27 : ℝ) / 4) := by
  have hdiv : ∀ j : Fin 4, scaledPrice F c (wireTensor k 3 j 2) ≤ R → F.wireDist 3 j ≤ R / c := by
    intro j hj
    rw [le_div_iff₀ hc]
    have hj' : c * F.wireDist 3 j ≤ R := hj
    linarith
  have hraw := w3Pad_center_routing_price_bound F (div_nonneg hR (le_of_lt hc))
    (hdiv 0 hd0) (hdiv 1 hd1) (hdiv 2 hd2)
  have hmul := mul_le_mul_of_nonneg_left hraw (le_of_lt hc)
  have hcancel : c * (R / c * Real.logb 2 ((27 : ℝ) / 4)) = R * Real.logb 2 ((27 : ℝ) / 4) := by
    field_simp [ne_of_gt hc]
  unfold scaledPrice
  linarith

/-- **HEADLINE SCALED HUB-ROUTING BOUND FOR `T_{C_2}` ON `hypEquilateral4` (Char 2, Scale `c > 0`)**:
Over ANY field `k` of characteristic 2 (e.g. `ZMod 2`), for ANY positive scale `c > 0` and ANY
`F : SpectralPoint k (Fin 4)` whose scaled wire distances match `hypEquilateral4 ⊂ ℍ²`
(equilateral triangle of radius `R = 4 ln 2`, side `L = arcosh(197123/2048)` plus circumcenter `O`):
$$H_{F,c}(\mathrm{codeC2Pad}\ k) \;\le\; R \cdot \log_2\!\left(\frac{27}{4}\right) \;<\; \frac{3}{2} L.$$
Scope note: this proves a scaled hub-routing undercut on the non-monomial char-2 code `T_{C_2}`
(conditioned on including the hub/circumcenter `O`, and valid identically in trees since the
4-point space `{p₀, p₁, p₂, O}` is isometric to a 4-leaf star tree); it does NOT obstruct `ℍ²`
spectral realizability, and identifying `(3/2) * L` with the hyperbolic Crofton cut-integral
is paper-level. Non-vacuity (including `H_{F,c}(GHZ_{0,1,2}(2)) = (3/2) * L`) is proved below! -/
theorem hyperbolic_char2_crofton_no_go {k : Type*} [Field k] [CharP k 2]
    (c : ℝ) (hc : 0 < c) (F : SpectralPoint k (Fin 4))
    (hmatch : ∀ i j : Fin 4,
      scaledPrice F c (wireTensor k i j 2) = hypDist (hypEquilateral4 i) (hypEquilateral4 j)) :
    scaledPrice F c (codeC2Pad k) ≤ hypR * Real.logb 2 ((27 : ℝ) / 4) ∧
    scaledPrice F c (codeC2Pad k) < (3 / 2 : ℝ) * hypL := by
  have heq_price : scaledPrice F c (codeC2Pad k) = scaledPrice F c (w3Pad k) := by
    unfold scaledPrice SpectralPoint.price
    rw [F.map_equiv (codeC2Pad_equiv_w3Pad k)]
  rw [heq_price]
  have hR_nn : 0 ≤ hypR := by unfold hypR; positivity
  have hbd : scaledPrice F c (w3Pad k) ≤ hypR * Real.logb 2 ((27 : ℝ) / 4) := by
    refine w3Pad_scaled_center_routing_price_bound c hc F hR_nn ?_ ?_ ?_
    · rw [hmatch 3 0, hypEquilateral4_center_dist 0 (by decide)]
    · rw [hmatch 3 1, hypEquilateral4_center_dist 1 (by decide)]
    · rw [hmatch 3 2, hypEquilateral4_center_dist 2 (by decide)]
  exact ⟨hbd, lt_of_le_of_lt hbd hypR_log_lt_three_halves_hypL⟩

/-- **EXPLICIT NON-VACUITY WITNESS (Every Field `k`, incl. `CharP k 2` / `ZMod 2`)**:
Because `0 < hypL < 2 * hypR`, the 4-point hyperbolic metric on `hypEquilateral4 = {p₀, p₁, p₂, O}`
is isometric to a 4-leaf weighted star tree with leg lengths `w = hypL / 2 > 0` on `{0, 1, 2}` and
`u = hypR - hypL / 2 > 0` on `{3}` (total scale `c = hypR + hypL > 0`).
By `laminar_crofton_strassen_ghz_and_wire`, there exists a genuine `(c, F)` over EVERY field `k`
satisfying ALL 16 wire equations of `hmatch` AND `scaledPrice F c (ghzTensor k {0, 1, 2} 2) = (3/2) * hypL`! -/
theorem hypEquilateral4_scaled_spectralPoint_exists (k : Type*) [Field k] :
    ∃ (c : ℝ) (F : SpectralPoint k (Fin 4)), 0 < c ∧
      (∀ i j : Fin 4,
        scaledPrice F c (wireTensor k i j 2) = hypDist (hypEquilateral4 i) (hypEquilateral4 j)) ∧
      scaledPrice F c (ghzTensor k ({0, 1, 2} : Finset (Fin 4)) 2) = (3 / 2 : ℝ) * hypL := by
  classical
  have hL_pos : 0 < hypL := by
    unfold hypL
    have h1 : (1 : ℝ) < (197123 : ℝ) / 2048 := by norm_num
    have hnn : 0 ≤ Real.arcosh ((197123 : ℝ) / 2048) := Real.arcosh_nonneg (le_of_lt h1)
    by_contra hle
    push Not at hle
    have h0 : Real.arcosh ((197123 : ℝ) / 2048) = 0 := le_antisymm hle hnn
    have hcosh : Real.cosh (Real.arcosh ((197123 : ℝ) / 2048)) = (197123 : ℝ) / 2048 :=
      Real.cosh_arcosh (le_of_lt h1)
    rw [h0, Real.cosh_zero] at hcosh
    linarith
  have hR_pos : 0 < hypR := by unfold hypR; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hL2R : hypL < 2 * hypR := hypL_lt_two_hypR
  let w0 : ℝ := hypL / 2
  let u0 : ℝ := hypR - hypL / 2
  let c : ℝ := hypR + hypL
  have hw0_pos : 0 < w0 := by dsimp only [w0]; linarith
  have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have h41 : 1 ≤ 4 := by omega
  have h42 : 2 ≤ Fintype.card (Fin 4) := by simp
  let T : LamTree (Fin 4) := LaminarCroftonStrassen.rangeLamTree 4 0 4 h41 (by omega)
  have hval : T.IsValid := LaminarCroftonStrassen.rangeLamTree_isValid 4 0 4 h41 (by omega)
  have hcover : T.leaves = Finset.univ := by
    rw [LaminarCroftonStrassen.rangeLamTree_leaves]
    ext j; simp
  let paths : Fin 4 → LaminarDecomposition.SubtreePath T := fun i =>
    LaminarCroftonStrassen.rangeLeafPath 4 0 4 h41 (by omega) i (Nat.zero_le _) (by simp)
  have hleaf : ∀ i : Fin 4, (paths i).target.leaves = {i} := fun i => by
    dsimp only [paths]; rw [LaminarCroftonStrassen.rangeLeafPath_target]; rfl
  have hproper : ∀ i : Fin 4, LaminarWeights.Crosses (paths i).target.leaves Finset.univ := by
    intro i; rw [hleaf i]
    refine ⟨⟨i, by simp⟩, ?_⟩
    by_cases hi0 : i = 0
    · exact ⟨1, by simp [hi0]⟩
    · exact ⟨0, by simp [Ne.symm hi0]⟩
  let wt : Fin 4 → ℝ := fun i => if i = 3 then u0 / c else w0 / c
  have hwt_nn : ∀ i : Fin 4, 0 ≤ wt i := fun i => by
    dsimp only [wt]; split_ifs <;> positivity
  have hwt_sum : ∑ i : Fin 4, wt i = 1 := by
    rw [Fin.sum_univ_four]
    dsimp only [wt, w0, u0, c]
    simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
    field_simp [ne_of_gt hc_pos]
    ring
  obtain ⟨F, _, hghz, hwire⟩ :=
    LaminarCroftonStrassen.laminar_crofton_strassen_ghz_and_wire (k := k)
      hval hcover h42 paths hproper wt hwt_nn hwt_sum
  refine ⟨c, F, hc_pos, fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [hypDist_self]
      unfold scaledPrice
      change c * F.wireDist i i = 0
      rw [F.wireDist_self, mul_zero]
    · have hwd := hwire i j hij
      have hcross_iff : ∀ l : Fin 4,
          LaminarWeights.Crosses (paths l).target.leaves {i, j} ↔ l = i ∨ l = j := by
        intro l; rw [hleaf l]
        constructor
        · rintro ⟨⟨x, hx⟩, _⟩
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert] at hx
          rcases hx with ⟨rfl, h1 | h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        · rintro (rfl | rfl)
          · exact ⟨⟨l, by simp⟩, ⟨j, by simp [Ne.symm hij]⟩⟩
          · exact ⟨⟨l, by simp⟩, ⟨i, by simp [hij]⟩⟩
      have hsum_ij : (∑ l : Fin 4,
          if LaminarWeights.Crosses (paths l).target.leaves {i, j} then wt l else 0) =
          wt i + wt j := by
        have h1 : (∑ l : Fin 4,
            if LaminarWeights.Crosses (paths l).target.leaves {i, j} then wt l else 0) =
            ∑ l : Fin 4, if l ∈ ({i, j} : Finset (Fin 4)) then wt l else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hiff : LaminarWeights.Crosses (paths l).target.leaves {i, j} ↔
              l ∈ ({i, j} : Finset (Fin 4)) := by rw [hcross_iff l]; simp
          by_cases h : l ∈ ({i, j} : Finset (Fin 4))
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hij]
      rw [hsum_ij] at hwd
      unfold scaledPrice
      change c * F.wireDist i j = hypDist (hypEquilateral4 i) (hypEquilateral4 j)
      rw [hwd]
      by_cases hi3 : i = 3
      · subst hi3
        have hj3 : j ≠ 3 := Ne.symm hij
        rw [hypEquilateral4_center_dist j hj3]
        dsimp only [wt, w0, u0, c]
        rw [if_pos rfl, if_neg hj3]
        field_simp [ne_of_gt hc_pos]; ring
      · by_cases hj3 : j = 3
        · subst hj3
          rw [hypDist_comm, hypEquilateral4_center_dist i hi3]
          dsimp only [wt, w0, u0, c]
          rw [if_neg hi3, if_pos rfl]
          field_simp [ne_of_gt hc_pos]; ring
        · rw [hypEquilateral4_side_dist i j hi3 hj3 hij]
          dsimp only [wt, w0, u0, c]
          rw [if_neg hi3, if_neg hj3]
          field_simp [ne_of_gt hc_pos]; ring
  · have hg := hghz ({0, 1, 2} : Finset (Fin 4)) (by decide)
    have hcr012 : ∀ l : Fin 4,
        LaminarWeights.Crosses (paths l).target.leaves ({0, 1, 2} : Finset (Fin 4)) ↔ l ≠ 3 := by
      intro l; rw [hleaf l]
      constructor
      · rintro ⟨⟨x, hx⟩, _⟩
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert] at hx
        rcases hx with ⟨rfl, hmem⟩
        intro h3; subst h3; simp at hmem
      · intro hne
        fin_cases l
        · exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
        · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
        · exact ⟨⟨2, by simp⟩, ⟨0, by simp⟩⟩
        · exact absurd rfl hne
    have hsum012 : (∑ l : Fin 4,
        if LaminarWeights.Crosses (paths l).target.leaves ({0, 1, 2} : Finset (Fin 4)) then wt l else 0) =
        wt 0 + wt 1 + wt 2 := by
      rw [Fin.sum_univ_four]
      have h0 : LaminarWeights.Crosses (paths 0).target.leaves ({0, 1, 2} : Finset (Fin 4)) :=
        (hcr012 0).mpr (by decide)
      have h1 : LaminarWeights.Crosses (paths 1).target.leaves ({0, 1, 2} : Finset (Fin 4)) :=
        (hcr012 1).mpr (by decide)
      have h2 : LaminarWeights.Crosses (paths 2).target.leaves ({0, 1, 2} : Finset (Fin 4)) :=
        (hcr012 2).mpr (by decide)
      have h3 : ¬ LaminarWeights.Crosses (paths 3).target.leaves ({0, 1, 2} : Finset (Fin 4)) :=
        fun h => (hcr012 3).mp h rfl
      rw [if_pos h0, if_pos h1, if_pos h2, if_neg h3, add_zero]
    rw [hsum012] at hg
    unfold scaledPrice
    change c * F.ghzPrice ({0, 1, 2} : Finset (Fin 4)) = (3 / 2 : ℝ) * hypL
    rw [hg]
    dsimp only [wt, w0, c]
    simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
    field_simp [ne_of_gt hc_pos]
    ring

/-- **NON-VACUOUS COMBINED WITNESS IN CHARACTERISTIC 2 (e.g. `ZMod 2`)**:
Simultaneously exhibits a genuine `(c, F)` matching ALL 16 pairwise distances of `hypEquilateral4`
AND `scaledPrice F c (ghzTensor k {0, 1, 2} 2) = (3/2) * hypL` over any characteristic-2 field `k`,
AND establishes the strict undercut
`scaledPrice F c (codeC2Pad k) ≤ hypR * log₂(27/4) < (3/2) * hypL = scaledPrice F c (ghzTensor k {0, 1, 2} 2)`! -/
theorem hypEquilateral4_char2_nonvacuous_strict_gap {k : Type*} [Field k] [CharP k 2] :
    ∃ (c : ℝ) (F : SpectralPoint k (Fin 4)), 0 < c ∧
      (∀ i j : Fin 4,
        scaledPrice F c (wireTensor k i j 2) = hypDist (hypEquilateral4 i) (hypEquilateral4 j)) ∧
      scaledPrice F c (ghzTensor k ({0, 1, 2} : Finset (Fin 4)) 2) = (3 / 2 : ℝ) * hypL ∧
      scaledPrice F c (codeC2Pad k) ≤ hypR * Real.logb 2 ((27 : ℝ) / 4) ∧
      scaledPrice F c (codeC2Pad k) < scaledPrice F c (ghzTensor k ({0, 1, 2} : Finset (Fin 4)) 2) := by
  obtain ⟨c, F, hc, hmatch, hghz⟩ := hypEquilateral4_scaled_spectralPoint_exists k
  obtain ⟨hbd, hlt⟩ := hyperbolic_char2_crofton_no_go c hc F hmatch
  exact ⟨c, F, hc, hmatch, hghz, hbd, by rwa [hghz]⟩

end HyperbolicNoGo

end HyperbolicCharPNoGo

end HyperbolicTensorSpectrum
