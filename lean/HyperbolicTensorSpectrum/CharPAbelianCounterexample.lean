import HyperbolicTensorSpectrum.FlatteningRank
import HyperbolicTensorSpectrum.UnboundedBeyondCut
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Characteristic-3 Counterexample: Abelian Subgroup Codes Break the Laminar Obstruction Lemma

Formalizes the characteristic-3 abelian-code counterexample
to the laminar obstruction lemma outside shared-index monomials:

While our `LaminarObstruction.lean` proves that the **Laminar Small-Rank Obstruction Lemma**
(`1 ≤ ∑_t k_t / r_t(M)`) holds for ALL shared-index monomials over EVERY field `k` (including
characteristic `p`), it **FAILS** for general abelian subgroup codes `T_C` when `char k ∣ |C|`!

## Exact Machine-Verified Witness (`n = 2`, `char k = 3`)
Over ANY field `k` of characteristic 3 (e.g., `k = ZMod 3`), let `J = Fin 3` and consider the
abelian subgroup code
$$C = \{(a, b, c) \in (\mathbb{F}_3^2)^3 : a + b + c = 0\}$$
encoded as a 3-site `SiteTensor k (Fin 3)` of local dimensions `(9, 9, 9)`:
1. `codeTensor_flatteningRank`: For every singleton cut `cut_j` (`j ∈ Fin 3`),
   `(flattenMatrix (· == j) (codeTensor k)).rank = 9`.
2. `codeTensor_eq_sum_three`: Via the Croot–Lev–Pach polynomial identity
   `T_C(a,b,c) = (1 - (a₀+b₀+c₀)²)(1 - (a₁+b₁+c₁)²)` over characteristic 3, we exhibit THREE
   explicit tensors `D₀, D₁, D₂ : SiteTensor k (Fin 3)` of dimensions `(9, 9, 9)` such that
   `codeTensor k = sumSameDims ![D₀, D₁, D₂]` entrywise!
3. `D0_rank_le_three`, `D1_rank_le_three`, `D2_rank_le_one`:
   - `(flattenMatrix (· == 0) D₀).rank ≤ 3`
   - `(flattenMatrix (· == 1) D₁).rank ≤ 3`
   - `(flattenMatrix (· == 2) D₂).rank ≤ 1`
4. `char3_abelian_code_breaks_laminar_obstruction`:
   $$\frac{\mathrm{rank}_0(D_0)}{r_0(T_C)} + \frac{\mathrm{rank}_1(D_1)}{r_1(T_C)} +
     \frac{\mathrm{rank}_2(D_2)}{r_2(T_C)} \le \frac{7}{9} < 1.$$
-/

open scoped BigOperators
open HyperbolicTensorSpectrum.SiteTensor

namespace HyperbolicTensorSpectrum

namespace CharPAbelianCounterexample

section GeneralChar3

variable {k : Type*} [Field k] [CharP k 3]

/-- Embedding of `Fin 3` into a field `k` of characteristic 3. -/
def toF (x : Fin 3) : k := (x.val : k)

/-- Characteristic-3 indicator `1 - (x + y + z)^2`: equals `1` iff `x + y + z ≡ 0 (mod 3)`, else `0`. -/
theorem char3_poly_eq_indicator (x y z : Fin 3) :
    (1 : k) - (toF x + toF y + toF z) ^ 2 =
      if (x.val + y.val + z.val) % 3 = 0 then (1 : k) else 0 := by
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  let n : ℕ := x.val + y.val + z.val
  have hsum : toF x + toF y + toF z = ((n % 3 : ℕ) : k) := by
    have h1 : toF x + toF y + toF z = (n : k) := by simp [toF, n]
    have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    rw [h1]
    conv_lhs => rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h3, zero_mul, zero_add]
  rw [hsum]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  change (1 : k) - ((n % 3 : ℕ) : k) ^ 2 = if n % 3 = 0 then (1 : k) else 0
  interval_cases (n % 3)
  · simp
  · simp
  · simp only [Nat.cast_ofNat, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    linear_combination -h3

/-- Helper: unpack a `Fin 9` index into its two `Fin 3` coordinates `(c₀, c₁)`. -/
def unpack9 (i : Fin 9) : Fin 3 × Fin 3 :=
  (finProdFinEquiv (m := 3) (n := 3)).symm i

/-- Helper: pack `(c₀, c₁) : Fin 3 × Fin 3` into `Fin 9`. -/
def pack9 (p : Fin 3 × Fin 3) : Fin 9 :=
  finProdFinEquiv (m := 3) (n := 3) p

/-- The 3-site abelian subgroup code tensor `T_C` for `C = {(a,b,c) ∈ (𝔽₃²)³ : a + b + c = 0}`. -/
def codeTensor (k : Type*) [Field k] : SiteTensor k (Fin 3) where
  dims _ := 9
  coeff idx :=
    let a := unpack9 (idx 0)
    let b := unpack9 (idx 1)
    let c := unpack9 (idx 2)
    if (a.1.val + b.1.val + c.1.val) % 3 = 0 ∧ (a.2.val + b.2.val + c.2.val) % 3 = 0 then 1 else 0

/-- Polynomial formula for `codeTensor` in characteristic 3:
`T_C(a,b,c) = (1 - (a₀+b₀+c₀)²)(1 - (a₁+b₁+c₁)²)`. -/
theorem codeTensor_coeff_eq_poly (idx : ∀ _ : Fin 3, Fin 9) :
    (codeTensor k).coeff idx =
      ((1 : k) - (toF (unpack9 (idx 0)).1 + toF (unpack9 (idx 1)).1 + toF (unpack9 (idx 2)).1) ^ 2) *
      ((1 : k) - (toF (unpack9 (idx 0)).2 + toF (unpack9 (idx 1)).2 + toF (unpack9 (idx 2)).2) ^ 2) := by
  rw [char3_poly_eq_indicator, char3_poly_eq_indicator]
  dsimp only [codeTensor]
  split_ifs <;> simp_all

/-- Explicit slice `D₀` (degree ≤ 1 in `a`, spanned by `{1, a₀, a₁}` ⇒ site-0 rank ≤ 3). -/
def sliceD0 (k : Type*) [Field k] : SiteTensor k (Fin 3) where
  dims _ := 9
  coeff idx :=
    let a0 : k := toF (unpack9 (idx 0)).1
    let a1 : k := toF (unpack9 (idx 0)).2
    let b0 : k := toF (unpack9 (idx 1)).1
    let b1 : k := toF (unpack9 (idx 1)).2
    let c0 : k := toF (unpack9 (idx 2)).1
    let c1 : k := toF (unpack9 (idx 2)).2
    let g00 := 1 - (b0 + c0) ^ 2
    let g01 := 1 - (b1 + c1) ^ 2
    let g10 := -(2 : k) * (b0 + c0)
    let g11 := -(2 : k) * (b1 + c1)
    1 * (g00 * g01) + a0 * (g10 * g01) + a1 * (g00 * g11)

/-- Explicit slice `D₁` (degree ≥ 2 in `a`, degree ≤ 1 in `b`, spanned by `{1, b₀, b₁}` ⇒ site-1 rank ≤ 3). -/
def sliceD1 (k : Type*) [Field k] : SiteTensor k (Fin 3) where
  dims _ := 9
  coeff idx :=
    let a0 : k := toF (unpack9 (idx 0)).1
    let a1 : k := toF (unpack9 (idx 0)).2
    let b0 : k := toF (unpack9 (idx 1)).1
    let b1 : k := toF (unpack9 (idx 1)).2
    let c0 : k := toF (unpack9 (idx 2)).1
    let c1 : k := toF (unpack9 (idx 2)).2
    1 * (4 * a0 * a1 * c0 * c1 - a0 ^ 2 * (1 - c1 ^ 2) - a1 ^ 2 * (1 - c0 ^ 2) +
         2 * a0 ^ 2 * a1 * c1 + 2 * a0 * a1 ^ 2 * c0 + a0 ^ 2 * a1 ^ 2) +
    b0 * (4 * a0 * a1 * c1 + 2 * a1 ^ 2 * c0 + 2 * a0 * a1 ^ 2) +
    b1 * (4 * a0 * a1 * c0 + 2 * a0 ^ 2 * c1 + 2 * a0 ^ 2 * a1)

/-- Explicit slice `D₂` (degree ≥ 2 in `a`, degree = 2 in `b`, degree 0 in `c` ⇒ site-2 rank ≤ 1). -/
def sliceD2 (k : Type*) [Field k] : SiteTensor k (Fin 3) where
  dims _ := 9
  coeff idx :=
    let a0 : k := toF (unpack9 (idx 0)).1
    let a1 : k := toF (unpack9 (idx 0)).2
    let b0 : k := toF (unpack9 (idx 1)).1
    let b1 : k := toF (unpack9 (idx 1)).2
    (4 * a0 * a1 * b0 * b1 + a0 ^ 2 * b1 ^ 2 + a1 ^ 2 * b0 ^ 2) * (1 : k)

/-- Exact entrywise decomposition `T_C = D₀ + D₁ + D₂` over every field of characteristic 3! -/
theorem codeTensor_coeff_eq_sum_slices (idx : ∀ _ : Fin 3, Fin 9) :
    (codeTensor k).coeff idx =
      (sliceD0 k).coeff idx + (sliceD1 k).coeff idx + (sliceD2 k).coeff idx := by
  rw [codeTensor_coeff_eq_poly]
  dsimp only [sliceD0, sliceD1, sliceD2]
  ring

/-- Helper: a matrix of the form `M r c = ∑ s : Fin m, u s r * v s c` has `M.rank ≤ m`. -/
theorem matrix_rank_le_of_sum_outer {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] {m : ℕ}
    (M : Matrix R C k) (u : Fin m → R → k) (v : Fin m → C → k)
    (hM : ∀ r c, M r c = ∑ s : Fin m, u s r * v s c) :
    M.rank ≤ m := by
  let U : Matrix R (Fin m) k := fun r s => u s r
  let V : Matrix (Fin m) C k := fun s c => v s c
  have hfac : M = U * V := by
    ext r c
    rw [hM r c, Matrix.mul_apply]
  rw [hfac]
  calc
    (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin m) := Matrix.rank_le_card_width U
    _ = m := Fintype.card_fin m

/-- Site-0 flattening rank of `D₀` is at most `3`. -/
theorem sliceD0_rank_le_three :
    (flattenMatrix (fun j : Fin 3 => decide (j = 0)) (sliceD0 k)).rank ≤ 3 := by
  let cut : Fin 3 → Bool := fun j => decide (j = 0)
  have h0 : cut 0 = true := rfl
  have h1 : cut 1 = false := rfl
  have h2 : cut 2 = false := rfl
  refine matrix_rank_le_of_sum_outer _
    (fun s r => match s with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => toF (unpack9 (r ⟨0, h0⟩)).1
      | ⟨2, _⟩ => toF (unpack9 (r ⟨0, h0⟩)).2)
    (fun s c =>
      let b0 : k := toF (unpack9 (c ⟨1, h1⟩)).1
      let b1 : k := toF (unpack9 (c ⟨1, h1⟩)).2
      let c0 : k := toF (unpack9 (c ⟨2, h2⟩)).1
      let c1 : k := toF (unpack9 (c ⟨2, h2⟩)).2
      let g00 := 1 - (b0 + c0) ^ 2
      let g01 := 1 - (b1 + c1) ^ 2
      let g10 := -(2 : k) * (b0 + c0)
      let g11 := -(2 : k) * (b1 + c1)
      match s with
      | ⟨0, _⟩ => g00 * g01
      | ⟨1, _⟩ => g10 * g01
      | ⟨2, _⟩ => g00 * g11)
    (fun r c => by
      let idx := (splitIdxEquiv (sliceD0 k) cut).symm (r, c)
      have hidx0 : idx 0 = r ⟨0, h0⟩ := splitIdxEquiv_symm_of_true _ cut r c h0
      have hidx1 : idx 1 = c ⟨1, h1⟩ := splitIdxEquiv_symm_of_false _ cut r c h1
      have hidx2 : idx 2 = c ⟨2, h2⟩ := splitIdxEquiv_symm_of_false _ cut r c h2
      change (sliceD0 k).coeff idx = _
      simp only [sliceD0, Fin.sum_univ_three, hidx0, hidx1, hidx2])

/-- Site-1 flattening rank of `D₁` is at most `3`. -/
theorem sliceD1_rank_le_three :
    (flattenMatrix (fun j : Fin 3 => decide (j = 1)) (sliceD1 k)).rank ≤ 3 := by
  let cut : Fin 3 → Bool := fun j => decide (j = 1)
  have h0 : cut 0 = false := rfl
  have h1 : cut 1 = true := rfl
  have h2 : cut 2 = false := rfl
  refine matrix_rank_le_of_sum_outer _
    (fun s r => match s with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => toF (unpack9 (r ⟨1, h1⟩)).1
      | ⟨2, _⟩ => toF (unpack9 (r ⟨1, h1⟩)).2)
    (fun s c =>
      let a0 : k := toF (unpack9 (c ⟨0, h0⟩)).1
      let a1 : k := toF (unpack9 (c ⟨0, h0⟩)).2
      let c0 : k := toF (unpack9 (c ⟨2, h2⟩)).1
      let c1 : k := toF (unpack9 (c ⟨2, h2⟩)).2
      match s with
      | ⟨0, _⟩ => 4 * a0 * a1 * c0 * c1 - a0 ^ 2 * (1 - c1 ^ 2) - a1 ^ 2 * (1 - c0 ^ 2) +
                  2 * a0 ^ 2 * a1 * c1 + 2 * a0 * a1 ^ 2 * c0 + a0 ^ 2 * a1 ^ 2
      | ⟨1, _⟩ => 4 * a0 * a1 * c1 + 2 * a1 ^ 2 * c0 + 2 * a0 * a1 ^ 2
      | ⟨2, _⟩ => 4 * a0 * a1 * c0 + 2 * a0 ^ 2 * c1 + 2 * a0 ^ 2 * a1)
    (fun r c => by
      let idx := (splitIdxEquiv (sliceD1 k) cut).symm (r, c)
      have hidx0 : idx 0 = c ⟨0, h0⟩ := splitIdxEquiv_symm_of_false _ cut r c h0
      have hidx1 : idx 1 = r ⟨1, h1⟩ := splitIdxEquiv_symm_of_true _ cut r c h1
      have hidx2 : idx 2 = c ⟨2, h2⟩ := splitIdxEquiv_symm_of_false _ cut r c h2
      change (sliceD1 k).coeff idx = _
      simp only [sliceD1, Fin.sum_univ_three, hidx0, hidx1, hidx2])

/-- Site-2 flattening rank of `D₂` is at most `1`. -/
theorem sliceD2_rank_le_one :
    (flattenMatrix (fun j : Fin 3 => decide (j = 2)) (sliceD2 k)).rank ≤ 1 := by
  let cut : Fin 3 → Bool := fun j => decide (j = 2)
  have h0 : cut 0 = false := rfl
  have h1 : cut 1 = false := rfl
  have h2 : cut 2 = true := rfl
  refine matrix_rank_le_of_sum_outer _
    (fun _ _ => (1 : k))
    (fun _ c =>
      let a0 : k := toF (unpack9 (c ⟨0, h0⟩)).1
      let a1 : k := toF (unpack9 (c ⟨0, h0⟩)).2
      let b0 : k := toF (unpack9 (c ⟨1, h1⟩)).1
      let b1 : k := toF (unpack9 (c ⟨1, h1⟩)).2
      4 * a0 * a1 * b0 * b1 + a0 ^ 2 * b1 ^ 2 + a1 ^ 2 * b0 ^ 2)
    (fun r c => by
      let idx := (splitIdxEquiv (sliceD2 k) cut).symm (r, c)
      have hidx0 : idx 0 = c ⟨0, h0⟩ := splitIdxEquiv_symm_of_false _ cut r c h0
      have hidx1 : idx 1 = c ⟨1, h1⟩ := splitIdxEquiv_symm_of_false _ cut r c h1
      change (sliceD2 k).coeff idx = _
      simp only [sliceD2, Fin.sum_univ_one, hidx0, hidx1]
      ring)

/-- Helper: additive inverse modulo 3 on `Fin 3`. -/
def negFin3 (x : Fin 3) : Fin 3 :=
  ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem add_negFin3_mod3 (x y : Fin 3) :
    (x.val + (negFin3 y).val) % 3 = 0 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

/-- Exact singleton flattening rank of `codeTensor`: equals `9` at every site `j ∈ Fin 3`! -/
theorem codeTensor_flatteningRank (j : Fin 3) :
    (flattenMatrix (fun i : Fin 3 => decide (i = j)) (codeTensor k)).rank = 9 := by
  let cut : Fin 3 → Bool := fun i => decide (i = j)
  have hle : (flattenMatrix cut (codeTensor k)).rank ≤ 9 := by
    calc
      (flattenMatrix cut (codeTensor k)).rank
        ≤ Fintype.card (LeftIdx (codeTensor k) cut) := Matrix.rank_le_card_height _
      _ = 9 := by
        let e : LeftIdx (codeTensor k) cut ≃ Fin 9 :=
          { toFun := fun r => r ⟨j, by simp [cut]⟩
            invFun := fun x i =>
              have hi : i.val = j := of_decide_eq_true i.property
              hi ▸ x
            left_inv := fun r => by
              funext ⟨i, hi⟩
              have hij : i = j := of_decide_eq_true hi
              subst hij; rfl
            right_inv := fun x => rfl }
        rw [Fintype.card_congr e, Fintype.card_fin]
  have hge : 9 ≤ (flattenMatrix cut (codeTensor k)).rank := by
    -- Pick a 9×9 identity submatrix by setting one complementary leg to `-x` and the other to `0`!
    let other : Fin 3 := if j = 0 then 1 else 0
    have hother_ne : other ≠ j := by fin_cases j <;> decide
    let fL : Fin 9 → LeftIdx (codeTensor k) cut := fun x i => x
    let fR : Fin 9 → RightIdx (codeTensor k) cut := fun y i =>
      if i.val = other then
        pack9 (negFin3 (unpack9 y).1, negFin3 (unpack9 y).2)
      else pack9 (0, 0)
    have hsub : (flattenMatrix cut (codeTensor k)).submatrix fL fR = (1 : Matrix (Fin 9) (Fin 9) k) := by
      ext x y
      let idx := (splitIdxEquiv (codeTensor k) cut).symm (fL x, fR y)
      change (codeTensor k).coeff idx = if x = y then 1 else 0
      have hunpack : ∀ a : Fin 3 × Fin 3, unpack9 (pack9 a) = a := fun a =>
        (finProdFinEquiv (m := 3) (n := 3)).symm_apply_apply a
      -- Case-split on `j : Fin 3`!
      fin_cases j
      · have h0 : cut 0 = true := rfl
        have h1 : cut 1 = false := rfl
        have h2 : cut 2 = false := rfl
        have hidx0 : idx 0 = fL x ⟨0, h0⟩ := splitIdxEquiv_symm_of_true _ cut _ _ h0
        have hidx1 : idx 1 = fR y ⟨1, h1⟩ := splitIdxEquiv_symm_of_false _ cut _ _ h1
        have hidx2 : idx 2 = fR y ⟨2, h2⟩ := splitIdxEquiv_symm_of_false _ cut _ _ h2
        have hoth : other = 1 := rfl
        have hfR1 : fR y ⟨1, h1⟩ = pack9 (negFin3 (unpack9 y).1, negFin3 (unpack9 y).2) := by
          simp [fR, hoth]; rfl
        have hfR2 : fR y ⟨2, h2⟩ = pack9 (0, 0) := by
          simp [fR, hoth]; rfl
        simp only [codeTensor, hidx0, hidx1, hidx2, fL, hfR1, hfR2, hunpack, Fin.val_zero, add_zero]
        have hiff :
            ((unpack9 x).1.val + (negFin3 (unpack9 y).1).val) % 3 = 0 ∧
            ((unpack9 x).2.val + (negFin3 (unpack9 y).2).val) % 3 = 0 ↔ x = y := by
          rw [add_negFin3_mod3, add_negFin3_mod3]
          constructor
          · rintro ⟨h1, h2⟩
            exact (finProdFinEquiv (m := 3) (n := 3)).symm.injective (Prod.ext h1 h2)
          · rintro rfl; exact ⟨rfl, rfl⟩
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · rfl
      · have h0 : cut 0 = false := rfl
        have h1 : cut 1 = true := rfl
        have h2 : cut 2 = false := rfl
        have hidx0 : idx 0 = fR y ⟨0, h0⟩ := splitIdxEquiv_symm_of_false _ cut _ _ h0
        have hidx1 : idx 1 = fL x ⟨1, h1⟩ := splitIdxEquiv_symm_of_true _ cut _ _ h1
        have hidx2 : idx 2 = fR y ⟨2, h2⟩ := splitIdxEquiv_symm_of_false _ cut _ _ h2
        have hoth : other = 0 := rfl
        have hfR0 : fR y ⟨0, h0⟩ = pack9 (negFin3 (unpack9 y).1, negFin3 (unpack9 y).2) := by
          simp [fR, hoth]; rfl
        have hfR2 : fR y ⟨2, h2⟩ = pack9 (0, 0) := by
          simp [fR, hoth]; rfl
        simp only [codeTensor, hidx0, hidx1, hidx2, fL, hfR0, hfR2, hunpack, Fin.val_zero, add_zero]
        have hiff :
            ((negFin3 (unpack9 y).1).val + (unpack9 x).1.val) % 3 = 0 ∧
            ((negFin3 (unpack9 y).2).val + (unpack9 x).2.val) % 3 = 0 ↔ x = y := by
          rw [Nat.add_comm (negFin3 _).val _, Nat.add_comm (negFin3 _).val _,
            add_negFin3_mod3, add_negFin3_mod3]
          constructor
          · rintro ⟨h1, h2⟩
            exact (finProdFinEquiv (m := 3) (n := 3)).symm.injective (Prod.ext h1 h2)
          · rintro rfl; exact ⟨rfl, rfl⟩
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · rfl
      · have h0 : cut 0 = false := rfl
        have h1 : cut 1 = false := rfl
        have h2 : cut 2 = true := rfl
        have hidx0 : idx 0 = fR y ⟨0, h0⟩ := splitIdxEquiv_symm_of_false _ cut _ _ h0
        have hidx1 : idx 1 = fR y ⟨1, h1⟩ := splitIdxEquiv_symm_of_false _ cut _ _ h1
        have hidx2 : idx 2 = fL x ⟨2, h2⟩ := splitIdxEquiv_symm_of_true _ cut _ _ h2
        have hoth : other = 0 := rfl
        have hfR0 : fR y ⟨0, h0⟩ = pack9 (negFin3 (unpack9 y).1, negFin3 (unpack9 y).2) := by
          simp [fR, hoth]; rfl
        have hfR1 : fR y ⟨1, h1⟩ = pack9 (0, 0) := by
          simp [fR, hoth]; rfl
        simp only [codeTensor, hidx0, hidx1, hidx2, fL, hfR0, hfR1, hunpack, Fin.val_zero, add_zero]
        have hiff :
            ((negFin3 (unpack9 y).1).val + (unpack9 x).1.val) % 3 = 0 ∧
            ((negFin3 (unpack9 y).2).val + (unpack9 x).2.val) % 3 = 0 ↔ x = y := by
          rw [Nat.add_comm (negFin3 _).val _, Nat.add_comm (negFin3 _).val _,
            add_negFin3_mod3, add_negFin3_mod3]
          constructor
          · rintro ⟨h1, h2⟩
            exact (finProdFinEquiv (m := 3) (n := 3)).symm.injective (Prod.ext h1 h2)
          · rintro rfl; exact ⟨rfl, rfl⟩
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · rfl
    -- Show `rank(M.submatrix fL fR) ≤ rank M` via matrix factorization `L' * M * R'`!
    have hle_sub : ((flattenMatrix cut (codeTensor k)).submatrix fL fR).rank ≤
        (flattenMatrix cut (codeTensor k)).rank := by
      let L' : Matrix (Fin 9) (LeftIdx (codeTensor k) cut) k :=
        fun x r => if fL x = r then 1 else 0
      let R' : Matrix (RightIdx (codeTensor k) cut) (Fin 9) k :=
        fun c y => if fR y = c then 1 else 0
      have hfac : (flattenMatrix cut (codeTensor k)).submatrix fL fR =
          L' * flattenMatrix cut (codeTensor k) * R' := by
        ext x y
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single (fR y)]
        · rw [Finset.sum_eq_single (fL x)]
          · simp [L', R']
          · intro r _ hr; simp [L', Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c _ hc; simp [R', Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hfac]
      exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hle_sub
    exact hle_sub
  exact le_antisymm hle hge

/-- **HEADLINE COUNTEREXAMPLE (Characteristic-3 Breakdown of Laminar Obstruction for Abelian Codes)**:
Over ANY field `k` of characteristic 3, the 3-party abelian subgroup code
`C = {(a,b,c) ∈ (𝔽₃²)³ : a + b + c = 0}` satisfies:
- Every singleton cut has exact rank `r_j(T_C) = 9`,
- `T_C = D₀ + D₁ + D₂` entrywise,
- YET the laminar normalized rank sum is STRICTLY LESS THAN 1:
  $$\frac{\mathrm{rank}_0(D_0)}{r_0(T_C)} + \frac{\mathrm{rank}_1(D_1)}{r_1(T_C)} +
    \frac{\mathrm{rank}_2(D_2)}{r_2(T_C)} \le \frac{7}{9} < 1!$$
This contrasts sharply with `laminar_small_rank_obstruction` (which proves `≥ 1` for all
shared-index monomials over every field, including characteristic 3). -/
theorem char3_abelian_code_breaks_laminar_obstruction :
    (∀ idx : ∀ _ : Fin 3, Fin 9,
      (codeTensor k).coeff idx =
        (sliceD0 k).coeff idx + (sliceD1 k).coeff idx + (sliceD2 k).coeff idx) ∧
    (∀ j : Fin 3, (flattenMatrix (fun i => decide (i = j)) (codeTensor k)).rank = 9) ∧
    (((flattenMatrix (fun i => decide (i = 0)) (sliceD0 k)).rank : ℝ) /
        ((flattenMatrix (fun i => decide (i = 0)) (codeTensor k)).rank : ℝ) +
     ((flattenMatrix (fun i => decide (i = 1)) (sliceD1 k)).rank : ℝ) /
        ((flattenMatrix (fun i => decide (i = 1)) (codeTensor k)).rank : ℝ) +
     ((flattenMatrix (fun i => decide (i = 2)) (sliceD2 k)).rank : ℝ) /
        ((flattenMatrix (fun i => decide (i = 2)) (codeTensor k)).rank : ℝ) ≤ (7 : ℝ) / 9) := by
  refine ⟨codeTensor_coeff_eq_sum_slices, codeTensor_flatteningRank, ?_⟩
  rw [codeTensor_flatteningRank 0, codeTensor_flatteningRank 1, codeTensor_flatteningRank 2]
  have h0 : ((flattenMatrix (fun i => decide (i = 0)) (sliceD0 k)).rank : ℝ) ≤ 3 := by
    exact_mod_cast sliceD0_rank_le_three (k := k)
  have h1 : ((flattenMatrix (fun i => decide (i = 1)) (sliceD1 k)).rank : ℝ) ≤ 3 := by
    exact_mod_cast sliceD1_rank_le_three (k := k)
  have h2 : ((flattenMatrix (fun i => decide (i = 2)) (sliceD2 k)).rank : ℝ) ≤ 1 := by
    exact_mod_cast sliceD2_rank_le_one (k := k)
  norm_num
  linarith

end GeneralChar3

/-- Concrete instantiation over the prime field `ZMod 3`. -/
theorem zmod3_abelian_code_breaks_laminar_obstruction :
    (((flattenMatrix (fun i => decide (i = 0)) (sliceD0 (ZMod 3))).rank : ℝ) /
        ((flattenMatrix (fun i => decide (i = 0)) (codeTensor (ZMod 3))).rank : ℝ) +
     ((flattenMatrix (fun i => decide (i = 1)) (sliceD1 (ZMod 3))).rank : ℝ) /
        ((flattenMatrix (fun i => decide (i = 1)) (codeTensor (ZMod 3))).rank : ℝ) +
     ((flattenMatrix (fun i => decide (i = 2)) (sliceD2 (ZMod 3))).rank : ℝ) /
        ((flattenMatrix (fun i => decide (i = 2)) (codeTensor (ZMod 3))).rank : ℝ) < 1) := by
  have h := (char3_abelian_code_breaks_laminar_obstruction (k := ZMod 3)).2.2
  linarith

end CharPAbelianCounterexample

end HyperbolicTensorSpectrum
