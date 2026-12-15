import HyperbolicTensorSpectrum.SiteTensor
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Concrete Flattening Matrix Rank as a Strassen Spectral Point

This module constructs the canonical concrete family of `SpectralPoint k J` instances:
the matrix rank across any nontrivial bipartition (cut) `cut : J → Bool` of the finite site set `J`
(ETG §2.1).

Main results (0 `sorry`, every field `k`):
1. `rank_fromBlocks_zero`: `(Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank`.
2. `rank_kronecker`: `(Matrix.kronecker A B).rank = A.rank * B.rank` over any field `k`.
3. `flatteningSpectralPoint cut hT hF : SpectralPoint k J`: proves concretely from Mathlib linear
   algebra that `T ↦ (flattenMatrix cut T).rank` is a `SpectralPoint k J` (non-vacuity witness!).
4. Exact evaluation on wires and GHZ tensors:
   - `flatteningRank_ghz`: equals `q` if `cut` separates `S`, and `1` otherwise (`q ≥ 1`).
   - `flatteningSpectralPoint_wireDist`: equals `1` if `cut a ≠ cut b`, and `0` if `cut a = cut b`.
-/

open scoped BigOperators TensorProduct Kronecker
open HyperbolicTensorSpectrum.SiteTensor

namespace HyperbolicTensorSpectrum

section MatrixRankHelpers

variable {k : Type*} [Field k]

/-- Rank of a block-diagonal matrix `fromBlocks A 0 0 B` equals `A.rank + B.rank`. -/
theorem rank_fromBlocks_zero {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ k) (B : Matrix m₂ n₂ k) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let eM : (m₁ ⊕ m₂ → k) ≃ₗ[k] (m₁ → k) × (m₂ → k) :=
    LinearEquiv.sumArrowLequivProdArrow m₁ m₂ k k
  let eN : (n₁ ⊕ n₂ → k) ≃ₗ[k] (n₁ → k) × (n₂ → k) :=
    LinearEquiv.sumArrowLequivProdArrow n₁ n₂ k k
  have hcomp :
      eM.toLinearMap.comp ((Matrix.fromBlocks A 0 0 B).mulVecLin.comp eN.symm.toLinearMap) =
      A.mulVecLin.prodMap B.mulVecLin := by
    apply LinearMap.ext
    rintro ⟨v₁, v₂⟩
    apply Prod.ext
    · ext i
      simp [eM, eN, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
    · ext i
      simp [eM, eN, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have hrank :
      (Matrix.fromBlocks A 0 0 B).rank =
      Module.finrank k (LinearMap.range (A.mulVecLin.prodMap B.mulVecLin)) := by
    rw [Matrix.rank, ← hcomp]
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact LinearEquiv.finrank_eq
      (eM.submoduleMap (LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin))
  rw [hrank, LinearMap.range_prodMap]
  let eProd : ↥((LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin)) ≃ₗ[k]
      ↥(LinearMap.range A.mulVecLin) × ↥(LinearMap.range B.mulVecLin) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq eProd, Module.finrank_prod, Matrix.rank, Matrix.rank]

/-- Padding a matrix with zero rows and zero columns preserves rank:
if `f : m₀ → m` and `g : n₀ → n` are injective and `M i j = 0` outside `range f × range g`,
then `M.rank = (M.submatrix f g).rank`. -/
theorem rank_eq_rank_submatrix_of_zero_outside {m₀ m n₀ n : Type*}
    [Fintype m₀] [Fintype m] [Fintype n₀] [Fintype n]
    [DecidableEq m₀] [DecidableEq m] [DecidableEq n₀] [DecidableEq n]
    (M : Matrix m n k) (f : m₀ → m) (g : n₀ → n)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hzero : ∀ i j, (¬ ∃ i₀, f i₀ = i) ∨ (¬ ∃ j₀, g j₀ = j) → M i j = 0) :
    M.rank = (M.submatrix f g).rank := by
  apply le_antisymm
  · let L : Matrix m m₀ k := fun i i₀ => if f i₀ = i then 1 else 0
    let R : Matrix n₀ n k := fun j₀ j => if g j₀ = j then 1 else 0
    have hfac : M = L * M.submatrix f g * R := by
      ext i j
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.submatrix_apply]
      by_cases hi : ∃ i₀, f i₀ = i
      · rcases hi with ⟨i₀, rfl⟩
        by_cases hj : ∃ j₀, g j₀ = j
        · rcases hj with ⟨j₀, rfl⟩
          rw [Finset.sum_eq_single j₀]
          · rw [Finset.sum_eq_single i₀]
            · simp [L, R]
            · intro a _ ha
              simp [L, hf.ne ha]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          · intro b _ hb
            simp [R, hg.ne hb]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · rw [hzero (f i₀) j (Or.inr hj)]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : g b ≠ j := fun h => hj ⟨b, h⟩
          simp [R, hne]
      · rw [hzero i j (Or.inl hi)]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        have h0 : (∑ a : m₀, L i a * M (f a) (g b)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : f a ≠ i := fun h => hi ⟨a, h⟩
          simp [L, hne]
        rw [h0, zero_mul]
    conv_lhs => rw [hfac]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  · let L' : Matrix m₀ m k := fun i₀ i => if f i₀ = i then 1 else 0
    let R' : Matrix n n₀ k := fun j j₀ => if g j₀ = j then 1 else 0
    have hfac : M.submatrix f g = L' * M * R' := by
      ext i₀ j₀
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.submatrix_apply]
      rw [Finset.sum_eq_single (g j₀)]
      · rw [Finset.sum_eq_single (f i₀)]
        · simp [L', R']
        · intro a _ ha
          simp [L', Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        simp [R', Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hfac]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-- Over a field `k`, the tensor product of two injective linear maps is injective
(elementary proof via linear left inverses from `Submodule.exists_isCompl`). -/
theorem tensorProduct_map_injective {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂]
    (p₁ : Submodule k W₁) (p₂ : Submodule k W₂) :
    Function.Injective (TensorProduct.map p₁.subtype p₂.subtype) := by
  obtain ⟨q₁, hq₁⟩ := Submodule.exists_isCompl p₁
  obtain ⟨q₂, hq₂⟩ := Submodule.exists_isCompl p₂
  let r₁ : W₁ →ₗ[k] p₁ := Submodule.projectionOnto p₁ q₁ hq₁
  let r₂ : W₂ →ₗ[k] p₂ := Submodule.projectionOnto p₂ q₂ hq₂
  have hcomp : (TensorProduct.map r₁ r₂).comp (TensorProduct.map p₁.subtype p₂.subtype) =
      LinearMap.id := by
    rw [← TensorProduct.map_comp]
    have h1 : r₁.comp p₁.subtype = LinearMap.id := by
      apply LinearMap.ext; intro x; exact Submodule.projectionOnto_apply_left hq₁ x
    have h2 : r₂.comp p₂.subtype = LinearMap.id := by
      apply LinearMap.ext; intro y; exact Submodule.projectionOnto_apply_left hq₂ y
    rw [h1, h2, TensorProduct.map_id]
  exact Function.LeftInverse.injective fun t => by
    have := LinearMap.congr_fun hcomp t
    simpa using this

/-- Rank of a Kronecker product of matrices over a field equals the product of their ranks:
`(A ⊗ₖ B).rank = A.rank * B.rank`. -/
theorem rank_kronecker {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n k) (B : Matrix p q k) :
    (Matrix.kronecker A B).rank = A.rank * B.rank := by
  let bM := Pi.basisFun k m
  let bN := Pi.basisFun k n
  let bP := Pi.basisFun k p
  let bQ := Pi.basisFun k q
  let eMP : (m × p → k) ≃ₗ[k] (m → k) ⊗[k] (p → k) :=
    (Pi.basisFun k (m × p)).equiv (bM.tensorProduct bP) (Equiv.refl (m × p))
  let eNQ : (n × q → k) ≃ₗ[k] (n → k) ⊗[k] (q → k) :=
    (Pi.basisFun k (n × q)).equiv (bN.tensorProduct bQ) (Equiv.refl (n × q))
  have hcomp :
      eMP.toLinearMap.comp ((Matrix.kronecker A B).mulVecLin.comp eNQ.symm.toLinearMap) =
      TensorProduct.map A.mulVecLin B.mulVecLin := by
    apply (bN.tensorProduct bQ).ext
    rintro ⟨j, l⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.tensorProduct_apply,
      TensorProduct.map_tmul]
    have hsymm : eNQ.symm (bN j ⊗ₜ[k] bQ l) = Pi.basisFun k (n × q) (j, l) := by
      apply eNQ.injective
      rw [eNQ.apply_symm_apply]
      dsimp only [eNQ]
      rw [Module.Basis.equiv_apply]
      simp [Module.Basis.tensorProduct_apply]
    rw [hsymm]
    have hvec : (Matrix.kronecker A B).mulVecLin (Pi.basisFun k (n × q) (j, l)) =
        ∑ ik : m × p, (A ik.1 j * B ik.2 l) • Pi.basisFun k (m × p) ik := by
      ext ⟨i, r⟩
      simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.kronecker,
        Matrix.kroneckerMap, Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply]
    rw [hvec, map_sum]
    have hA : A.mulVecLin (bN j) = ∑ i : m, A i j • bM i := by
      ext i
      simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bM, bN, Pi.basisFun_apply,
        Pi.single_apply, Finset.sum_apply]
    have hB : B.mulVecLin (bQ l) = ∑ r : p, B r l • bP r := by
      ext r
      simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bP, bQ, Pi.basisFun_apply,
        Pi.single_apply, Finset.sum_apply]
    rw [hA, hB, TensorProduct.sum_tmul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul]
    have h1 : eMP (Pi.basisFun k (m × p) (i, r)) = bM i ⊗ₜ[k] bP r := by
      dsimp only [eMP]
      rw [Module.Basis.equiv_apply]
      simp [Module.Basis.tensorProduct_apply]
    rw [h1, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm (B r l)]
  have hrank :
      (Matrix.kronecker A B).rank =
      Module.finrank k (LinearMap.range (TensorProduct.map A.mulVecLin B.mulVecLin)) := by
    rw [Matrix.rank, ← hcomp]
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact LinearEquiv.finrank_eq
      (eMP.submoduleMap (LinearMap.range (Matrix.kronecker A B).mulVecLin))
  rw [hrank]
  let f := A.mulVecLin
  let g := B.mulVecLin
  have hfac : TensorProduct.map f g =
      (TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype).comp
        (TensorProduct.map f.rangeRestrict g.rangeRestrict) := by
    rw [← TensorProduct.map_comp]
    rfl
  rw [hfac, LinearMap.range_comp]
  have hsurj : Function.Surjective (TensorProduct.map f.rangeRestrict g.rangeRestrict) :=
    TensorProduct.map_surjective f.surjective_rangeRestrict g.surjective_rangeRestrict
  rw [LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hinj := tensorProduct_map_injective (k := k) (LinearMap.range f) (LinearMap.range g)
  have heq : LinearMap.range
      (TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype) ≃ₗ[k]
      (LinearMap.range f) ⊗[k] (LinearMap.range g) :=
    (LinearEquiv.ofInjective _ hinj).symm
  rw [LinearEquiv.finrank_eq heq, Module.finrank_tensorProduct, Matrix.rank, Matrix.rank]

end MatrixRankHelpers

/-! ### Flattening Matrix across a Cut `cut : J → Bool` -/

section Flattening

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]

/-- Left index space of a tensor across `cut : J → Bool`. -/
abbrev LeftIdx (T : SiteTensor k J) (cut : J → Bool) : Type _ :=
  ∀ j : {j : J // cut j = true}, Fin (T.dims j.val)

/-- Right index space of a tensor across `cut : J → Bool`. -/
abbrev RightIdx (T : SiteTensor k J) (cut : J → Bool) : Type _ :=
  ∀ j : {j : J // cut j = false}, Fin (T.dims j.val)

/-- Canonical bijection splitting a full site index tuple across `cut`. -/
def splitIdxEquiv (T : SiteTensor k J) (cut : J → Bool) :
    (∀ j : J, Fin (T.dims j)) ≃ LeftIdx T cut × RightIdx T cut where
  toFun idx := (fun j => idx j.val, fun j => idx j.val)
  invFun p j :=
    if h : cut j = true then p.1 ⟨j, h⟩
    else p.2 ⟨j, Bool.eq_false_iff.mpr h⟩
  left_inv idx := by
    funext j
    by_cases h : cut j = true <;> simp [h]
  right_inv p := by
    rcases p with ⟨l, r⟩
    ext j
    · simp [j.property]
    · have hf : cut j.val ≠ true := by simp [j.property]
      simp [hf]

@[simp]
theorem splitIdxEquiv_symm_of_true (T : SiteTensor k J) (cut : J → Bool)
    (r : LeftIdx T cut) (c : RightIdx T cut) {j : J} (hj : cut j = true) :
    (splitIdxEquiv T cut).symm (r, c) j = r ⟨j, hj⟩ := by
  change (if h : cut j = true then r ⟨j, h⟩ else c ⟨j, Bool.eq_false_iff.mpr h⟩) = r ⟨j, hj⟩
  rw [dif_pos hj]

@[simp]
theorem splitIdxEquiv_symm_of_false (T : SiteTensor k J) (cut : J → Bool)
    (r : LeftIdx T cut) (c : RightIdx T cut) {j : J} (hj : cut j = false) :
    (splitIdxEquiv T cut).symm (r, c) j = c ⟨j, hj⟩ := by
  change (if h : cut j = true then r ⟨j, h⟩ else c ⟨j, Bool.eq_false_iff.mpr h⟩) = c ⟨j, hj⟩
  have hne : cut j ≠ true := by simp [hj]
  rw [dif_neg hne]

/-- The flattening matrix of `T` across `cut`. -/
def flattenMatrix (cut : J → Bool) (T : SiteTensor k J) :
    Matrix (LeftIdx T cut) (RightIdx T cut) k :=
  fun r c => T.coeff ((splitIdxEquiv T cut).symm (r, c))

/-- The flattening rank of `T` across `cut` as a real number. -/
noncomputable def flatteningRank (cut : J → Bool) (T : SiteTensor k J) : ℝ :=
  ((flattenMatrix cut T).rank : ℝ)

theorem flattenMatrix_restrict_mono (cut : J → Bool) {X Y : SiteTensor k J} (h : X ≤ₜ Y) :
    (flattenMatrix cut X).rank ≤ (flattenMatrix cut Y).rank := by
  rcases h with ⟨A, hA⟩
  let L : Matrix (LeftIdx X cut) (LeftIdx Y cut) k :=
    fun r r' => ∏ j : {j : J // cut j = true}, A j.val (r j) (r' j)
  let R : Matrix (RightIdx Y cut) (RightIdx X cut) k :=
    fun c' c => ∏ j : {j : J // cut j = false}, A j.val (c j) (c' j)
  have hfac : flattenMatrix cut X = L * flattenMatrix cut Y * R := by
    ext r c
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [flattenMatrix, L, R]
    rw [hA ((splitIdxEquiv X cut).symm (r, c))]
    rw [Fintype.sum_equiv (splitIdxEquiv Y cut)
      (fun i' => (∏ j : J, A j (((splitIdxEquiv X cut).symm (r, c)) j) (i' j)) * Y.coeff i')
      (fun p => ((∏ j : {j : J // cut j = true}, A j.val (r j) (p.1 j)) *
                 (∏ j : {j : J // cut j = false}, A j.val (c j) (p.2 j))) *
                Y.coeff ((splitIdxEquiv Y cut).symm p))
      (fun i' => by
        have hprod :
            (∏ j : J, A j (((splitIdxEquiv X cut).symm (r, c)) j) (i' j)) =
            (∏ j : {j : J // cut j = true}, A j.val (r j) (i' j.val)) *
            (∏ j : {j : J // cut j = false}, A j.val (c j) (i' j.val)) := by
          rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun j => cut j = true)]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            rw [splitIdxEquiv_symm_of_true _ _ _ _ j.property]
          · refine Fintype.prod_equiv
              (Equiv.subtypeEquivRight (fun j => by cases cut j <;> simp)) _ _ fun j => ?_
            have hf : cut j.val = false := Bool.eq_false_iff.mpr j.property
            rw [splitIdxEquiv_symm_of_false _ _ _ _ hf]
            rfl
        rw [hprod, Equiv.symm_apply_apply]
        rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ => ?_
    ring
  rw [hfac]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

theorem flattenMatrix_tensorProd_rank (cut : J → Bool) (X Y : SiteTensor k J) :
    (flattenMatrix cut (X ⊗ₛ Y)).rank = (flattenMatrix cut X).rank * (flattenMatrix cut Y).rank := by
  let eL : LeftIdx (X ⊗ₛ Y) cut ≃ LeftIdx X cut × LeftIdx Y cut :=
    { toFun := fun r => (fun j => (finProdFinEquiv.symm (r j)).1,
                         fun j => (finProdFinEquiv.symm (r j)).2)
      invFun := fun p j => finProdFinEquiv (p.1 j, p.2 j)
      left_inv := fun r => by funext j; exact finProdFinEquiv.apply_symm_apply (r j)
      right_inv := fun ⟨a, b⟩ => by ext j <;> simp }
  let eR : RightIdx (X ⊗ₛ Y) cut ≃ RightIdx X cut × RightIdx Y cut :=
    { toFun := fun c => (fun j => (finProdFinEquiv.symm (c j)).1,
                         fun j => (finProdFinEquiv.symm (c j)).2)
      invFun := fun p j => finProdFinEquiv (p.1 j, p.2 j)
      left_inv := fun c => by funext j; exact finProdFinEquiv.apply_symm_apply (c j)
      right_inv := fun ⟨a, b⟩ => by ext j <;> simp }
  have hsub : flattenMatrix cut (X ⊗ₛ Y) =
      (Matrix.kronecker (flattenMatrix cut X) (flattenMatrix cut Y)).submatrix eL eR := by
    ext r c
    change (X ⊗ₛ Y).coeff ((splitIdxEquiv (X ⊗ₛ Y) cut).symm (r, c)) =
      X.coeff ((splitIdxEquiv X cut).symm ((eL r).1, (eR c).1)) *
      Y.coeff ((splitIdxEquiv Y cut).symm ((eL r).2, (eR c).2))
    have h1 : (fun j => (finProdFinEquiv.symm ((splitIdxEquiv (X ⊗ₛ Y) cut).symm (r, c) j)).1) =
        (splitIdxEquiv X cut).symm ((eL r).1, (eR c).1) := by
      funext j; cases h : cut j
      · rw [splitIdxEquiv_symm_of_false _ _ _ _ h, splitIdxEquiv_symm_of_false _ _ _ _ h]; rfl
      · rw [splitIdxEquiv_symm_of_true _ _ _ _ h, splitIdxEquiv_symm_of_true _ _ _ _ h]; rfl
    have h2 : (fun j => (finProdFinEquiv.symm ((splitIdxEquiv (X ⊗ₛ Y) cut).symm (r, c) j)).2) =
        (splitIdxEquiv Y cut).symm ((eL r).2, (eR c).2) := by
      funext j; cases h : cut j
      · rw [splitIdxEquiv_symm_of_false _ _ _ _ h, splitIdxEquiv_symm_of_false _ _ _ _ h]; rfl
      · rw [splitIdxEquiv_symm_of_true _ _ _ _ h, splitIdxEquiv_symm_of_true _ _ _ _ h]; rfl
    change X.coeff (fun j => (finProdFinEquiv.symm ((splitIdxEquiv (X ⊗ₛ Y) cut).symm (r, c) j)).1) *
      Y.coeff (fun j => (finProdFinEquiv.symm ((splitIdxEquiv (X ⊗ₛ Y) cut).symm (r, c) j)).2) = _
    rw [h1, h2]
  rw [hsub, Matrix.rank_submatrix, rank_kronecker]

theorem flattenMatrix_directSum_rank (cut : J → Bool)
    (hT : ∃ j, cut j = true) (hF : ∃ j, cut j = false)
    (X Y : SiteTensor k J) :
    (flattenMatrix cut (X ⊕ₛ Y)).rank = (flattenMatrix cut X).rank + (flattenMatrix cut Y).rank := by
  let fL : LeftIdx X cut ⊕ LeftIdx Y cut → LeftIdx (X ⊕ₛ Y) cut :=
    fun s j => match s with
      | .inl a => finSumFinEquiv (.inl (a j))
      | .inr b => finSumFinEquiv (.inr (b j))
  let fR : RightIdx X cut ⊕ RightIdx Y cut → RightIdx (X ⊕ₛ Y) cut :=
    fun s j => match s with
      | .inl a => finSumFinEquiv (.inl (a j))
      | .inr b => finSumFinEquiv (.inr (b j))
  have hfL : Function.Injective fL := by
    rintro (a₁ | b₁) (a₂ | b₂) heq
    · congr 1; funext j
      have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
      simpa [fL] using this
    · exfalso; rcases hT with ⟨j₀, hj₀⟩
      have := congrArg (fun f => finSumFinEquiv.symm (f ⟨j₀, hj₀⟩)) heq
      simp [fL] at this
    · exfalso; rcases hT with ⟨j₀, hj₀⟩
      have := congrArg (fun f => finSumFinEquiv.symm (f ⟨j₀, hj₀⟩)) heq
      simp [fL] at this
    · congr 1; funext j
      have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
      simpa [fL] using this
  have hfR : Function.Injective fR := by
    rintro (a₁ | b₁) (a₂ | b₂) heq
    · congr 1; funext j
      have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
      simpa [fR] using this
    · exfalso; rcases hF with ⟨j₀, hj₀⟩
      have := congrArg (fun f => finSumFinEquiv.symm (f ⟨j₀, hj₀⟩)) heq
      simp [fR] at this
    · exfalso; rcases hF with ⟨j₀, hj₀⟩
      have := congrArg (fun f => finSumFinEquiv.symm (f ⟨j₀, hj₀⟩)) heq
      simp [fR] at this
    · congr 1; funext j
      have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
      simpa [fR] using this
  have hzero : ∀ r c, (¬ ∃ r₀, fL r₀ = r) ∨ (¬ ∃ c₀, fR c₀ = c) →
      flattenMatrix cut (X ⊕ₛ Y) r c = 0 := by
    intro r c hor
    have hnotAllL : ¬ ∀ j : J, (finSumFinEquiv.symm ((splitIdxEquiv (X ⊕ₛ Y) cut).symm (r, c) j)).isLeft := by
      intro hAll
      rcases hor with hr | hc
      · apply hr
        refine ⟨.inl (fun j => match h : finSumFinEquiv.symm (r j) with
          | .inl a => a
          | .inr _ => by
              exfalso; have := hAll j.val
              rw [splitIdxEquiv_symm_of_true _ _ _ _ j.property, h] at this
              simp at this), ?_⟩
        funext j
        apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (r j) with
        | inl a => simp only [fL, Equiv.symm_apply_apply]; split <;> simp_all
        | inr b =>
          exfalso; have := hAll j.val
          rw [splitIdxEquiv_symm_of_true _ _ _ _ j.property, h] at this
          simp at this
      · apply hc
        refine ⟨.inl (fun j => match h : finSumFinEquiv.symm (c j) with
          | .inl a => a
          | .inr _ => by
              exfalso; have := hAll j.val
              rw [splitIdxEquiv_symm_of_false _ _ _ _ j.property, h] at this
              simp at this), ?_⟩
        funext j
        apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (c j) with
        | inl a => simp only [fR, Equiv.symm_apply_apply]; split <;> simp_all
        | inr b =>
          exfalso; have := hAll j.val
          rw [splitIdxEquiv_symm_of_false _ _ _ _ j.property, h] at this
          simp at this
    have hnotAllR : ¬ ∀ j : J, (finSumFinEquiv.symm ((splitIdxEquiv (X ⊕ₛ Y) cut).symm (r, c) j)).isRight := by
      intro hAll
      rcases hor with hr | hc
      · apply hr
        refine ⟨.inr (fun j => match h : finSumFinEquiv.symm (r j) with
          | .inl _ => by
              exfalso; have := hAll j.val
              rw [splitIdxEquiv_symm_of_true _ _ _ _ j.property, h] at this
              simp at this
          | .inr b => b), ?_⟩
        funext j
        apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (r j) with
        | inl a =>
          exfalso; have := hAll j.val
          rw [splitIdxEquiv_symm_of_true _ _ _ _ j.property, h] at this
          simp at this
        | inr b => simp only [fL, Equiv.symm_apply_apply]; split <;> simp_all
      · apply hc
        refine ⟨.inr (fun j => match h : finSumFinEquiv.symm (c j) with
          | .inl _ => by
              exfalso; have := hAll j.val
              rw [splitIdxEquiv_symm_of_false _ _ _ _ j.property, h] at this
              simp at this
          | .inr b => b), ?_⟩
        funext j
        apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (c j) with
        | inl a =>
          exfalso; have := hAll j.val
          rw [splitIdxEquiv_symm_of_false _ _ _ _ j.property, h] at this
          simp at this
        | inr b => simp only [fR, Equiv.symm_apply_apply]; split <;> simp_all
    exact SiteTensor.directSum_coeff_mixed X Y _ hnotAllL hnotAllR
  rw [rank_eq_rank_submatrix_of_zero_outside _ fL fR hfL hfR hzero]
  have hblocks : (flattenMatrix cut (X ⊕ₛ Y)).submatrix fL fR =
      Matrix.fromBlocks (flattenMatrix cut X) 0 0 (flattenMatrix cut Y) := by
    haveI : Nonempty J := let ⟨j₀, _⟩ := hT; ⟨j₀⟩
    ext (r₁ | r₂) (c₁ | c₂)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, flattenMatrix]
      have hidx : (splitIdxEquiv (X ⊕ₛ Y) cut).symm (fL (.inl r₁), fR (.inl c₁)) =
          SiteTensor.inlIdx ((splitIdxEquiv X cut).symm (r₁, c₁)) := by
        funext j; dsimp only [SiteTensor.inlIdx]; cases h : cut j
        · rw [splitIdxEquiv_symm_of_false _ _ _ _ h, splitIdxEquiv_symm_of_false _ _ _ _ h]
        · rw [splitIdxEquiv_symm_of_true _ _ _ _ h, splitIdxEquiv_symm_of_true _ _ _ _ h]
      rw [hidx, SiteTensor.directSum_coeff_inl]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, flattenMatrix]
      rcases hT with ⟨jT, hjT⟩
      rcases hF with ⟨jF, hjF⟩
      apply SiteTensor.directSum_coeff_mixed
      · intro hAll; have := hAll jF
        rw [splitIdxEquiv_symm_of_false _ _ _ _ hjF] at this
        simp [fR] at this
      · intro hAll; have := hAll jT
        rw [splitIdxEquiv_symm_of_true _ _ _ _ hjT] at this
        simp [fL] at this
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, flattenMatrix]
      rcases hT with ⟨jT, hjT⟩
      rcases hF with ⟨jF, hjF⟩
      apply SiteTensor.directSum_coeff_mixed
      · intro hAll; have := hAll jT
        rw [splitIdxEquiv_symm_of_true _ _ _ _ hjT] at this
        simp [fL] at this
      · intro hAll; have := hAll jF
        rw [splitIdxEquiv_symm_of_false _ _ _ _ hjF] at this
        simp [fR] at this
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, flattenMatrix]
      have hidx : (splitIdxEquiv (X ⊕ₛ Y) cut).symm (fL (.inr r₂), fR (.inr c₂)) =
          SiteTensor.inrIdx ((splitIdxEquiv Y cut).symm (r₂, c₂)) := by
        funext j; dsimp only [SiteTensor.inrIdx]; cases h : cut j
        · rw [splitIdxEquiv_symm_of_false _ _ _ _ h, splitIdxEquiv_symm_of_false _ _ _ _ h]
        · rw [splitIdxEquiv_symm_of_true _ _ _ _ h, splitIdxEquiv_symm_of_true _ _ _ _ h]
      rw [hidx, SiteTensor.directSum_coeff_inr]
  rw [hblocks, rank_fromBlocks_zero]

/-- **Concrete Non-Vacuity Theorem**: Every nontrivial bipartition `cut : J → Bool` induces a
bona fide `SpectralPoint k J` given by flattening matrix rank! -/
noncomputable def flatteningSpectralPoint (cut : J → Bool)
    (hT : ∃ j, cut j = true) (hF : ∃ j, cut j = false) :
    SpectralPoint k J where
  toFun := flatteningRank cut
  nonneg _ := Nat.cast_nonneg _
  map_zero := by
    unfold flatteningRank
    have h0 : flattenMatrix cut (SiteTensor.zero : SiteTensor k J) = 0 := by
      ext r c; rfl
    rw [h0, Matrix.rank_zero, Nat.cast_zero]
  map_one := by
    unfold flatteningRank
    let eL : LeftIdx (SiteTensor.one : SiteTensor k J) cut ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ _ => ⟨0, Nat.one_pos⟩
        left_inv := fun r => by
          funext j; apply Fin.ext
          exact (Nat.lt_one_iff.mp (r j).isLt).symm
        right_inv := fun _ => rfl }
    let eR : RightIdx (SiteTensor.one : SiteTensor k J) cut ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ _ => ⟨0, Nat.one_pos⟩
        left_inv := fun c => by
          funext j; apply Fin.ext
          exact (Nat.lt_one_iff.mp (c j).isLt).symm
        right_inv := fun _ => rfl }
    have h1 : flattenMatrix cut (SiteTensor.one : SiteTensor k J) =
        (1 : Matrix Unit Unit k).submatrix eL eR := by
      ext r c
      change (1 : k) = (1 : Matrix Unit Unit k) () ()
      simp [Matrix.one_apply]
    rw [h1, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_unit, Nat.cast_one]
  mono h := by
    unfold flatteningRank
    exact Nat.cast_le.mpr (flattenMatrix_restrict_mono cut h)
  map_mul X Y := by
    unfold flatteningRank
    rw [flattenMatrix_tensorProd_rank, Nat.cast_mul]
  map_add X Y := by
    unfold flatteningRank
    rw [flattenMatrix_directSum_rank cut hT hF, Nat.cast_add]

/-- Exact flattening rank of a GHZ tensor `Δ_S(q)` (`q ≥ 1`):
equals `q` if `cut` separates `S`, and `1` otherwise! -/
theorem flatteningRank_ghz (cut : J → Bool) (S : Finset J) {q : ℕ} (hq : 0 < q) :
    (flattenMatrix cut (SiteTensor.ghzTensor k S q)).rank =
      if (∃ a ∈ S, cut a = true) ∧ (∃ b ∈ S, cut b = false) then q else 1 := by
  by_cases hsep : (∃ a ∈ S, cut a = true) ∧ (∃ b ∈ S, cut b = false)
  · rw [if_pos hsep]
    rcases hsep with ⟨⟨a₀, ha₀, hcut_a⟩, ⟨b₀, hb₀, hcut_b⟩⟩
    let fL : Fin q → LeftIdx (SiteTensor.ghzTensor k S q) cut :=
      fun r j => ghzIdx k S r j.val
    let fR : Fin q → RightIdx (SiteTensor.ghzTensor k S q) cut :=
      fun r j => ghzIdx k S r j.val
    have hfL : Function.Injective fL := by
      intro r₁ r₂ heq
      have h := congrArg (fun f => (f ⟨a₀, hcut_a⟩).val) heq
      dsimp only [fL] at h
      rw [ghzIdx_val_of_mem r₁ ha₀, ghzIdx_val_of_mem r₂ ha₀] at h
      exact Fin.ext h
    have hfR : Function.Injective fR := by
      intro r₁ r₂ heq
      have h := congrArg (fun f => (f ⟨b₀, hcut_b⟩).val) heq
      dsimp only [fR] at h
      rw [ghzIdx_val_of_mem r₁ hb₀, ghzIdx_val_of_mem r₂ hb₀] at h
      exact Fin.ext h
    have hzero : ∀ r c, (¬ ∃ r₀, fL r₀ = r) ∨ (¬ ∃ c₀, fR c₀ = c) →
        flattenMatrix cut (SiteTensor.ghzTensor k S q) r c = 0 := by
      intro r c hor
      by_contra hnz
      rcases ghzTensor_coeff_ne_zero hnz with ⟨v, hv⟩
      rcases hor with hr | hc
      · apply hr; refine ⟨v, ?_⟩; funext j; apply Fin.ext
        by_cases hj : j.val ∈ S
        · rw [ghzIdx_val_of_mem v hj]
          have h := hv j.val hj
          simpa [splitIdxEquiv, j.property] using h.symm
        · have hlt : (r j).val < 1 := by simpa [SiteTensor.ghzTensor, hj] using (r j).isLt
          rw [ghzIdx_val_of_not_mem v hj]; omega
      · apply hc; refine ⟨v, ?_⟩; funext j; apply Fin.ext
        by_cases hj : j.val ∈ S
        · rw [ghzIdx_val_of_mem v hj]
          have hf : cut j.val ≠ true := by simp [j.property]
          have h := hv j.val hj
          simpa [splitIdxEquiv, hf] using h.symm
        · have hlt : (c j).val < 1 := by simpa [SiteTensor.ghzTensor, hj] using (c j).isLt
          rw [ghzIdx_val_of_not_mem v hj]; omega
    rw [rank_eq_rank_submatrix_of_zero_outside _ fL fR hfL hfR hzero]
    have hI : (flattenMatrix cut (SiteTensor.ghzTensor k S q)).submatrix fL fR =
        (1 : Matrix (Fin q) (Fin q) k) := by
      ext r₁ r₂
      change (ghzTensor k S q).coeff ((splitIdxEquiv (ghzTensor k S q) cut).symm (fL r₁, fR r₂)) =
        (1 : Matrix (Fin q) (Fin q) k) r₁ r₂
      by_cases hrr : r₁ = r₂
      · subst hrr
        have hidx : (splitIdxEquiv (ghzTensor k S q) cut).symm (fL r₁, fR r₁) = ghzIdx k S r₁ := by
          funext j; by_cases hc : cut j = true <;> simp [splitIdxEquiv, hc, fL, fR]
        rw [hidx, ghzTensor_coeff_ghzIdx, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hrr]
        by_contra hnz
        rcases ghzTensor_coeff_ne_zero hnz with ⟨v, hv⟩
        have h1 := hv a₀ ha₀
        have h2 := hv b₀ hb₀
        rw [splitIdxEquiv_symm_of_true _ _ _ _ hcut_a] at h1
        rw [splitIdxEquiv_symm_of_false _ _ _ _ hcut_b] at h2
        dsimp only [fL, fR] at h1 h2
        rw [ghzIdx_val_of_mem r₁ ha₀] at h1
        rw [ghzIdx_val_of_mem r₂ hb₀] at h2
        exact hrr (Fin.ext (h1.trans h2.symm))
    rw [hI, Matrix.rank_one, Fintype.card_fin]
  · rw [if_neg hsep]
    have hside : (∀ j ∈ S, cut j = false) ∨ (∀ j ∈ S, cut j = true) := by
      by_cases h1 : ∃ a ∈ S, cut a = true
      · right
        intro j hj
        cases hc : cut j
        · exact absurd ⟨h1, ⟨j, hj, hc⟩⟩ hsep
        · rfl
      · left
        intro j hj
        cases hc : cut j
        · rfl
        · exact absurd ⟨j, hj, hc⟩ h1
    have hne0 : flattenMatrix cut (SiteTensor.ghzTensor k S q) ≠ 0 := by
      intro h0
      apply SiteTensor.ghzTensor_not_isZero (k := k) S hq
      intro idx
      have := congrFun (congrFun h0 (splitIdxEquiv _ cut idx).1) (splitIdxEquiv _ cut idx).2
      simpa [flattenMatrix] using this
    have hpos : 0 < (flattenMatrix cut (SiteTensor.ghzTensor k S q)).rank := by
      by_contra h0
      have hr0 : (flattenMatrix cut (SiteTensor.ghzTensor k S q)).rank = 0 := by omega
      apply hne0
      ext r c
      have hlin : (flattenMatrix cut (SiteTensor.ghzTensor k S q)).mulVecLin = 0 := by
        rw [← LinearMap.range_eq_bot]
        exact Submodule.finrank_eq_zero.mp hr0
      have h := congrFun (LinearMap.congr_fun hlin (Pi.single c 1)) r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.zero_apply,
        Pi.zero_apply] at h
      rw [Finset.sum_eq_single c] at h
      · simpa using h
      · intro b _ hb; simp [Pi.single_apply, hb]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rcases hside with hAllF | hAllT
    · have hsub : Subsingleton (LeftIdx (SiteTensor.ghzTensor k S q) cut) := by
        refine ⟨fun r₁ r₂ => ?_⟩
        funext j
        have hjS : j.val ∉ S := fun h => by
          have := hAllF j.val h; rw [j.property] at this; exact Bool.noConfusion this
        have h1 : (r₁ j).val < 1 := by simpa [SiteTensor.ghzTensor, hjS] using (r₁ j).isLt
        have h2 : (r₂ j).val < 1 := by simpa [SiteTensor.ghzTensor, hjS] using (r₂ j).isLt
        exact Fin.ext (by omega)
      have hle : (flattenMatrix cut (SiteTensor.ghzTensor k S q)).rank ≤ 1 := by
        calc
          (flattenMatrix cut (SiteTensor.ghzTensor k S q)).rank
            ≤ Fintype.card (LeftIdx (SiteTensor.ghzTensor k S q) cut) := Matrix.rank_le_card_height _
          _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    · have hsub : Subsingleton (RightIdx (SiteTensor.ghzTensor k S q) cut) := by
        refine ⟨fun c₁ c₂ => ?_⟩
        funext j
        have hjS : j.val ∉ S := fun h => by
          have := hAllT j.val h; rw [j.property] at this; exact Bool.noConfusion this
        have h1 : (c₁ j).val < 1 := by simpa [SiteTensor.ghzTensor, hjS] using (c₁ j).isLt
        have h2 : (c₂ j).val < 1 := by simpa [SiteTensor.ghzTensor, hjS] using (c₂ j).isLt
        exact Fin.ext (by omega)
      have hle : (flattenMatrix cut (SiteTensor.ghzTensor k S q)).rank ≤ 1 := by
        calc
          (flattenMatrix cut (SiteTensor.ghzTensor k S q)).rank
            ≤ Fintype.card (RightIdx (SiteTensor.ghzTensor k S q) cut) := Matrix.rank_le_card_width _
          _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega

/-- Exact wire distance of a flattening spectral point: `1` if `cut` separates `a` and `b`,
and `0` if they lie on the same side! -/
theorem flatteningSpectralPoint_wireDist (cut : J → Bool)
    (hT : ∃ j, cut j = true) (hF : ∃ j, cut j = false) (a b : J) :
    (flatteningSpectralPoint (k := k) cut hT hF).wireDist a b =
      if cut a ≠ cut b then 1 else 0 := by
  unfold SpectralPoint.wireDist SpectralPoint.price flatteningSpectralPoint flatteningRank
    SiteTensor.wireTensor
  simp only
  rw [flatteningRank_ghz cut {a, b} (by norm_num)]
  have hiff : ((∃ x ∈ ({a, b} : Finset J), cut x = true) ∧
               (∃ y ∈ ({a, b} : Finset J), cut y = false)) ↔ cut a ≠ cut b := by
    cases hca : cut a <;> cases hcb : cut b <;> simp [hca, hcb]
  by_cases h : cut a ≠ cut b
  · rw [if_pos (hiff.mpr h), if_pos h]
    norm_num [Real.logb_self_eq_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp

end Flattening

end HyperbolicTensorSpectrum
