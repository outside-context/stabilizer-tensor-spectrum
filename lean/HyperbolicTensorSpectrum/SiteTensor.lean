import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Concrete Multi-Site Tensors and Strassen Restriction

This module formalizes concrete finite-site tensors over an arbitrary commutative semiring / field
`k` placed on a finite set of sites `J`, matching Section 2.1–2.2 of
*Euclidean geometry in the asymptotic spectrum of tensors* (ETG, Nov 24, 2026) and Strassen [37]:

- `SiteTensor k J`: concrete coefficient arrays with local dimensions `dims : J → ℕ`.
- `TensorRestrict` (`X ≤ₜ Y`): existence of local linear maps transforming `Y` to `X`.
- `tensorProd` (`X ⊗ₛ Y`), `directSum` (`X ⊕ₛ Y`), `ordinarySum` (`X +ₜ Y`).
- `ghzTensor k J S q` ($\Delta_S(q)$) and `wireTensor k J a b q` ($E_{ab}(q)$).
- Concrete proofs of transitivity of restriction, wire transitivity (`E a c q ≤ₜ E a b q ⊗ₛ E b c q`),
  GHZ monotonicity in sites (`S₁ ⊆ S₂ → Δ S₁ q ≤ₜ Δ S₂ q`), GHZ-wire fusion
  (`Δ (insert b S) q ≤ₜ Δ S q ⊗ₛ E a b q`), and GHZ scaling (`Δ S (p * q) ≈ₜ Δ S p ⊗ₛ Δ S q`).
- `SpectralPoint k J`: monotone semiring homomorphisms to `ℝ≥0` (normalized on `0`, `1`, `⊕ₜ`, `⊗ₜ`).
- Induced wire pseudometric `wireDist F a b = log₂ F (E a b 2)` and GHZ price
  `ghzPrice F S = log₂ F (Δ S 2)`, proving `wireDist` is a pseudometric and
  `log₂ F (Δ S q) = ghzPrice F S * log₂ q` for all `q ≥ 1`.
-/

open scoped BigOperators

namespace HyperbolicTensorSpectrum

/-- A concrete tensor over `k` on a finite set of sites `J`, specified by its local dimensions
`dims j` and coefficient array `coeff` in standard bases `Fin (dims j)`. -/
structure SiteTensor (k : Type*) (J : Type*) where
  dims : J → ℕ
  coeff : (∀ j : J, Fin (dims j)) → k

namespace SiteTensor

variable {k : Type*} {J : Type*}

/-- Predicate asserting that all entries of a tensor vanish. -/
def IsZero [Zero k] (T : SiteTensor k J) : Prop :=
  ∀ idx, T.coeff idx = 0

/-- The canonical zero tensor (one-dimensional space at each site, entry `0`). -/
def zero [Zero k] : SiteTensor k J where
  dims _ := 1
  coeff _ := 0

/-- The canonical unit tensor (scalar `1` in one-dimensional spaces at every site). -/
def one [One k] : SiteTensor k J where
  dims _ := 1
  coeff _ := 1

/-- Strassen restriction `X ≤ₜ Y`: there exist local linear maps `A j : k^(Y.dims j) → k^(X.dims j)`
sending `Y` to `X`. -/
def Restrict [CommSemiring k] [Fintype J] [DecidableEq J] (X Y : SiteTensor k J) : Prop :=
  ∃ A : ∀ j : J, Fin (X.dims j) → Fin (Y.dims j) → k,
    ∀ i : ∀ j : J, Fin (X.dims j),
      X.coeff i = ∑ i' : ∀ j : J, Fin (Y.dims j), (∏ j : J, A j (i j) (i' j)) * Y.coeff i'

scoped infixl:50 " ≤ₜ " => Restrict

/-- Mutual restriction equivalence `X ≈ₜ Y`. -/
def Equiv [CommSemiring k] [Fintype J] [DecidableEq J] (X Y : SiteTensor k J) : Prop :=
  (X ≤ₜ Y) ∧ (Y ≤ₜ X)

scoped infixl:50 " ≈ₜ " => Equiv

theorem restrict_refl [CommSemiring k] [Fintype J] [DecidableEq J] (X : SiteTensor k J) :
    X ≤ₜ X := by
  refine ⟨fun j a b => if a = b then 1 else 0, fun i => ?_⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    have hne' : ∃ j, i j ≠ i' j := by
      by_contra hall
      push Not at hall
      exact hne (funext fun j => (hall j).symm)
    rcases hne' with ⟨j, hj⟩
    have hprod : (∏ j' : J, if i j' = i' j' then (1 : k) else 0) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [hprod]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem restrict_trans [CommSemiring k] [Fintype J] [DecidableEq J] {X Y Z : SiteTensor k J}
    (hXY : X ≤ₜ Y) (hYZ : Y ≤ₜ Z) : X ≤ₜ Z := by
  rcases hXY with ⟨A, hA⟩
  rcases hYZ with ⟨B, hB⟩
  refine ⟨fun j a c => ∑ b : Fin (Y.dims j), A j a b * B j b c, fun i => ?_⟩
  rw [hA i]
  calc
    ∑ b : ∀ j : J, Fin (Y.dims j), (∏ j : J, A j (i j) (b j)) * Y.coeff b
      = ∑ b : ∀ j : J, Fin (Y.dims j),
          (∏ j : J, A j (i j) (b j)) *
            (∑ c : ∀ j : J, Fin (Z.dims j), (∏ j : J, B j (b j) (c j)) * Z.coeff c) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hB b]
    _ = ∑ b : ∀ j : J, Fin (Y.dims j), ∑ c : ∀ j : J, Fin (Z.dims j),
          ((∏ j : J, A j (i j) (b j)) * (∏ j : J, B j (b j) (c j))) * Z.coeff c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
    _ = ∑ c : ∀ j : J, Fin (Z.dims j), ∑ b : ∀ j : J, Fin (Y.dims j),
          (∏ j : J, A j (i j) (b j) * B j (b j) (c j)) * Z.coeff c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.prod_mul_distrib]
    _ = ∑ c : ∀ j : J, Fin (Z.dims j),
          (∑ b : ∀ j : J, Fin (Y.dims j), ∏ j : J, A j (i j) (b j) * B j (b j) (c j)) *
            Z.coeff c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ c : ∀ j : J, Fin (Z.dims j),
          (∏ j : J, ∑ b : Fin (Y.dims j), A j (i j) b * B j b (c j)) * Z.coeff c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.prod_sum]

theorem equiv_refl [CommSemiring k] [Fintype J] [DecidableEq J] (X : SiteTensor k J) : X ≈ₜ X :=
  ⟨restrict_refl X, restrict_refl X⟩

theorem equiv_symm [CommSemiring k] [Fintype J] [DecidableEq J] {X Y : SiteTensor k J}
    (h : X ≈ₜ Y) : Y ≈ₜ X :=
  ⟨h.2, h.1⟩

theorem equiv_trans [CommSemiring k] [Fintype J] [DecidableEq J] {X Y Z : SiteTensor k J}
    (h1 : X ≈ₜ Y) (h2 : Y ≈ₜ Z) : X ≈ₜ Z :=
  ⟨restrict_trans h1.1 h2.1, restrict_trans h2.2 h1.2⟩

theorem isZero_zero [Zero k] : IsZero (zero : SiteTensor k J) := fun _ => rfl

theorem zero_restrict [CommSemiring k] [Fintype J] [DecidableEq J] [Nonempty J]
    {X Y : SiteTensor k J} (hX : X.IsZero) : X ≤ₜ Y := by
  refine ⟨fun _ _ _ => 0, fun i => ?_⟩
  rw [hX i]
  have h0 : (∏ _j : J, (0 : k)) = 0 := by
    obtain ⟨j0⟩ := ‹Nonempty J›
    exact Finset.prod_eq_zero (Finset.mem_univ j0) rfl
  simp [h0]

theorem isZero_of_restrict_zero [CommSemiring k] [Fintype J] [DecidableEq J]
    {X Y : SiteTensor k J} (h : X ≤ₜ Y) (hY : Y.IsZero) : X.IsZero := by
  rcases h with ⟨A, hA⟩
  intro i
  rw [hA i]
  refine Finset.sum_eq_zero fun i' _ => ?_
  rw [hY i', mul_zero]

theorem one_restrict_of_not_isZero [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    {T : SiteTensor k J} (hT : ¬ T.IsZero) : (one : SiteTensor k J) ≤ₜ T := by
  unfold IsZero at hT
  push Not at hT
  rcases hT with ⟨idx₀, hidx₀⟩
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨fun j _ i' =>
    if j = j₀ then (if i' = idx₀ j then (T.coeff idx₀)⁻¹ else 0)
    else (if i' = idx₀ j then 1 else 0), fun i => ?_⟩
  change (1 : k) = _
  rw [Finset.sum_eq_single idx₀]
  · have hprod : (∏ j : J,
        if j = j₀ then (if idx₀ j = idx₀ j then (T.coeff idx₀)⁻¹ else 0)
        else (if idx₀ j = idx₀ j then (1 : k) else 0)) = (T.coeff idx₀)⁻¹ := by
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    rw [hprod, inv_mul_cancel₀ hidx₀]
  · intro i' _ hne
    have hne' : ∃ j, i' j ≠ idx₀ j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hne' with ⟨j, hj⟩
    have hprod : (∏ j' : J,
        if j' = j₀ then (if i' j' = idx₀ j' then (T.coeff idx₀)⁻¹ else 0)
        else (if i' j' = idx₀ j' then (1 : k) else 0)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjj : j = j₀ <;> simp [hjj, hj]
    simp [hprod]
  · intro h
    exact absurd (Finset.mem_univ idx₀) h

/-! ### Tensor Product (`⊗ₜ`) and Direct Sum (`⊕ₜ`) -/

/-- Tensor product of two site tensors, grouping corresponding local factors via `finProdFinEquiv`. -/
def tensorProd [Mul k] (X Y : SiteTensor k J) : SiteTensor k J where
  dims j := X.dims j * Y.dims j
  coeff idx :=
    X.coeff (fun j => (finProdFinEquiv.symm (idx j)).1) *
    Y.coeff (fun j => (finProdFinEquiv.symm (idx j)).2)

scoped infixl:70 " ⊗ₛ " => tensorProd

/-- Helper equivalence splitting `(∀ j, Fin (d₁ j * d₂ j))` into pairs of index tuples. -/
def piProdEquiv {d₁ d₂ : J → ℕ} :
    (∀ j : J, Fin (d₁ j * d₂ j)) ≃ (∀ j : J, Fin (d₁ j)) × (∀ j : J, Fin (d₂ j)) where
  toFun idx := (fun j => (finProdFinEquiv.symm (idx j)).1, fun j => (finProdFinEquiv.symm (idx j)).2)
  invFun p := fun j => finProdFinEquiv (p.1 j, p.2 j)
  left_inv idx := by
    funext j
    exact finProdFinEquiv.apply_symm_apply (idx j)
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext j <;> simp

theorem tensorProd_restrict_mono [CommSemiring k] [Fintype J] [DecidableEq J]
    {X₁ X₂ Y₁ Y₂ : SiteTensor k J} (hX : X₁ ≤ₜ X₂) (hY : Y₁ ≤ₜ Y₂) :
    (X₁ ⊗ₛ Y₁) ≤ₜ (X₂ ⊗ₛ Y₂) := by
  rcases hX with ⟨A, hA⟩
  rcases hY with ⟨B, hB⟩
  refine ⟨fun j a b =>
    A j (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
    B j (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2, fun idx => ?_⟩
  simp only [tensorProd]
  rw [hA (fun j => (finProdFinEquiv.symm (idx j)).1),
      hB (fun j => (finProdFinEquiv.symm (idx j)).2)]
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (piProdEquiv (d₁ := X₂.dims) (d₂ := Y₂.dims)) _ _ fun i' => ?_).symm
  simp only [piProdEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  ring

theorem tensorProd_coeff_mk [Mul k] (X Y : SiteTensor k J)
    (a : ∀ j : J, Fin (X.dims j)) (b : ∀ j : J, Fin (Y.dims j)) :
    (X ⊗ₛ Y).coeff (fun j => finProdFinEquiv (a j, b j)) = X.coeff a * Y.coeff b := by
  simp only [tensorProd, Equiv.symm_apply_apply]

theorem one_tensorProd_equiv [CommSemiring k] [Fintype J] [DecidableEq J] (X : SiteTensor k J) :
    (one ⊗ₛ X) ≈ₜ X := by
  constructor
  · refine ⟨fun j a b => if (finProdFinEquiv.symm a).2 = b then 1 else 0, fun idx => ?_⟩
    rw [Finset.sum_eq_single (fun j => (finProdFinEquiv.symm (idx j)).2)]
    · simp only [↓reduceIte, Finset.prod_const_one, one_mul, tensorProd, one]
      rfl
    · intro i' _ hne
      have hne' : ∃ j, (finProdFinEquiv.symm (idx j)).2 ≠ i' j := by
        by_contra hall; push Not at hall; exact hne (funext fun j => (hall j).symm)
      rcases hne' with ⟨j, hj⟩
      have hterm : (if (finProdFinEquiv.symm (idx j)).2 = i' j then (1 : k) else 0) = 0 :=
        if_neg hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun j a b => if a = (finProdFinEquiv.symm b).2 then 1 else 0, fun idx => ?_⟩
    let b₀ : ∀ j : J, Fin ((one ⊗ₛ X).dims j) := fun j =>
      finProdFinEquiv (⟨0, Nat.one_pos⟩, idx j)
    rw [Finset.sum_eq_single b₀]
    · have hprod : (∏ j : J, if idx j = (finProdFinEquiv.symm (b₀ j)).2 then (1 : k) else 0) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        simp only [b₀, Equiv.symm_apply_apply, ↓reduceIte]
      have hcoeff : (one ⊗ₛ X).coeff b₀ = X.coeff idx := by
        dsimp [b₀]
        rw [tensorProd_coeff_mk]
        simp [one]
      rw [hprod, hcoeff, one_mul]
    · intro b _ hne
      have hne' : ∃ j, idx j ≠ (finProdFinEquiv.symm (b j)).2 := by
        by_contra hall; push Not at hall
        apply hne
        funext j
        apply finProdFinEquiv.symm.injective
        apply Prod.ext
        · apply Fin.ext
          have h1 : ((finProdFinEquiv.symm (b j)).1).val < 1 := ((finProdFinEquiv.symm (b j)).1).isLt
          have h2 : ((finProdFinEquiv.symm (b₀ j)).1).val = 0 := by simp [b₀]
          omega
        · simp only [b₀, Equiv.symm_apply_apply]
          exact (hall j).symm
      rcases hne' with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ b₀) h

theorem tensorProd_comm [CommSemiring k] [Fintype J] [DecidableEq J] (X Y : SiteTensor k J) :
    (X ⊗ₛ Y) ≈ₜ (Y ⊗ₛ X) := by
  have hle : ∀ U V : SiteTensor k J, (U ⊗ₛ V) ≤ₜ (V ⊗ₛ U) := fun U V => by
    refine ⟨fun j a b =>
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).2 ∧
         (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).1 then 1 else 0, fun idx => ?_⟩
    let b₀ : ∀ j : J, Fin ((V ⊗ₛ U).dims j) := fun j =>
      finProdFinEquiv ((finProdFinEquiv.symm (idx j)).2, (finProdFinEquiv.symm (idx j)).1)
    rw [Finset.sum_eq_single b₀]
    · simp only [b₀, tensorProd, Equiv.symm_apply_apply, and_self, ↓reduceIte,
        Finset.prod_const_one, one_mul, mul_comm]
    · intro b _ hne
      have hne' : ∃ j, ¬ ((finProdFinEquiv.symm (idx j)).1 = (finProdFinEquiv.symm (b j)).2 ∧
                          (finProdFinEquiv.symm (idx j)).2 = (finProdFinEquiv.symm (b j)).1) := by
        by_contra hall; push Not at hall
        apply hne; funext j; apply finProdFinEquiv.symm.injective
        apply Prod.ext
        · simp only [b₀, Equiv.symm_apply_apply]; exact (hall j).2.symm
        · simp only [b₀, Equiv.symm_apply_apply]; exact (hall j).1.symm
      rcases hne' with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  exact ⟨hle X Y, hle Y X⟩

/-- Direct sum `X ⊕ₛ Y`: disjoint blocks at every site via `finSumFinEquiv`. -/
def directSum [Zero k] [Fintype J] (X Y : SiteTensor k J) : SiteTensor k J where
  dims j := X.dims j + Y.dims j
  coeff idx :=
    if hL : ∀ j : J, (finSumFinEquiv.symm (idx j)).isLeft then
      X.coeff (fun j => match h : finSumFinEquiv.symm (idx j) with
        | .inl a => a
        | .inr _ => by exfalso; have := hL j; simp [h] at this)
    else if hR : ∀ j : J, (finSumFinEquiv.symm (idx j)).isRight then
      Y.coeff (fun j => match h : finSumFinEquiv.symm (idx j) with
        | .inl _ => by exfalso; have := hR j; simp [h] at this
        | .inr b => b)
    else 0

scoped infixl:65 " ⊕ₛ " => directSum

/-- Left block embedding of an index tuple into `X ⊕ₛ Y`. -/
def inlIdx [Zero k] [Fintype J] {X Y : SiteTensor k J} (a : ∀ j : J, Fin (X.dims j)) :
    ∀ j : J, Fin ((X ⊕ₛ Y).dims j) :=
  fun j => finSumFinEquiv (.inl (a j))

/-- Right block embedding of an index tuple into `X ⊕ₛ Y`. -/
def inrIdx [Zero k] [Fintype J] {X Y : SiteTensor k J} (b : ∀ j : J, Fin (Y.dims j)) :
    ∀ j : J, Fin ((X ⊕ₛ Y).dims j) :=
  fun j => finSumFinEquiv (.inr (b j))

theorem directSum_coeff_inl [Zero k] [Fintype J] (X Y : SiteTensor k J)
    (a : ∀ j : J, Fin (X.dims j)) :
    (X ⊕ₛ Y).coeff (inlIdx a) = X.coeff a := by
  have hL : ∀ j : J, (finSumFinEquiv.symm (inlIdx (X := X) (Y := Y) a j)).isLeft := by
    intro j; simp [inlIdx]
  unfold directSum
  dsimp only
  rw [dif_pos hL]
  congr 1
  funext j
  have hsym : finSumFinEquiv.symm (inlIdx (X := X) (Y := Y) a j) = Sum.inl (a j) := by
    simp [inlIdx]
  split
  · next a₁ heq =>
    rw [hsym] at heq; exact Sum.inl.inj heq.symm
  · next val heq =>
    rw [hsym] at heq; cases heq

theorem directSum_coeff_inr [Zero k] [Fintype J] [Nonempty J] (X Y : SiteTensor k J)
    (b : ∀ j : J, Fin (Y.dims j)) :
    (X ⊕ₛ Y).coeff (inrIdx b) = Y.coeff b := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hnotL : ¬ ∀ j : J, (finSumFinEquiv.symm (inrIdx (X := X) (Y := Y) b j)).isLeft := by
    intro hL
    have := hL j₀
    simp [inrIdx] at this
  have hR : ∀ j : J, (finSumFinEquiv.symm (inrIdx (X := X) (Y := Y) b j)).isRight := by
    intro j; simp [inrIdx]
  unfold directSum
  dsimp only
  rw [dif_neg hnotL, dif_pos hR]
  congr 1
  funext j
  have hsym : finSumFinEquiv.symm (inrIdx (X := X) (Y := Y) b j) = Sum.inr (b j) := by
    simp [inrIdx]
  split
  · next val heq =>
    rw [hsym] at heq; cases heq
  · next b₁ heq =>
    rw [hsym] at heq; exact Sum.inr.inj heq.symm

theorem directSum_coeff_mixed [Zero k] [Fintype J] (X Y : SiteTensor k J)
    (idx : ∀ j : J, Fin ((X ⊕ₛ Y).dims j))
    (hL : ¬ ∀ j, (finSumFinEquiv.symm (idx j)).isLeft)
    (hR : ¬ ∀ j, (finSumFinEquiv.symm (idx j)).isRight) :
    (X ⊕ₛ Y).coeff idx = 0 := by
  unfold directSum
  dsimp only
  rw [dif_neg hL, dif_neg hR]

/-- Ordinary entrywise sum of two tensors with identical local dimensions. -/
def ordinarySum [Add k] {X Y : SiteTensor k J} (h : X.dims = Y.dims) : SiteTensor k J where
  dims := X.dims
  coeff i := X.coeff i + Y.coeff (fun j => (i j).cast (congrFun h j))

/-- An ordinary sum of two same-dimension tensors is a restriction of their direct sum! -/
theorem ordinarySum_restrict_directSum [CommSemiring k] [Fintype J] [DecidableEq J] [Nonempty J]
    {X Y : SiteTensor k J} (h : X.dims = Y.dims) :
    (ordinarySum h) ≤ₜ (X ⊕ₛ Y) := by
  let A : ∀ j : J, Fin ((ordinarySum h).dims j) → Fin ((X ⊕ₛ Y).dims j) → k :=
    fun j a c => match finSumFinEquiv.symm (c : Fin (X.dims j + Y.dims j)) with
      | .inl x => if a.val = x.val then 1 else 0
      | .inr y => if a.val = y.val then 1 else 0
  refine ⟨A, fun i => ?_⟩
  let cL : ∀ j : J, Fin ((X ⊕ₛ Y).dims j) := inlIdx i
  let cR : ∀ j : J, Fin ((X ⊕ₛ Y).dims j) :=
    inrIdx (fun j => (i j).cast (congrFun h j))
  have hneLR : cL ≠ cR := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    intro heq
    have := congrArg (fun f => finSumFinEquiv.symm (f j₀)) heq
    simp [cL, cR, inlIdx, inrIdx] at this
  have hsum :
      ∑ c : ∀ j : J, Fin ((X ⊕ₛ Y).dims j),
        (∏ j : J, A j (i j) (c j)) * (X ⊕ₛ Y).coeff c
      = ((∏ j : J, A j (i j) (cL j)) * (X ⊕ₛ Y).coeff cL)
        + ((∏ j : J, A j (i j) (cR j)) * (X ⊕ₛ Y).coeff cR) := by
    rw [← Finset.sum_subset (s₁ := {cL, cR}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hneLR]
    · intro c _ hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      by_cases hL : ∀ j, (finSumFinEquiv.symm (c j)).isLeft
      · have hne : ∃ j, c j ≠ cL j := by
          by_contra hall; push Not at hall; exact hc.1 (funext hall)
        rcases hne with ⟨j, hj⟩
        have hterm : A j (i j) (c j) = 0 := by
          dsimp only [A]
          cases hcj : finSumFinEquiv.symm (c j) with
          | inl x =>
            dsimp only
            rw [if_neg]
            intro heq
            apply hj
            apply finSumFinEquiv.symm.injective
            rw [hcj]
            simp only [cL, inlIdx, Equiv.symm_apply_apply]
            exact congrArg Sum.inl (Fin.ext heq.symm)
          | inr y =>
            have := hL j; simp [hcj] at this
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, zero_mul]
      · by_cases hR : ∀ j, (finSumFinEquiv.symm (c j)).isRight
        · have hne : ∃ j, c j ≠ cR j := by
            by_contra hall; push Not at hall; exact hc.2 (funext hall)
          rcases hne with ⟨j, hj⟩
          have hterm : A j (i j) (c j) = 0 := by
            dsimp only [A]
            cases hcj : finSumFinEquiv.symm (c j) with
            | inl x =>
              have := hR j; simp [hcj] at this
            | inr y =>
              dsimp only
              rw [if_neg]
              intro heq
              apply hj
              apply finSumFinEquiv.symm.injective
              rw [hcj]
              simp only [cR, inrIdx, Equiv.symm_apply_apply]
              exact congrArg Sum.inr (Fin.ext heq.symm)
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, zero_mul]
        · rw [directSum_coeff_mixed X Y c hL hR, mul_zero]
  rw [hsum]
  have hAL : (∏ j : J, A j (i j) (cL j)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    dsimp only [A, cL, inlIdx]
    rw [Equiv.symm_apply_apply]
    simp
  have hAR : (∏ j : J, A j (i j) (cR j)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    dsimp only [A, cR, inrIdx]
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  rw [hAL, hAR, one_mul, one_mul]
  exact congrArg₂ (· + ·) (directSum_coeff_inl X Y i).symm
    (directSum_coeff_inr X Y (fun j => (i j).cast (congrFun h j))).symm

/-! ### Diagonal / GHZ Tensors (`Δ_S(q)`) and Binary/q-ary Wires (`E_{ab}(q)`) -/

/-- The diagonal / GHZ tensor `Δ_S(q)` sharing a `q`-valued label among the sites in `S ⊆ J`,
with trivial one-dimensional spaces outside `S`. -/
def ghzTensor (k : Type*) [CommSemiring k] {J : Type*} [DecidableEq J]
    (S : Finset J) (q : ℕ) : SiteTensor k J where
  dims j := if j ∈ S then q else 1
  coeff idx := if ∃ r : Fin q, ∀ j (hj : j ∈ S), (idx j).val = r.val then 1 else 0

/-- The wire tensor `E_{ab}(q) = Δ_{a,b}(q)` sharing a `q`-valued label between sites `a` and `b`. -/
def wireTensor (k : Type*) [CommSemiring k] {J : Type*} [DecidableEq J]
    (a b : J) (q : ℕ) : SiteTensor k J :=
  ghzTensor k {a, b} q

/-- Clean canonical index tuple for `ghzTensor k S q` assigning `r : Fin q` on `S` and `0` outside. -/
def ghzIdx (k : Type*) [CommSemiring k] {J : Type*} [DecidableEq J]
    (S : Finset J) {q : ℕ} (r : Fin q) (j : J) : Fin ((ghzTensor k S q).dims j) :=
  if hj : j ∈ S then r.cast (by simp [ghzTensor, hj])
  else (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [ghzTensor, hj])

@[simp]
theorem ghzIdx_val_of_mem [CommSemiring k] [DecidableEq J]
    {S : Finset J} {q : ℕ} (r : Fin q) {j : J} (hj : j ∈ S) :
    (ghzIdx k S r j).val = r.val := by
  simp [ghzIdx, hj]

@[simp]
theorem ghzIdx_val_of_not_mem [CommSemiring k] [DecidableEq J]
    {S : Finset J} {q : ℕ} (r : Fin q) {j : J} (hj : j ∉ S) :
    (ghzIdx k S r j).val = 0 := by
  simp [ghzIdx, hj]

theorem ghzTensor_coeff_ghzIdx [CommSemiring k] [DecidableEq J]
    (S : Finset J) {q : ℕ} (r : Fin q) :
    (ghzTensor k S q).coeff (ghzIdx k S r) = 1 := by
  simp only [ghzTensor]
  rw [if_pos]
  exact ⟨r, fun j hj => ghzIdx_val_of_mem r hj⟩

theorem ghzTensor_coeff_ne_zero [CommSemiring k] [DecidableEq J]
    {S : Finset J} {q : ℕ} {idx : ∀ j : J, Fin ((ghzTensor k S q).dims j)}
    (h : (ghzTensor k S q).coeff idx ≠ 0) :
    ∃ r : Fin q, ∀ j ∈ S, (idx j).val = r.val := by
  by_contra hc
  simp only [ghzTensor, if_neg hc] at h
  exact h rfl

theorem ghzTensor_isZero_of_zero [CommSemiring k] [DecidableEq J] (S : Finset J) :
    (ghzTensor k S 0).IsZero := by
  intro idx
  simp [ghzTensor]

theorem ghzTensor_not_isZero [CommSemiring k] [Nontrivial k] [DecidableEq J]
    (S : Finset J) {q : ℕ} (hq : 0 < q) : ¬ (ghzTensor k S q).IsZero := by
  intro hz
  have h1 := ghzTensor_coeff_ghzIdx (k := k) S ⟨0, hq⟩
  have h0 := hz (ghzIdx k S ⟨0, hq⟩)
  rw [h1] at h0
  exact one_ne_zero h0

/-- A singleton GHZ tensor is restriction-equivalent to the unit tensor `1`. -/
theorem ghzTensor_singleton_equiv_one [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (a : J) {q : ℕ} (hq : 0 < q) :
    ghzTensor k ({a} : Finset J) q ≈ₜ one := by
  constructor
  · refine ⟨fun _ _ _ => 1, fun idx => ?_⟩
    have hRHS : (∑ _i' : ∀ j : J, Fin ((one : SiteTensor k J).dims j),
        (∏ _j : J, (1 : k)) * (one : SiteTensor k J).coeff _i') = 1 := by
      let u0 : ∀ j : J, Fin ((one : SiteTensor k J).dims j) := fun _ => ⟨0, Nat.one_pos⟩
      rw [Finset.sum_eq_single u0]
      · simp [one]
      · intro i' _ hne
        exfalso; apply hne; funext j; apply Fin.ext
        have hlt : (i' j).val < 1 := (i' j).isLt
        dsimp [u0]; omega
      · intro h; exact absurd (Finset.mem_univ u0) h
    rw [hRHS]
    simp only [ghzTensor, Finset.mem_singleton]
    have ha : (idx a).val < q := by
      have h := (idx a).isLt
      simpa [ghzTensor] using h
    exact if_pos ⟨⟨(idx a).val, ha⟩, fun j hj => by subst hj; rfl⟩
  · exact one_restrict_of_not_isZero (ghzTensor_not_isZero ({a} : Finset J) hq)

theorem wireTensor_self_equiv_one [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (a : J) {q : ℕ} (hq : 0 < q) :
    wireTensor k a a q ≈ₜ one := by
  unfold wireTensor
  rw [Finset.pair_eq_singleton]
  exact ghzTensor_singleton_equiv_one a hq

theorem wireTensor_comm [CommSemiring k] [DecidableEq J]
    (a b : J) (q : ℕ) :
    wireTensor k a b q = wireTensor k b a q := by
  unfold wireTensor
  rw [Finset.pair_comm]

/-- Monotonicity of `Δ_S(q)` in `q`: `q₁ ≤ q₂ → Δ_S(q₁) ≤ₜ Δ_S(q₂)`. -/
theorem ghzTensor_mono_dim [CommSemiring k] [Fintype J] [DecidableEq J] [Nonempty J]
    (S : Finset J) {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂) :
    ghzTensor k S q₁ ≤ₜ ghzTensor k S q₂ := by
  by_cases hq₁ : q₁ = 0
  · subst hq₁
    exact zero_restrict (ghzTensor_isZero_of_zero S)
  · refine ⟨fun j a b =>
      if j ∈ S then (if a.val = b.val then 1 else 0) else 1, fun idx => ?_⟩
    let i'₀ : ∀ j : J, Fin ((ghzTensor k S q₂).dims j) := fun j =>
      if hj : j ∈ S then
        (⟨(idx j).val, lt_of_lt_of_le (by simpa [ghzTensor, hj] using (idx j).isLt) hle⟩ : Fin q₂).cast
          (by simp [ghzTensor, hj])
      else (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [ghzTensor, hj])
    have hi'₀_mem : ∀ j (hj : j ∈ S), (i'₀ j).val = (idx j).val := fun j hj => by
      simp [i'₀, hj]
    have hi'₀_nmem : ∀ j (hj : j ∉ S), (i'₀ j).val = 0 := fun j hj => by
      simp [i'₀, hj]
    rw [Finset.sum_eq_single i'₀]
    · have hprod : (∏ j : J,
          if j ∈ S then (if (idx j).val = (i'₀ j).val then (1 : k) else 0) else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hj : j ∈ S
        · simp [hj, hi'₀_mem j hj]
        · simp [hj]
      rw [hprod, one_mul]
      simp only [ghzTensor]
      congr 1
      refine propext ⟨fun ⟨r, hr⟩ => ⟨⟨r.val, lt_of_lt_of_le r.isLt hle⟩, fun j hj => ?_⟩,
        fun ⟨r, hr⟩ => ?_⟩
      · rw [hi'₀_mem j hj]; exact hr j hj
      · by_cases hS : S.Nonempty
        · rcases hS with ⟨j₀, hj₀⟩
          have hrlt : r.val < q₁ := by
            have hval := hr j₀ hj₀
            rw [hi'₀_mem j₀ hj₀] at hval
            rw [← hval]
            simpa [ghzTensor, hj₀] using (idx j₀).isLt
          exact ⟨⟨r.val, hrlt⟩, fun j hj => by rw [← hi'₀_mem j hj]; exact hr j hj⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hS
          subst hS
          exact ⟨⟨0, Nat.pos_of_ne_zero hq₁⟩, fun _ hj => by simp at hj⟩
    · intro i' _ hne
      have hne' : ∃ j, j ∈ S ∧ (idx j).val ≠ (i' j).val := by
        by_contra hall; push Not at hall
        apply hne; funext j; apply Fin.ext
        by_cases hj : j ∈ S
        · rw [hi'₀_mem j hj]; exact (hall j hj).symm
        · have h1 : (i' j).val < 1 := by simpa [ghzTensor, hj] using (i' j).isLt
          rw [hi'₀_nmem j hj]; omega
      rcases hne' with ⟨j, hjS, hval⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjS, hval]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i'₀) h

/-- Restriction monotonicity in site subsets: if `S₁ ⊆ S₂`, then `Δ_{S₁}(q) ≤ₜ Δ_{S₂}(q)`. -/
theorem ghzTensor_mono_subset [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    {S₁ S₂ : Finset J} (hsub : S₁ ⊆ S₂) (q : ℕ) :
    ghzTensor k S₁ q ≤ₜ ghzTensor k S₂ q := by
  by_cases hq : q = 0
  · subst hq; exact zero_restrict (ghzTensor_isZero_of_zero S₁)
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  by_cases hS₁ : S₁.Nonempty
  · rcases hS₁ with ⟨a₀, ha₀⟩
    refine ⟨fun j a b =>
      if j ∈ S₁ then (if a.val = b.val then 1 else 0) else 1, fun idx => ?_⟩
    by_cases hagree : ∃ r : Fin q, ∀ j (hj : j ∈ S₁), (idx j).val = r.val
    · rcases hagree with ⟨r, hr⟩
      have hLHS : (ghzTensor k S₁ q).coeff idx = 1 := by
        simp only [ghzTensor]
        exact if_pos ⟨r, hr⟩
      rw [hLHS]
      let i'₀ := ghzIdx k S₂ r
      rw [Finset.sum_eq_single i'₀]
      · have hprod : (∏ j : J,
            if j ∈ S₁ then (if (idx j).val = (i'₀ j).val then (1 : k) else 0) else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          by_cases hj : j ∈ S₁
          · simp [hj, i'₀, ghzIdx_val_of_mem r (hsub hj), hr j hj]
          · simp [hj]
        rw [hprod, ghzTensor_coeff_ghzIdx, one_mul]
      · intro i' _ hne
        by_cases hvalid : ∃ r' : Fin q, ∀ j (hj : j ∈ S₂), (i' j).val = r'.val
        · rcases hvalid with ⟨r', hr'⟩
          by_cases hrr' : r = r'
          · subst hrr'
            exfalso; apply hne; funext j; apply Fin.ext
            by_cases hj : j ∈ S₂
            · rw [ghzIdx_val_of_mem r hj]; exact hr' j hj
            · have h1 : (i' j).val < 1 := by simpa [ghzTensor, hj] using (i' j).isLt
              rw [ghzIdx_val_of_not_mem r hj]; omega
          · have hneq : (idx a₀).val ≠ (i' a₀).val := by
              rw [hr a₀ ha₀, hr' a₀ (hsub ha₀)]
              exact fun heq => hrr' (Fin.ext heq)
            rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀, hneq]), zero_mul]
        · have h0 : (ghzTensor k S₂ q).coeff i' = 0 := by simp [ghzTensor, hvalid]
          rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i'₀) h
    · have hLHS : (ghzTensor k S₁ q).coeff idx = 0 := by simp [ghzTensor, hagree]
      rw [hLHS]
      symm
      refine Finset.sum_eq_zero fun i' _ => ?_
      by_cases hvalid : ∃ r' : Fin q, ∀ j (hj : j ∈ S₂), (i' j).val = r'.val
      · rcases hvalid with ⟨r', hr'⟩
        have hex : ∃ j ∈ S₁, (idx j).val ≠ (i' j).val := by
          by_contra hall; push Not at hall
          exact hagree ⟨r', fun j hj => (hall j hj).trans (hr' j (hsub hj))⟩
        rcases hex with ⟨j, hj, hneq⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hneq]), zero_mul]
      · have h0 : (ghzTensor k S₂ q).coeff i' = 0 := by simp [ghzTensor, hvalid]
        rw [h0, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS₁
    subst hS₁
    have hone : ghzTensor k (∅ : Finset J) q ≤ₜ one := by
      refine ⟨fun _ _ _ => 1, fun idx => ?_⟩
      have hRHS : (∑ _i' : ∀ j : J, Fin ((one : SiteTensor k J).dims j),
          (∏ _j : J, (1 : k)) * (one : SiteTensor k J).coeff _i') = 1 := by
        let u0 : ∀ j : J, Fin ((one : SiteTensor k J).dims j) := fun _ => ⟨0, Nat.one_pos⟩
        rw [Finset.sum_eq_single u0]
        · simp [one]
        · intro i' _ hne
          exfalso; apply hne; funext j; apply Fin.ext
          have hlt : (i' j).val < 1 := (i' j).isLt
          dsimp [u0]; omega
        · intro h; exact absurd (Finset.mem_univ u0) h
      rw [hRHS]
      simp only [ghzTensor]
      exact if_pos ⟨⟨0, hqpos⟩, fun _ hj => by simp at hj⟩
    exact restrict_trans hone (one_restrict_of_not_isZero (ghzTensor_not_isZero S₂ hqpos))

/-- Multiplicativity of `Δ_S(q)` under tensor products: `Δ_S(p * q) ≈ₜ Δ_S(p) ⊗ₛ Δ_S(q)`. -/
theorem ghzTensor_mul_equiv [CommSemiring k] [Fintype J] [DecidableEq J] [Nonempty J]
    (S : Finset J) (p q : ℕ) :
    ghzTensor k S (p * q) ≈ₜ (ghzTensor k S p ⊗ₛ ghzTensor k S q) := by
  by_cases hpq : p = 0 ∨ q = 0
  · rcases hpq with rfl | rfl
    · constructor
      · exact zero_restrict (by simpa using ghzTensor_isZero_of_zero (k := k) S)
      · exact zero_restrict (fun idx => by simp [tensorProd, ghzTensor])
    · constructor
      · exact zero_restrict (by simpa using ghzTensor_isZero_of_zero (k := k) S)
      · exact zero_restrict (fun idx => by simp [tensorProd, ghzTensor])
  push Not at hpq
  let hdim : ∀ j : J, (ghzTensor k S (p * q)).dims j = (ghzTensor k S p ⊗ₛ ghzTensor k S q).dims j :=
    fun j => by by_cases hj : j ∈ S <;> simp [ghzTensor, tensorProd, hj]
  let e : ∀ j : J, Fin ((ghzTensor k S (p * q)).dims j) ≃
      Fin ((ghzTensor k S p ⊗ₛ ghzTensor k S q).dims j) := fun j => finCongr (hdim j)
  have he_val : ∀ j x, (e j x).val = x.val := fun j x => by simp [e]
  have hcoeff : ∀ idx,
      (ghzTensor k S (p * q)).coeff idx =
      (ghzTensor k S p ⊗ₛ ghzTensor k S q).coeff (fun j => e j (idx j)) := by
    intro idx
    simp only [tensorProd, ghzTensor]
    by_cases h1 : ∃ r : Fin (p * q), ∀ j (hj : j ∈ S), (idx j).val = r.val
    · rcases h1 with ⟨r, hr⟩
      let rp := (finProdFinEquiv.symm r).1
      let rq := (finProdFinEquiv.symm r).2
      have hpair : ∀ j (hj : j ∈ S),
          ((finProdFinEquiv.symm (e j (idx j))).1).val = rp.val ∧
          ((finProdFinEquiv.symm (e j (idx j))).2).val = rq.val := by
        intro j hj
        have hval : (e j (idx j)).val = r.val := by rw [he_val]; exact hr j hj
        have hdj : (ghzTensor k S q).dims j = q := by simp [ghzTensor, hj]
        change (e j (idx j)).val / (ghzTensor k S q).dims j = r.val / q ∧
               (e j (idx j)).val % (ghzTensor k S q).dims j = r.val % q
        rw [hdj, hval]
        exact ⟨rfl, rfl⟩
      rw [if_pos ⟨r, hr⟩, if_pos ⟨rp, fun j hj => (hpair j hj).1⟩,
          if_pos ⟨rq, fun j hj => (hpair j hj).2⟩, mul_one]
    · rw [if_neg h1]
      by_cases hRp : ∃ rp : Fin p, ∀ j ∈ S, ((finProdFinEquiv.symm (e j (idx j))).1).val = rp.val
      · by_cases hRq : ∃ rq : Fin q, ∀ j ∈ S, ((finProdFinEquiv.symm (e j (idx j))).2).val = rq.val
        · exfalso
          rcases hRp with ⟨rp, hrp⟩
          rcases hRq with ⟨rq, hrq⟩
          apply h1
          refine ⟨finProdFinEquiv (rp, rq), fun j hj => ?_⟩
          have h1' : (e j (idx j)).val / (ghzTensor k S q).dims j = rp.val := hrp j hj
          have h2' : (e j (idx j)).val % (ghzTensor k S q).dims j = rq.val := hrq j hj
          have hdj : (ghzTensor k S q).dims j = q := by simp [ghzTensor, hj]
          rw [hdj, he_val] at h1' h2'
          change (idx j).val = rq.val + q * rp.val
          have hdiv := Nat.mod_add_div (idx j).val q
          rw [h1', h2'] at hdiv
          exact hdiv.symm
        · symm; exact mul_eq_zero_of_right _ (if_neg hRq)
      · symm; exact mul_eq_zero_of_left (if_neg hRp) _
  constructor
  · refine ⟨fun j a b => if e j a = b then 1 else 0, fun idx => ?_⟩
    rw [Finset.sum_eq_single (fun j => e j (idx j))]
    · simp [hcoeff idx]
    · intro i' _ hne
      have hne' : ∃ j, e j (idx j) ≠ i' j := by
        by_contra hall; push Not at hall; exact hne (funext fun j => (hall j).symm)
      rcases hne' with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun j a b => if (e j).symm a = b then 1 else 0, fun idx => ?_⟩
    rw [Finset.sum_eq_single (fun j => (e j).symm (idx j))]
    · simp only [↓reduceIte, Finset.prod_const_one, one_mul]
      rw [hcoeff (fun j => (e j).symm (idx j))]
      simp only [Equiv.apply_symm_apply]
    · intro i' _ hne
      have hne' : ∃ j, (e j).symm (idx j) ≠ i' j := by
        by_contra hall; push Not at hall; exact hne (funext fun j => (hall j).symm)
      rcases hne' with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete wire transitivity (triangle inequality source):
`E_{ac}(q) ≤ₜ E_{ab}(q) ⊗ₛ E_{bc}(q)`. -/
theorem wireTensor_trans [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (a b c : J) (q : ℕ) :
    wireTensor k a c q ≤ₜ (wireTensor k a b q ⊗ₛ wireTensor k b c q) := by
  by_cases hq : q = 0
  · subst hq; exact zero_restrict (ghzTensor_isZero_of_zero _)
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  by_cases hac : a = c
  · subst hac
    exact restrict_trans (wireTensor_self_equiv_one a hqpos).1
      (one_restrict_of_not_isZero fun hz => by
        have h1 := ghzTensor_coeff_ghzIdx (k := k) ({a, b} : Finset J) ⟨0, hqpos⟩
        have h2 := ghzTensor_coeff_ghzIdx (k := k) ({b, a} : Finset J) ⟨0, hqpos⟩
        have h0 := hz (fun j => finProdFinEquiv
          (ghzIdx k ({a, b} : Finset J) ⟨0, hqpos⟩ j, ghzIdx k ({b, a} : Finset J) ⟨0, hqpos⟩ j))
        have heq := tensorProd_coeff_mk (X := wireTensor k a b q) (Y := wireTensor k b a q)
          (ghzIdx k ({a, b} : Finset J) ⟨0, hqpos⟩) (ghzIdx k ({b, a} : Finset J) ⟨0, hqpos⟩)
        rw [heq] at h0
        change (ghzTensor k {a, b} q).coeff (ghzIdx k {a, b} ⟨0, hqpos⟩) *
               (ghzTensor k {b, a} q).coeff (ghzIdx k {b, a} ⟨0, hqpos⟩) = 0 at h0
        rw [h1, h2, mul_one] at h0
        exact one_ne_zero h0)
  by_cases hab : a = b
  · subst hab
    have h1 := (wireTensor_self_equiv_one (k := k) a hqpos).2
    have h2 : (one ⊗ₛ wireTensor k a c q) ≤ₜ (wireTensor k a a q ⊗ₛ wireTensor k a c q) :=
      tensorProd_restrict_mono h1 (restrict_refl _)
    exact restrict_trans (one_tensorProd_equiv _).2 h2
  by_cases hbc : b = c
  · subst hbc
    have h1 := (wireTensor_self_equiv_one (k := k) b hqpos).2
    have h2 : (wireTensor k a b q ⊗ₛ one) ≤ₜ (wireTensor k a b q ⊗ₛ wireTensor k b b q) :=
      tensorProd_restrict_mono (restrict_refl _) h1
    exact restrict_trans (restrict_trans (one_tensorProd_equiv _).2 (tensorProd_comm _ _).1) h2
  refine ⟨fun j out inp =>
    if j = a then (if out.val = (finProdFinEquiv.symm inp).1.val then 1 else 0)
    else if j = c then (if out.val = (finProdFinEquiv.symm inp).2.val then 1 else 0)
    else if j = b then (if (finProdFinEquiv.symm inp).1.val = (finProdFinEquiv.symm inp).2.val then 1 else 0)
    else 1, fun idx => ?_⟩
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  by_cases heq : (idx a).val = (idx c).val
  · have hval_lt : (idx a).val < q := by
      have := (idx a).isLt; simpa [wireTensor, ghzTensor] using this
    let r : Fin q := ⟨(idx a).val, hval_lt⟩
    have hLHS : (wireTensor k a c q).coeff idx = 1 := by
      simp only [wireTensor, ghzTensor]
      rw [if_pos]
      refine ⟨r, fun j hj => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rfl
      · exact heq.symm
    rw [hLHS]
    let i'₀ : ∀ j : J, Fin ((wireTensor k a b q ⊗ₛ wireTensor k b c q).dims j) := fun j =>
      finProdFinEquiv (ghzIdx k {a, b} r j, ghzIdx k {b, c} r j)
    rw [Finset.sum_eq_single i'₀]
    · have hprod : (∏ j : J,
          if j = a then (if (idx j).val = (finProdFinEquiv.symm (i'₀ j)).1.val then (1 : k) else 0)
          else if j = c then (if (idx j).val = (finProdFinEquiv.symm (i'₀ j)).2.val then 1 else 0)
          else if j = b then (if (finProdFinEquiv.symm (i'₀ j)).1.val = (finProdFinEquiv.symm (i'₀ j)).2.val then 1 else 0)
          else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hja : j = a
        · subst hja; simp [i'₀, r]
        · by_cases hjc : j = c
          · subst hjc; simp [hca, i'₀, r, heq]
          · by_cases hjb : j = b
            · subst hjb; simp [hba, hbc, i'₀]
            · simp [hja, hjc, hjb]
      have hRHS : (wireTensor k a b q ⊗ₛ wireTensor k b c q).coeff i'₀ = 1 := by
        dsimp only [i'₀]
        unfold wireTensor
        rw [tensorProd_coeff_mk, ghzTensor_coeff_ghzIdx, ghzTensor_coeff_ghzIdx, mul_one]
      rw [hprod, hRHS, one_mul]
    · intro i' _ hne
      by_cases hvalid : (wireTensor k a b q ⊗ₛ wireTensor k b c q).coeff i' ≠ 0
      · have hpair_nz := mul_ne_zero_iff.mp hvalid
        have h1 := ghzTensor_coeff_ne_zero (S := {a, b}) hpair_nz.1
        have h2 := ghzTensor_coeff_ne_zero (S := {b, c}) hpair_nz.2
        rcases h1 with ⟨r₁, hr₁⟩
        rcases h2 with ⟨r₂, hr₂⟩
        by_cases hr₁r : r₁ = r
        · subst hr₁r
          by_cases hr₂r : r₂ = r
          · subst hr₂r
            exfalso; apply hne; funext j
            apply finProdFinEquiv.symm.injective
            ext
            · simp only [i'₀, Equiv.symm_apply_apply]
              by_cases hj : j ∈ ({a, b} : Finset J)
              · rw [ghzIdx_val_of_mem r hj]; exact hr₁ j hj
              · have hlt : ((finProdFinEquiv.symm (i' j)).1).val < 1 := by
                  simpa [wireTensor, ghzTensor, hj] using ((finProdFinEquiv.symm (i' j)).1).isLt
                rw [ghzIdx_val_of_not_mem r hj]; omega
            · simp only [i'₀, Equiv.symm_apply_apply]
              by_cases hj : j ∈ ({b, c} : Finset J)
              · rw [ghzIdx_val_of_mem r hj]; exact hr₂ j hj
              · have hlt : ((finProdFinEquiv.symm (i' j)).2).val < 1 := by
                  simpa [wireTensor, ghzTensor, hj] using ((finProdFinEquiv.symm (i' j)).2).isLt
                rw [ghzIdx_val_of_not_mem r hj]; omega
          · have hneq : (idx c).val ≠ ((finProdFinEquiv.symm (i' c)).2).val := by
              rw [← heq, hr₂ c (by simp)]
              exact fun h => hr₂r (Fin.ext h.symm)
            rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hca, hneq]), zero_mul]
        · have hneq : (idx a).val ≠ ((finProdFinEquiv.symm (i' a)).1).val := by
            rw [hr₁ a (by simp)]
            exact fun h => hr₁r (Fin.ext h.symm)
          rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hneq]), zero_mul]
      · push Not at hvalid
        rw [hvalid, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i'₀) h
  · have hLHS : (wireTensor k a c q).coeff idx = 0 := by
      simp only [wireTensor, ghzTensor]
      rw [if_neg]
      rintro ⟨r, hr⟩
      exact heq ((hr a (by simp)).trans (hr c (by simp)).symm)
    rw [hLHS]
    symm
    refine Finset.sum_eq_zero fun i' _ => ?_
    by_cases hvalid : (wireTensor k a b q ⊗ₛ wireTensor k b c q).coeff i' ≠ 0
    · have hpair_nz := mul_ne_zero_iff.mp hvalid
      have h1 := ghzTensor_coeff_ne_zero (S := {a, b}) hpair_nz.1
      have h2 := ghzTensor_coeff_ne_zero (S := {b, c}) hpair_nz.2
      rcases h1 with ⟨r₁, hr₁⟩
      rcases h2 with ⟨r₂, hr₂⟩
      by_cases ha_ok : (idx a).val = r₁.val
      · by_cases hb_ok : r₁.val = r₂.val
        · have hc_bad : (idx c).val ≠ ((finProdFinEquiv.symm (i' c)).2).val := by
            rw [hr₂ c (by simp), ← hb_ok, ← ha_ok]
            exact Ne.symm heq
          rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hca, hc_bad]), zero_mul]
        · have hb_bad : ((finProdFinEquiv.symm (i' b)).1).val ≠ ((finProdFinEquiv.symm (i' b)).2).val := by
            rw [hr₁ b (by simp), hr₂ b (by simp)]
            exact hb_ok
          rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hba, hbc, hb_bad]), zero_mul]
      · have ha_bad : (idx a).val ≠ ((finProdFinEquiv.symm (i' a)).1).val := by
          rw [hr₁ a (by simp)]
          exact ha_ok
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha_bad]), zero_mul]
    · push Not at hvalid
      rw [hvalid, mul_zero]

/-- GHZ-wire fusion: attaching a wire from `a ∈ S` to `b` supplies `Δ_{S ∪ {b}}(q)`.
By induction, any spanning tree over `S` upper-bounds `δ(S)`. -/
theorem ghzTensor_insert_restrict_mul_wire [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    {S : Finset J} {a : J} (ha : a ∈ S) (b : J) (q : ℕ) :
    ghzTensor k (insert b S) q ≤ₜ (ghzTensor k S q ⊗ₛ wireTensor k a b q) := by
  by_cases hq : q = 0
  · subst hq; exact zero_restrict (ghzTensor_isZero_of_zero _)
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  by_cases hb : b ∈ S
  · rw [Finset.insert_eq_of_mem hb]
    have h1 := one_restrict_of_not_isZero (ghzTensor_not_isZero (k := k) ({a, b} : Finset J) hqpos)
    have h2 : (ghzTensor k S q ⊗ₛ one) ≤ₜ (ghzTensor k S q ⊗ₛ wireTensor k a b q) :=
      tensorProd_restrict_mono (restrict_refl _) h1
    exact restrict_trans (restrict_trans (one_tensorProd_equiv _).2 (tensorProd_comm _ _).1) h2
  have hba : b ≠ a := fun heq => hb (heq ▸ ha)
  refine ⟨fun j out inp =>
    if j = a then
      (if out.val = (finProdFinEquiv.symm inp).1.val ∧ out.val = (finProdFinEquiv.symm inp).2.val
       then 1 else 0)
    else if j = b then
      (if out.val = (finProdFinEquiv.symm inp).2.val then 1 else 0)
    else if j ∈ S then
      (if out.val = (finProdFinEquiv.symm inp).1.val then 1 else 0)
    else 1, fun idx => ?_⟩
  by_cases hagree : ∃ r : Fin q, ∀ j ∈ insert b S, (idx j).val = r.val
  · rcases hagree with ⟨r, hr⟩
    have hLHS : (ghzTensor k (insert b S) q).coeff idx = 1 := by
      simp only [ghzTensor]
      exact if_pos ⟨r, hr⟩
    rw [hLHS]
    let i'₀ : ∀ j : J, Fin ((ghzTensor k S q ⊗ₛ wireTensor k a b q).dims j) := fun j =>
      finProdFinEquiv (ghzIdx k S r j, ghzIdx k {a, b} r j)
    rw [Finset.sum_eq_single i'₀]
    · have hprod : (∏ j : J,
          if j = a then
            (if (idx j).val = (finProdFinEquiv.symm (i'₀ j)).1.val ∧
                (idx j).val = (finProdFinEquiv.symm (i'₀ j)).2.val then (1 : k) else 0)
          else if j = b then
            (if (idx j).val = (finProdFinEquiv.symm (i'₀ j)).2.val then 1 else 0)
          else if j ∈ S then
            (if (idx j).val = (finProdFinEquiv.symm (i'₀ j)).1.val then 1 else 0)
          else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hja : j = a
        · subst hja; simp [i'₀, ha, hr j (Finset.mem_insert_of_mem ha)]
        · by_cases hjb : j = b
          · subst hjb; simp [hba, i'₀, hr j (Finset.mem_insert_self j S)]
          · by_cases hjS : j ∈ S
            · simp [hja, hjb, hjS, i'₀, hr j (Finset.mem_insert_of_mem hjS)]
            · simp [hja, hjb, hjS]
      have hRHS : (ghzTensor k S q ⊗ₛ wireTensor k a b q).coeff i'₀ = 1 := by
        dsimp only [i'₀]
        unfold wireTensor
        rw [tensorProd_coeff_mk, ghzTensor_coeff_ghzIdx, ghzTensor_coeff_ghzIdx, mul_one]
      rw [hprod, hRHS, one_mul]
    · intro i' _ hne
      by_cases hvalid : (ghzTensor k S q ⊗ₛ wireTensor k a b q).coeff i' ≠ 0
      · have hpair_nz := mul_ne_zero_iff.mp hvalid
        have h1 := ghzTensor_coeff_ne_zero (S := S) hpair_nz.1
        have h2 := ghzTensor_coeff_ne_zero (S := {a, b}) hpair_nz.2
        rcases h1 with ⟨r₁, hr₁⟩
        rcases h2 with ⟨r₂, hr₂⟩
        by_cases hr₁r : r₁ = r
        · subst hr₁r
          by_cases hr₂r : r₂ = r₁
          · subst hr₂r
            exfalso; apply hne; funext j
            apply finProdFinEquiv.symm.injective
            ext
            · simp only [i'₀, Equiv.symm_apply_apply]
              by_cases hj : j ∈ S
              · rw [ghzIdx_val_of_mem r₂ hj]; exact hr₁ j hj
              · have hlt : ((finProdFinEquiv.symm (i' j)).1).val < 1 := by
                  simpa [ghzTensor, hj] using ((finProdFinEquiv.symm (i' j)).1).isLt
                rw [ghzIdx_val_of_not_mem r₂ hj]; omega
            · simp only [i'₀, Equiv.symm_apply_apply]
              by_cases hj : j ∈ ({a, b} : Finset J)
              · rw [ghzIdx_val_of_mem r₂ hj]; exact hr₂ j hj
              · have hlt : ((finProdFinEquiv.symm (i' j)).2).val < 1 := by
                  simpa [wireTensor, ghzTensor, hj] using ((finProdFinEquiv.symm (i' j)).2).isLt
                rw [ghzIdx_val_of_not_mem r₂ hj]; omega
          · have hneq : (idx b).val ≠ ((finProdFinEquiv.symm (i' b)).2).val := by
              rw [hr b (Finset.mem_insert_self b S), hr₂ b (by simp)]
              exact fun h => hr₂r (Fin.ext h.symm)
            rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hba, hneq]), zero_mul]
        · have hneq : (idx a).val ≠ ((finProdFinEquiv.symm (i' a)).1).val := by
            rw [hr a (Finset.mem_insert_of_mem ha), hr₁ a ha]
            exact fun h => hr₁r (Fin.ext h.symm)
          rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hneq]), zero_mul]
      · push Not at hvalid
        rw [hvalid, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i'₀) h
  · have hLHS : (ghzTensor k (insert b S) q).coeff idx = 0 := by
      simp only [ghzTensor, if_neg hagree]
    rw [hLHS]
    symm
    refine Finset.sum_eq_zero fun i' _ => ?_
    by_cases hvalid : (ghzTensor k S q ⊗ₛ wireTensor k a b q).coeff i' ≠ 0
    · have hpair_nz := mul_ne_zero_iff.mp hvalid
      have h1 := ghzTensor_coeff_ne_zero (S := S) hpair_nz.1
      have h2 := ghzTensor_coeff_ne_zero (S := {a, b}) hpair_nz.2
      rcases h1 with ⟨r₁, hr₁⟩
      rcases h2 with ⟨r₂, hr₂⟩
      by_cases ha_ok : (idx a).val = r₁.val ∧ (idx a).val = r₂.val
      · have hr12 : r₁ = r₂ := Fin.ext (ha_ok.1.symm.trans ha_ok.2)
        subst hr12
        by_cases hb_ok : (idx b).val = r₁.val
        · have hex : ∃ j ∈ S, (idx j).val ≠ r₁.val := by
            by_contra hall; push Not at hall
            apply hagree
            refine ⟨r₁, fun j hj => ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact hb_ok
            · exact hall j hjS
          rcases hex with ⟨j, hjS, hjne⟩
          have hja : j ≠ a := fun h => hjne (h ▸ ha_ok.1)
          have hjb : j ≠ b := fun h => hb (h ▸ hjS)
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hja, hjb, hjS, hr₁ j hjS, hjne]), zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hba, hr₂ b (by simp), hb_ok]), zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hr₁ a ha, hr₂ a (by simp), ha_ok]), zero_mul]
    · push Not at hvalid
      rw [hvalid, mul_zero]

end SiteTensor

/-! ### Strassen Spectral Points and Induced Pseudometric -/

open SiteTensor

/-- A Strassen spectral point `F` on concrete tensors over `k` at sites `J`:
nonnegative, normalized (`F(0) = 0`, `F(1) = 1`), monotone under concrete tensor restriction,
multiplicative under `⊗ₜ`, and additive under `⊕ₜ`. -/
structure SpectralPoint (k : Type*) [CommSemiring k] (J : Type*) [Fintype J] [DecidableEq J] where
  toFun : SiteTensor k J → ℝ
  nonneg : ∀ T, 0 ≤ toFun T
  map_zero : toFun SiteTensor.zero = 0
  map_one : toFun SiteTensor.one = 1
  mono : ∀ {X Y : SiteTensor k J}, (X ≤ₜ Y) → toFun X ≤ toFun Y
  map_mul : ∀ X Y : SiteTensor k J, toFun (X ⊗ₛ Y) = toFun X * toFun Y
  map_add : ∀ X Y : SiteTensor k J, toFun (X ⊕ₛ Y) = toFun X + toFun Y

namespace SpectralPoint

variable {k : Type*} {J : Type*}

instance [CommSemiring k] [Fintype J] [DecidableEq J] :
    CoeFun (SpectralPoint k J) (fun _ => SiteTensor k J → ℝ) :=
  ⟨SpectralPoint.toFun⟩

theorem map_equiv [CommSemiring k] [Fintype J] [DecidableEq J] (F : SpectralPoint k J)
    {X Y : SiteTensor k J} (h : X ≈ₜ Y) : F X = F Y :=
  le_antisymm (F.mono h.1) (F.mono h.2)

theorem map_isZero [CommSemiring k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {T : SiteTensor k J} (hT : T.IsZero) : F T = 0 := by
  have hle : F T ≤ F SiteTensor.zero := F.mono (SiteTensor.zero_restrict hT)
  rw [F.map_zero] at hle
  exact le_antisymm hle (F.nonneg T)

theorem one_le_of_not_isZero [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {T : SiteTensor k J} (hT : ¬ T.IsZero) : 1 ≤ F T := by
  rw [← F.map_one]
  exact F.mono (SiteTensor.one_restrict_of_not_isZero hT)

theorem pos_of_not_isZero [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {T : SiteTensor k J} (hT : ¬ T.IsZero) : 0 < F T :=
  lt_of_lt_of_le zero_lt_one (F.one_le_of_not_isZero hT)

/-- Ordinary-sum subadditivity: `F(X + Y) ≤ F(X) + F(Y)` for same-dimension tensors. -/
theorem map_ordinarySum_le [CommSemiring k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {X Y : SiteTensor k J} (h : X.dims = Y.dims) :
    F (SiteTensor.ordinarySum h) ≤ F X + F Y := by
  calc
    F (SiteTensor.ordinarySum h) ≤ F (X ⊕ₛ Y) := F.mono (ordinarySum_restrict_directSum h)
    _ = F X + F Y := F.map_add X Y

/-- The logarithmic price `H_F(T) = log₂ F(T)` (for nonzero tensors). -/
noncomputable def price [CommSemiring k] [Fintype J] [DecidableEq J] (F : SpectralPoint k J)
    (T : SiteTensor k J) : ℝ :=
  Real.logb 2 (F T)

/-- The wire pseudometric induced by `F`: `d_F(a, b) = log₂ F(E_{ab}(2))`. -/
noncomputable def wireDist [CommSemiring k] [Fintype J] [DecidableEq J]
    (F : SpectralPoint k J) (a b : J) : ℝ :=
  F.price (wireTensor k a b 2)

/-- The shared-bit GHZ price `δ_F(S) = log₂ F(Δ_S(2))`. -/
noncomputable def ghzPrice [CommSemiring k] [Fintype J] [DecidableEq J]
    (F : SpectralPoint k J) (S : Finset J) : ℝ :=
  F.price (ghzTensor k S 2)

theorem price_nonneg [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {T : SiteTensor k J} (hT : ¬ T.IsZero) :
    0 ≤ F.price T := by
  unfold price
  exact Real.logb_nonneg (by norm_num) (F.one_le_of_not_isZero hT)

theorem price_mono [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {X Y : SiteTensor k J} (hX : ¬ X.IsZero) (h : X ≤ₜ Y) :
    F.price X ≤ F.price Y := by
  unfold price
  exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (F.pos_of_not_isZero hX) (F.mono h)

theorem price_mul [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {X Y : SiteTensor k J} (hX : ¬ X.IsZero) (hY : ¬ Y.IsZero) :
    F.price (X ⊗ₛ Y) = F.price X + F.price Y := by
  unfold price
  rw [F.map_mul, Real.logb_mul (ne_of_gt (F.pos_of_not_isZero hX))
    (ne_of_gt (F.pos_of_not_isZero hY))]

theorem wireDist_nonneg [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) (a b : J) : 0 ≤ F.wireDist a b :=
  F.price_nonneg (ghzTensor_not_isZero {a, b} (by norm_num))

theorem wireDist_self [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) (a : J) : F.wireDist a a = 0 := by
  unfold wireDist price
  rw [F.map_equiv (wireTensor_self_equiv_one a (by norm_num)), F.map_one, Real.logb_one]

theorem wireDist_comm [CommSemiring k] [Fintype J] [DecidableEq J]
    (F : SpectralPoint k J) (a b : J) : F.wireDist a b = F.wireDist b a := by
  unfold wireDist
  rw [wireTensor_comm]

theorem wireDist_triangle [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) (a b c : J) :
    F.wireDist a c ≤ F.wireDist a b + F.wireDist b c := by
  unfold wireDist
  have h1 := F.price_mono (ghzTensor_not_isZero (k := k) {a, c} (by norm_num : 0 < 2))
    (wireTensor_trans a b c 2)
  have h2 := F.price_mul (ghzTensor_not_isZero (k := k) {a, b} (by norm_num : 0 < 2))
    (ghzTensor_not_isZero (k := k) {b, c} (by norm_num : 0 < 2))
  unfold wireTensor at h1 ⊢
  linarith

/-- Every spectral point induces a `PseudoMetricSpace` on its finite site set `J`! -/
@[instance_reducible]
noncomputable def toPseudoMetricSpace [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) : PseudoMetricSpace J where
  dist := F.wireDist
  dist_self := F.wireDist_self
  dist_comm := F.wireDist_comm
  dist_triangle := F.wireDist_triangle
  edist_dist x y := by
    exact (ENNReal.ofReal_eq_coe_nnreal (F.wireDist_nonneg x y)).symm ▸ rfl

/-- Diameter lower bound on `δ_F(S)`: for any `a, b ∈ S`, `d_F(a, b) ≤ δ_F(S)`. -/
theorem wireDist_le_ghzPrice [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {S : Finset J} {a b : J} (ha : a ∈ S) (hb : b ∈ S) :
    F.wireDist a b ≤ F.ghzPrice S := by
  unfold wireDist ghzPrice wireTensor
  have hsub : ({a, b} : Finset J) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact F.price_mono (ghzTensor_not_isZero _ (by norm_num : 0 < 2)) (ghzTensor_mono_subset hsub 2)

/-- Incremental tree step: `δ_F(insert b S) ≤ δ_F(S) + d_F(a, b)` for `a ∈ S`. -/
theorem ghzPrice_insert_le [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {S : Finset J} {a : J} (ha : a ∈ S) (b : J) :
    F.ghzPrice (insert b S) ≤ F.ghzPrice S + F.wireDist a b := by
  unfold ghzPrice wireDist
  have h1 := F.price_mono (ghzTensor_not_isZero (k := k) (insert b S) (by norm_num : 0 < 2))
    (ghzTensor_insert_restrict_mul_wire ha b 2)
  have h2 := F.price_mul (ghzTensor_not_isZero (k := k) S (by norm_num : 0 < 2))
    (ghzTensor_not_isZero (k := k) {a, b} (by norm_num : 0 < 2))
  unfold wireTensor at h1 ⊢
  linarith

/-- Exact power-scaling law for diagonal tensors: `F(Δ_S(q^n)) = F(Δ_S(q))^n`. -/
theorem map_ghzTensor_pow [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) (S : Finset J) (q n : ℕ) :
    F (ghzTensor k S (q ^ n)) = (F (ghzTensor k S q)) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    have hone : ghzTensor k S 1 ≈ₜ one := by
      constructor
      · refine ⟨fun _ _ _ => 1, fun idx => ?_⟩
        have hRHS : (∑ _i' : ∀ j : J, Fin ((one : SiteTensor k J).dims j),
            (∏ _j : J, (1 : k)) * (one : SiteTensor k J).coeff _i') = 1 := by
          let u0 : ∀ j : J, Fin ((one : SiteTensor k J).dims j) := fun _ => ⟨0, Nat.one_pos⟩
          rw [Finset.sum_eq_single u0]
          · simp [one]
          · intro i' _ hne
            exfalso; apply hne; funext j; apply Fin.ext
            have hlt : (i' j).val < 1 := (i' j).isLt
            dsimp [u0]; omega
          · intro h; exact absurd (Finset.mem_univ u0) h
        rw [hRHS]
        simp only [ghzTensor]
        rw [if_pos]
        refine ⟨⟨0, Nat.one_pos⟩, fun j hj => ?_⟩
        have hlt : (idx j).val < 1 := by simpa [ghzTensor, hj] using (idx j).isLt
        omega
      · exact one_restrict_of_not_isZero (ghzTensor_not_isZero S Nat.one_pos)
    rw [F.map_equiv hone, F.map_one]
  | succ n ih =>
    rw [pow_succ, F.map_equiv (ghzTensor_mul_equiv S (q ^ n) q), F.map_mul, ih, pow_succ]

/-- Exact logarithmic scaling law (ETG §2.2): for every `q ≥ 1`,
`H_F(Δ_S(q)) = δ_F(S) * log₂ q`. -/
theorem price_ghzTensor_eq [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) (S : Finset J) {q : ℕ} (hq : 1 ≤ q) :
    F.price (ghzTensor k S q) = F.ghzPrice S * Real.logb 2 q := by
  have hqpos : 0 < q := hq
  by_cases hq1 : q = 1
  · subst hq1
    have hval : F (ghzTensor k S 1) = 1 := by
      have h0 := F.map_ghzTensor_pow S 1 0
      simpa using h0
    unfold price
    simp [hval]
  have hq2 : 2 ≤ q := by omega
  have hbound : ∀ n : ℕ, 0 < n →
      |F.price (ghzTensor k S q) - F.ghzPrice S * Real.logb 2 q| ≤ F.ghzPrice S / (n : ℝ) := by
    intro n hn
    have hqn_pos : 0 < q ^ n := Nat.pow_pos hqpos
    let m : ℕ := Nat.log 2 (q ^ n)
    have hle_left : 2 ^ m ≤ q ^ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hqn_pos)
    have hlt_right : q ^ n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q ^ n)
    have hle_right : q ^ n ≤ 2 ^ (m + 1) := le_of_lt hlt_right
    have hF_left : (F (ghzTensor k S 2)) ^ m ≤ (F (ghzTensor k S q)) ^ n := by
      rw [← F.map_ghzTensor_pow S 2 m, ← F.map_ghzTensor_pow S q n]
      exact F.mono (ghzTensor_mono_dim S hle_left)
    have hF_right : (F (ghzTensor k S q)) ^ n ≤ (F (ghzTensor k S 2)) ^ (m + 1) := by
      rw [← F.map_ghzTensor_pow S 2 (m + 1), ← F.map_ghzTensor_pow S q n]
      exact F.mono (ghzTensor_mono_dim S hle_right)
    have hF2_pos : 0 < F (ghzTensor k S 2) := F.pos_of_not_isZero (ghzTensor_not_isZero S (by norm_num))
    have hFq_pos : 0 < F (ghzTensor k S q) := F.pos_of_not_isZero (ghzTensor_not_isZero S hqpos)
    have hlog_left : (m : ℝ) * F.ghzPrice S ≤ (n : ℝ) * F.price (ghzTensor k S q) := by
      unfold ghzPrice price
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hF2_pos m) hF_left
      rwa [Real.logb_pow, Real.logb_pow] at h1
    have hlog_right : (n : ℝ) * F.price (ghzTensor k S q) ≤ ((m : ℝ) + 1) * F.ghzPrice S := by
      unfold ghzPrice price
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hFq_pos n) hF_right
      rw [Real.logb_pow, Real.logb_pow] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hm_left : (m : ℝ) ≤ (n : ℝ) * Real.logb 2 q := by
      have hcast : ((2 : ℝ) ^ m) ≤ ((q : ℝ) ^ n) := by exact_mod_cast hle_left
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by norm_num) m) hcast
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
    have hm_right : (n : ℝ) * Real.logb 2 q ≤ (m : ℝ) + 1 := by
      have hcast : ((q : ℝ) ^ n) ≤ ((2 : ℝ) ^ (m + 1)) := by exact_mod_cast hle_right
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by exact_mod_cast hqpos) n) hcast
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hδ_nn : 0 ≤ F.ghzPrice S := F.price_nonneg (ghzTensor_not_isZero S (by norm_num))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [abs_le]
    constructor
    · have hstep : (n : ℝ) * (F.ghzPrice S * Real.logb 2 q) - F.ghzPrice S ≤
          (n : ℝ) * F.price (ghzTensor k S q) := by
        calc
          (n : ℝ) * (F.ghzPrice S * Real.logb 2 q) - F.ghzPrice S
            = ((n : ℝ) * Real.logb 2 q - 1) * F.ghzPrice S := by ring
          _ ≤ (m : ℝ) * F.ghzPrice S := by nlinarith
          _ ≤ (n : ℝ) * F.price (ghzTensor k S q) := hlog_left
      have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hn_pos)
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos),
          mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
      linarith
    · have hstep : (n : ℝ) * F.price (ghzTensor k S q) ≤
          (n : ℝ) * (F.ghzPrice S * Real.logb 2 q) + F.ghzPrice S := by
        calc
          (n : ℝ) * F.price (ghzTensor k S q) ≤ ((m : ℝ) + 1) * F.ghzPrice S := hlog_right
          _ ≤ ((n : ℝ) * Real.logb 2 q + 1) * F.ghzPrice S := by nlinarith
          _ = (n : ℝ) * (F.ghzPrice S * Real.logb 2 q) + F.ghzPrice S := by ring
      have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hn_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hn_pos), add_div,
          mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
      linarith
  by_contra hne
  have hpos : 0 < |F.price (ghzTensor k S q) - F.ghzPrice S * Real.logb 2 q| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (F.ghzPrice S / |F.price (ghzTensor k S q) - F.ghzPrice S * Real.logb 2 q|)
  have hn_pos : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    have hnn : 0 ≤ F.ghzPrice S / |F.price (ghzTensor k S q) - F.ghzPrice S * Real.logb 2 q| :=
      div_nonneg (F.price_nonneg (ghzTensor_not_isZero S (by norm_num))) (le_of_lt hpos)
    linarith
  have h1 := hbound n hn_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h2 : F.ghzPrice S / (n : ℝ) < |F.price (ghzTensor k S q) - F.ghzPrice S * Real.logb 2 q| := by
    rw [div_lt_iff₀ hn_real]
    have := (div_lt_iff₀ hpos).mp hn
    linarith
  linarith

end SpectralPoint

end HyperbolicTensorSpectrum
