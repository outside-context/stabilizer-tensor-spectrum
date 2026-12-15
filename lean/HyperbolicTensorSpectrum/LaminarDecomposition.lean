import HyperbolicTensorSpectrum.LaminarObstruction
import HyperbolicTensorSpectrum.FlatteningRank
import HyperbolicTensorSpectrum.UnboundedBeyondCut
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

/-!
# Concrete Laminar Decomposition Obstruction for `SiteTensor`

Bridges our abstract filtered quotient-tree theorem `QuotTree.laminar_small_rank_obstruction`
(`LaminarObstruction.lean`) directly to concrete `SiteTensor k J` sum decompositions:

1. `matrix_rank_factorization`: every matrix `M : Matrix R C k` factors as
   `M r c = ∑ s : Fin M.rank, u s r * v s c`.
2. `SubtreePath T`: concrete paths from the root of a binary laminar tree `T : LamTree J`
   to any subtree `p.target : LamTree J`.
3. `SubspaceTree k S q t` & `buildQuotTree`: attaches a subspace `U_u ≤ rawSpace u` to every
   subtree `u` of `T`, and constructs `qt : QuotTree k S q T` bottom-up using **ONLY descendant
   maps on `u`'s legs** (`Submodule.map (evalMap ql ⊗ evalMap qr) U_u`)
   with `budgetSum qt ≤ subspaceBudgetSum st`.
4. `monomialTensor k S q : SiteTensor k J`: the concrete shared-index monomial tensor
   `⨂_{α : Fin H} Δ_{S α}(q α)` (in the site-product basis `LeafIdx S q j`).
5. **Headline Theorem (`laminar_siteTensor_decomposition_obstruction`)**:
   For ANY field `k`, valid covering binary laminar tree `T : LamTree J`, hyperedges `S` of size
   `≥ 2` with positive dimensions `q`, and ANY finite same-dimension sum decomposition
   `monomialTensor k S q = sumSameDims D` with each summand `D i` assigned to a subtree path
   `assign i : SubtreePath T`:
   $$1 \le \sum_{i : \iota} \frac{(\mathrm{flattenMatrix}\ (\mathrm{cutOfPath}\ (\mathrm{assign}\ i))\ (D\ i)).\mathrm{rank}}{\mathrm{cutRank}\ S\ q\ (\mathrm{assign}\ i).\mathrm{target}.\mathrm{leaves}}.$$
-/

open scoped BigOperators TensorProduct
open HyperbolicTensorSpectrum.SiteTensor
open HyperbolicTensorSpectrum.QuotTree

namespace HyperbolicTensorSpectrum

namespace LaminarDecomposition

section MatrixRankFactorization

variable {k : Type*} [Field k]

/-- Elementary exact rank factorization over any field `k`:
every matrix `M : Matrix R C k` is a sum of `M.rank` outer products! -/
theorem matrix_rank_factorization {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (M : Matrix R C k) :
    ∃ (u : Fin M.rank → R → k) (v : Fin M.rank → C → k),
      ∀ r c, M r c = ∑ s : Fin M.rank, u s r * v s c := by
  let b := Module.finBasis k (LinearMap.range M.mulVecLin)
  let e : Fin (Module.finrank k (LinearMap.range M.mulVecLin)) ≃ Fin M.rank := Equiv.refl _
  refine ⟨fun s r => (b (e.symm s)).val r,
          fun s c => (b.repr ⟨M.mulVecLin (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩) (e.symm s),
          fun r c => ?_⟩
  have hcol : M.mulVecLin (Pi.single c 1) r = M r c := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  rw [← hcol]
  have hsum := b.sum_repr ⟨M.mulVecLin (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩
  have hval := congrFun (congrArg Subtype.val hsum) r
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact mul_comm _ _

end MatrixRankFactorization

section SubtreePaths

variable {J : Type*}

/-- A concrete path from the root of a binary laminar tree `T : LamTree J` to one of its subtrees. -/
inductive SubtreePath : LamTree J → Type _
  | here {t : LamTree J} : SubtreePath t
  | left {l r : LamTree J} (p : SubtreePath l) : SubtreePath (.node l r)
  | right {l r : LamTree J} (p : SubtreePath r) : SubtreePath (.node l r)
  deriving DecidableEq

/-- The target subtree reached by path `p`. -/
def SubtreePath.target : {t : LamTree J} → SubtreePath t → LamTree J
  | t, .here => t
  | _, .left p => p.target
  | _, .right p => p.target

theorem SubtreePath.target_leaves_subset [DecidableEq J] :
    ∀ {t : LamTree J} (p : SubtreePath t), p.target.leaves ⊆ t.leaves
  | _, .here => Finset.Subset.refl _
  | _, .left p => Finset.Subset.trans p.target_leaves_subset Finset.subset_union_left
  | _, .right p => Finset.Subset.trans p.target_leaves_subset Finset.subset_union_right

theorem SubtreePath.target_isValid [DecidableEq J] :
    ∀ {t : LamTree J} (p : SubtreePath t), t.IsValid → p.target.IsValid
  | _, .here, h => h
  | _, .left p, h => p.target_isValid h.1
  | _, .right p, h => p.target_isValid h.2.1

/-- Boolean cut indicator of the subtree reached by path `p`: `true` on `p.target.leaves`. -/
def SubtreePath.cut [DecidableEq J] {t : LamTree J} (p : SubtreePath t) : J → Bool :=
  fun j => decide (j ∈ p.target.leaves)

end SubtreePaths

section SubspaceTrees

universe u v

/-- Every raw tree tensor space `rawSpace k S q t` is finite-dimensional over `k`. -/
instance rawSpace_finiteDimensional {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
    {H : ℕ} {S : Fin H → Finset J} {q : Fin H → ℕ} (t : LamTree J) :
    FiniteDimensional k (rawSpace k S q t) := by
  induction t with
  | leaf _ => change FiniteDimensional k (LeafIdx S q _ → k); infer_instance
  | node l r ihl ihr =>
      exact Module.Finite.of_basis
        ((Module.finBasis k (rawSpace k S q l)).tensorProduct (Module.finBasis k (rawSpace k S q r)))

variable (k : Type u) [Field k] {J : Type v} [Fintype J] [DecidableEq J] {H : ℕ}
  (S : Fin H → Finset J) (q : Fin H → ℕ)

/-- Safe transport of a subspace across an equality of subtrees `t₁ = t₂`. -/
def castSub {t₁ t₂ : LamTree J} (h : t₁ = t₂) (U : Submodule k (rawSpace k S q t₁)) :
    Submodule k (rawSpace k S q t₂) :=
  h ▸ U

theorem finrank_castSub {t₁ t₂ : LamTree J} (h : t₁ = t₂) (U : Submodule k (rawSpace k S q t₁)) :
    Module.finrank k (castSub k S q h U) = Module.finrank k U := by
  subst h; rfl

theorem castSub_rfl {t : LamTree J} (U : Submodule k (rawSpace k S q t)) :
    castSub k S q rfl U = U := rfl

theorem castSub_trans {t₁ t₂ t₃ : LamTree J} (h1 : t₁ = t₂) (h2 : t₂ = t₃)
    (U : Submodule k (rawSpace k S q t₁)) :
    castSub k S q h2 (castSub k S q h1 U) = castSub k S q (h1.trans h2) U := by
  subst h1; subst h2; rfl

/-- A family of raw subspaces `U_u ≤ rawSpace k S q u` attached to every subtree `u` of `t`. -/
inductive SubspaceTree : LamTree J → Type _
  | leaf {j : J} (U : Submodule k (rawSpace k S q (.leaf j))) : SubspaceTree (.leaf j)
  | node {l r : LamTree J} (sl : SubspaceTree l) (sr : SubspaceTree r)
      (U : Submodule k (rawSpace k S q (.node l r))) : SubspaceTree (.node l r)

/-- Extract the subspace at path `p` inside a `SubspaceTree`. -/
def SubspaceTree.atPath {k : Type u} [Field k] {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
    {S : Fin H → Finset J} {q : Fin H → ℕ} :
    {t : LamTree J} → SubspaceTree k S q t → (p : SubtreePath t) →
    Submodule k (rawSpace k S q p.target)
  | .leaf _, .leaf U, .here => U
  | .node _ _, .node _ _ U, .here => U
  | .node _ _, .node sl _ _, .left p => sl.atPath p
  | .node _ _, .node _ sr _, .right p => sr.atPath p

/-- Construct a bottom-up `QuotTree k S q t` from a `SubspaceTree k S q t` by pushing each node's
subspace `U` forward via **descendant maps on that node's legs alone**:
`K_{l,r} = Submodule.map (evalMap ql ⊗ evalMap qr) U`! -/
noncomputable def buildQuotTree : {t : LamTree J} → SubspaceTree k S q t → QuotTree k S q t
  | .leaf _, .leaf U => U
  | .node _ _, .node sl sr U =>
      let ql := buildQuotTree sl
      let qr := buildQuotTree sr
      ⟨ql, qr, Submodule.map (TensorProduct.map (evalMap k S q ql) (evalMap k S q qr)) U⟩

/-- Sum of `finrank (U_u) / cutRank u` over all subtrees of a `SubspaceTree`. -/
noncomputable def subspaceBudgetSum : {t : LamTree J} → SubspaceTree k S q t → ℝ
  | .leaf j, .leaf U => (Module.finrank k U : ℝ) / (cutRank S q {j} : ℝ)
  | .node l r, .node sl sr U =>
      subspaceBudgetSum sl + subspaceBudgetSum sr +
      (Module.finrank k U : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ)

/-- Pushing subspaces forward through quotient maps never increases their dimension, so
`budgetSum (buildQuotTree st) ≤ subspaceBudgetSum st`! -/
theorem budgetSum_buildQuotTree_le (hq : ∀ α, 0 < q α) :
    ∀ {t : LamTree J} (st : SubspaceTree k S q t),
      budgetSum k S q (buildQuotTree k S q st) ≤ subspaceBudgetSum k S q st := by
  intro t st
  induction st with
  | @leaf j U =>
    exact le_rfl
  | @node l r sl sr U ihl ihr =>
    have hfinRaw : FiniteDimensional k (rawSpace k S q (.node l r)) :=
      rawSpace_finiteDimensional (k := k) (S := S) (q := q) (.node l r)
    have hfinU : Module.Finite k ↥U :=
      @FiniteDimensional.finiteDimensional_submodule k _ _ _ _ hfinRaw U
    have hmap : Module.finrank k
        (Submodule.map (TensorProduct.map (evalMap k S q (buildQuotTree k S q sl))
                                          (evalMap k S q (buildQuotTree k S q sr))) U) ≤
        Module.finrank k U :=
      @Submodule.finrank_map_le k _ _ _ _ _ _ _ _ _ U hfinU
    have hcr_pos : (0 : ℝ) < (cutRank S q (l.leaves ∪ r.leaves) : ℝ) := by
      exact_mod_cast cutRank_pos S q hq (l.leaves ∪ r.leaves)
    have hdiv :
        (Module.finrank k
          (Submodule.map (TensorProduct.map (evalMap k S q (buildQuotTree k S q sl))
                                            (evalMap k S q (buildQuotTree k S q sr))) U) : ℝ) /
          (cutRank S q (l.leaves ∪ r.leaves) : ℝ) ≤
        (Module.finrank k U : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmap) (le_of_lt hcr_pos)
    change budgetSum k S q (buildQuotTree k S q sl) + budgetSum k S q (buildQuotTree k S q sr) +
      (Module.finrank k
        (Submodule.map (TensorProduct.map (evalMap k S q (buildQuotTree k S q sl))
                                          (evalMap k S q (buildQuotTree k S q sr))) U) : ℝ) /
        (cutRank S q (l.leaves ∪ r.leaves) : ℝ) ≤
      subspaceBudgetSum k S q sl + subspaceBudgetSum k S q sr +
      (Module.finrank k U : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ)
    linarith

/-- Any vector in the root subspace of `st` is killed by `evalMap (buildQuotTree st)`. -/
theorem evalMap_buildQuotTree_eq_zero_of_mem_root :
    ∀ {t : LamTree J} (st : SubspaceTree k S q t) {v : rawSpace k S q t},
      v ∈ st.atPath .here →
      evalMap k S q (buildQuotTree k S q st) v = 0 := by
  intro t st v hv
  cases st with
  | leaf U =>
    exact (Submodule.Quotient.mk_eq_zero U).mpr hv
  | node sl sr U =>
    change (Submodule.map (TensorProduct.map (evalMap k S q (buildQuotTree k S q sl))
                                             (evalMap k S q (buildQuotTree k S q sr))) U).mkQ
      (TensorProduct.map (evalMap k S q (buildQuotTree k S q sl))
                         (evalMap k S q (buildQuotTree k S q sr)) v) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem hv)

/-- Construct a `SubspaceTree` from a function giving a subspace at every `SubtreePath t`. -/
def SubspaceTree.ofPathFn :
    {t : LamTree J} → ((p : SubtreePath t) → Submodule k (rawSpace k S q p.target)) →
      SubspaceTree k S q t
  | .leaf _, f => .leaf (f .here)
  | .node _ _, f =>
      .node (SubspaceTree.ofPathFn (fun p => f (.left p)))
            (SubspaceTree.ofPathFn (fun p => f (.right p)))
            (f .here)

theorem SubspaceTree.atPath_ofPathFn :
    ∀ {t : LamTree J} (f : (p : SubtreePath t) → Submodule k (rawSpace k S q p.target))
      (p : SubtreePath t),
      (SubspaceTree.ofPathFn k S q f).atPath p = f p
  | .leaf _, _, .here => rfl
  | .node _ _, _, .here => rfl
  | .node _ _, f, .left p => SubspaceTree.atPath_ofPathFn (fun p' => f (.left p')) p
  | .node _ _, f, .right p => SubspaceTree.atPath_ofPathFn (fun p' => f (.right p')) p

/-- Build a `SubspaceTree` by summing (`⨆`) subspaces from a finite family of path-indexed items. -/
noncomputable def SubspaceTree.ofIndexed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : LamTree J} (assign : ι → SubtreePath t)
    (sub : ∀ i : ι, Submodule k (rawSpace k S q (assign i).target)) :
    SubspaceTree k S q t :=
  SubspaceTree.ofPathFn k S q fun p =>
    ⨆ (i : ι) (h : assign i = p), castSub k S q (congrArg SubtreePath.target h) (sub i)

/-- Subadditivity of `finrank` for a finite supremum of submodules over a finset. -/
theorem finrank_biSup_le_sum {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ι : Type*} (s : Finset ι) (U : ι → Submodule k V) :
    Module.finrank k (↥(⨆ i ∈ s, U i)) ≤ ∑ i ∈ s, Module.finrank k (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ s, U i)
    omega

/-- Exact budget sum bound for `SubspaceTree.ofIndexed`:
`subspaceBudgetSum (ofIndexed assign sub) ≤ ∑ i, finrank (sub i) / cutRank (assign i).target`! -/
theorem subspaceBudgetSum_ofIndexed_le (hq : ∀ α, 0 < q α) :
    ∀ {t : LamTree J} {ι : Type*} [Fintype ι] [DecidableEq ι] (assign : ι → SubtreePath t)
      (sub : ∀ i : ι, Submodule k (rawSpace k S q (assign i).target)),
      subspaceBudgetSum k S q (SubspaceTree.ofIndexed k S q assign sub) ≤
        ∑ i : ι, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) := by
  have hfinRaw : ∀ t : LamTree J, FiniteDimensional k (rawSpace k S q t) :=
    fun t => rawSpace_finiteDimensional (k := k) (S := S) (q := q) t
  classical
  intro t
  induction t with
  | leaf j =>
    intro ι _ _ assign sub
    have hall : ∀ i : ι, assign i = .here := fun i => by cases assign i; rfl
    let W : Submodule k (rawSpace k S q (.leaf j)) :=
      ⨆ (i : ι) (h : assign i = .here), castSub k S q (congrArg SubtreePath.target h) (sub i)
    have hsup_eq : W = ⨆ i ∈ (Finset.univ : Finset ι),
        castSub k S q (congrArg SubtreePath.target (hall i)) (sub i) := by
      apply le_antisymm
      · refine iSup_le fun i => iSup_le fun h => ?_
        exact le_iSup₂_of_le i (Finset.mem_univ i) le_rfl
      · refine iSup₂_le fun i _ => ?_
        exact le_iSup_of_le i (le_iSup_of_le (hall i) le_rfl)
    have hfin : Module.finrank k W ≤ ∑ i : ι, Module.finrank k (sub i) := by
      rw [hsup_eq]
      refine le_trans (@finrank_biSup_le_sum k _ _ _ _ (hfinRaw (.leaf j)) _ Finset.univ _) ?_
      refine Finset.sum_le_sum fun i _ => le_of_eq (finrank_castSub k S q _ _)
    have hcr_pos : (0 : ℝ) < (cutRank S q {j} : ℝ) := by exact_mod_cast cutRank_pos S q hq {j}
    change (Module.finrank k W : ℝ) / (cutRank S q {j} : ℝ) ≤ _
    have hcast : (Module.finrank k W : ℝ) ≤ ∑ i : ι, (Module.finrank k (sub i) : ℝ) := by
      exact_mod_cast hfin
    calc
      (Module.finrank k W : ℝ) / (cutRank S q {j} : ℝ)
        ≤ (∑ i : ι, (Module.finrank k (sub i) : ℝ)) / (cutRank S q {j} : ℝ) :=
          div_le_div_of_nonneg_right hcast (le_of_lt hcr_pos)
      _ = ∑ i : ι, (Module.finrank k (sub i) : ℝ) / (cutRank S q {j} : ℝ) := Finset.sum_div _ _ _
      _ = ∑ i : ι, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          have ht : (assign i).target = .leaf j := congrArg SubtreePath.target (hall i)
          rw [ht]; rfl
  | node l r ihl ihr =>
    intro ι _ _ assign sub
    let sH := Finset.univ.filter fun i : ι => assign i = .here
    let sL := Finset.univ.filter fun i : ι => ∃ p, assign i = .left p
    let sR := Finset.univ.filter fun i : ι => ∃ p, assign i = .right p
    -- Left subtree bound via subtype `sL`
    have hL :
        subspaceBudgetSum k S q (SubspaceTree.ofPathFn k S q
          (fun p => ⨆ (i : ι) (h : assign i = .left p),
            castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) h) (sub i))) ≤
        ∑ i ∈ sL, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) := by
      let assignL : {i : ι // i ∈ sL} → SubtreePath l := fun x =>
        (Finset.mem_filter.mp x.property).2.choose
      have hassignL : ∀ x : {i : ι // i ∈ sL}, assign x.val = .left (assignL x) := fun x =>
        (Finset.mem_filter.mp x.property).2.choose_spec
      let subL : ∀ x : {i : ι // i ∈ sL}, Submodule k (rawSpace k S q (assignL x).target) :=
        fun x => castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) (hassignL x)) (sub x.val)
      have htree_eq :
          SubspaceTree.ofPathFn k S q
            (fun p => ⨆ (i : ι) (h : assign i = .left p),
              castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) h) (sub i)) =
          SubspaceTree.ofIndexed k S q assignL subL := by
        unfold SubspaceTree.ofIndexed
        congr 1; funext p
        apply le_antisymm
        · refine iSup_le fun i => iSup_le fun h => ?_
          have hiL : i ∈ sL := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨p, h⟩⟩
          let x : {i : ι // i ∈ sL} := ⟨i, hiL⟩
          have hp : assignL x = p := by
            have h1 := hassignL x; rw [h] at h1; cases h1; rfl
          refine le_iSup_of_le x (le_iSup_of_le hp ?_)
          exact le_of_eq (by dsimp only [subL, x]; exact (castSub_trans k S q _ _ _).symm)
        · refine iSup_le fun x => iSup_le fun hp => ?_
          have h1 : assign x.val = .left p := by rw [hassignL x, hp]
          refine le_iSup_of_le x.val (le_iSup_of_le h1 ?_)
          exact le_of_eq (by dsimp only [subL]; exact castSub_trans k S q _ _ _)
      rw [htree_eq]
      refine le_trans (ihl assignL subL) ?_
      rw [← Finset.sum_coe_sort sL]
      refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
      have ht : (assign x.val).target = (assignL x).target :=
        congrArg (fun p : SubtreePath (.node l r) => p.target) (hassignL x)
      exact congrArg₂ (· / ·)
        (by exact_mod_cast finrank_castSub k S q ht (sub x.val))
        (congrArg (fun t : LamTree J => (cutRank S q t.leaves : ℝ)) ht.symm)
    -- Right subtree bound via subtype `sR`
    have hR :
        subspaceBudgetSum k S q (SubspaceTree.ofPathFn k S q
          (fun p => ⨆ (i : ι) (h : assign i = .right p),
            castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) h) (sub i))) ≤
        ∑ i ∈ sR, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) := by
      let assignR : {i : ι // i ∈ sR} → SubtreePath r := fun x =>
        (Finset.mem_filter.mp x.property).2.choose
      have hassignR : ∀ x : {i : ι // i ∈ sR}, assign x.val = .right (assignR x) := fun x =>
        (Finset.mem_filter.mp x.property).2.choose_spec
      let subR : ∀ x : {i : ι // i ∈ sR}, Submodule k (rawSpace k S q (assignR x).target) :=
        fun x => castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) (hassignR x)) (sub x.val)
      have htree_eq :
          SubspaceTree.ofPathFn k S q
            (fun p => ⨆ (i : ι) (h : assign i = .right p),
              castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) h) (sub i)) =
          SubspaceTree.ofIndexed k S q assignR subR := by
        unfold SubspaceTree.ofIndexed
        congr 1; funext p
        apply le_antisymm
        · refine iSup_le fun i => iSup_le fun h => ?_
          have hiR : i ∈ sR := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨p, h⟩⟩
          let x : {i : ι // i ∈ sR} := ⟨i, hiR⟩
          have hp : assignR x = p := by
            have h1 := hassignR x; rw [h] at h1; cases h1; rfl
          refine le_iSup_of_le x (le_iSup_of_le hp ?_)
          exact le_of_eq (by dsimp only [subR, x]; exact (castSub_trans k S q _ _ _).symm)
        · refine iSup_le fun x => iSup_le fun hp => ?_
          have h1 : assign x.val = .right p := by rw [hassignR x, hp]
          refine le_iSup_of_le x.val (le_iSup_of_le h1 ?_)
          exact le_of_eq (by dsimp only [subR]; exact castSub_trans k S q _ _ _)
      rw [htree_eq]
      refine le_trans (ihr assignR subR) ?_
      rw [← Finset.sum_coe_sort sR]
      refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
      have ht : (assign x.val).target = (assignR x).target :=
        congrArg (fun p : SubtreePath (.node l r) => p.target) (hassignR x)
      exact congrArg₂ (· / ·)
        (by exact_mod_cast finrank_castSub k S q ht (sub x.val))
        (congrArg (fun t : LamTree J => (cutRank S q t.leaves : ℝ)) ht.symm)
    -- Root bound via `sH`
    let WH : Submodule k (rawSpace k S q (.node l r)) :=
      ⨆ (i : ι) (h : assign i = .here),
        castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) h) (sub i)
    have hH :
        (Module.finrank k WH : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ) ≤
        ∑ i ∈ sH, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) := by
      have hsup_eq : WH = ⨆ x ∈ (Finset.univ : Finset {i : ι // i ∈ sH}),
          castSub k S q (congrArg (fun p : SubtreePath (.node l r) => p.target) (Finset.mem_filter.mp x.property).2) (sub x.val) := by
        apply le_antisymm
        · refine iSup_le fun i => iSup_le fun h => ?_
          have hiH : i ∈ sH := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          exact le_iSup₂_of_le ⟨i, hiH⟩ (Finset.mem_univ _) le_rfl
        · refine iSup₂_le fun x _ => ?_
          exact le_iSup_of_le x.val (le_iSup_of_le (Finset.mem_filter.mp x.property).2 le_rfl)
      have hfin : Module.finrank k WH ≤ ∑ i ∈ sH, Module.finrank k (sub i) := by
        rw [hsup_eq]
        refine le_trans (@finrank_biSup_le_sum k _ _ _ _ (hfinRaw (.node l r)) _ Finset.univ _) ?_
        rw [← Finset.sum_coe_sort sH]
        refine Finset.sum_le_sum fun x _ => le_of_eq (finrank_castSub k S q _ _)
      have hcr_pos : (0 : ℝ) < (cutRank S q (l.leaves ∪ r.leaves) : ℝ) := by
        exact_mod_cast cutRank_pos S q hq (l.leaves ∪ r.leaves)
      have hcast : (Module.finrank k WH : ℝ) ≤ ∑ i ∈ sH, (Module.finrank k (sub i) : ℝ) := by
        exact_mod_cast hfin
      calc
        (Module.finrank k WH : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ)
          ≤ (∑ i ∈ sH, (Module.finrank k (sub i) : ℝ)) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ) :=
            div_le_div_of_nonneg_right hcast (le_of_lt hcr_pos)
        _ = ∑ i ∈ sH, (Module.finrank k (sub i) : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ) :=
            Finset.sum_div _ _ _
        _ = ∑ i ∈ sH, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            congr 2
            have ht : (assign i).target = .node l r :=
              congrArg (fun p : SubtreePath (.node l r) => p.target) (Finset.mem_filter.mp hi).2
            rw [ht]; rfl
    -- Combine disjoint partition `univ = (sL ∪ sR) ∪ sH`!
    have hdisjLR : Disjoint sL sR := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨p1, hp1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨p2, hp2⟩
      rw [hp1] at hp2; cases hp2
    have hdisjLRH : Disjoint (sL ∪ sR) sH := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hh := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hl | hr
      · rcases (Finset.mem_filter.mp hl).2 with ⟨p, hp⟩; rw [hh] at hp; cases hp
      · rcases (Finset.mem_filter.mp hr).2 with ⟨p, hp⟩; rw [hh] at hp; cases hp
    have hunion : (sL ∪ sR) ∪ sH = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sL, sR, sH]
      cases assign i with
      | here => exact Or.inr rfl
      | left p => exact Or.inl (Or.inl ⟨p, rfl⟩)
      | right p => exact Or.inl (Or.inr ⟨p, rfl⟩)
    have hsplit :
        (∑ i : ι, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ)) =
        (∑ i ∈ sL, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ)) +
        (∑ i ∈ sR, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ)) +
        (∑ i ∈ sH, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ)) := by
      rw [← Finset.sum_union hdisjLR, ← Finset.sum_union hdisjLRH, hunion]
    rw [hsplit]
    change subspaceBudgetSum k S q _ + subspaceBudgetSum k S q _ +
      (Module.finrank k WH : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ) ≤ _
    exact add_le_add (add_le_add hL hR) hH

end SubspaceTrees

section SiteTensorBridge

universe u v

variable (k : Type u) [Field k] {J : Type v} [Fintype J] [DecidableEq J] {H : ℕ}
  (S : Fin H → Finset J) (q : Fin H → ℕ)

/-- Site-index tuple restricted to the leaves of subtree `t`. -/
abbrev TreeIdx (t : LamTree J) : Type _ :=
  ∀ j : {j : J // j ∈ t.leaves}, LeafIdx S q j.val

/-- Canonical linear equivalence identifying coefficient arrays `(TreeIdx S q t → k)` with the
iterated tensor product `rawSpace k S q t`! -/
noncomputable def treeArrEquiv :
    {t : LamTree J} → t.IsValid → ((TreeIdx S q t → k) ≃ₗ[k] rawSpace k S q t)
  | .leaf j, _ =>
      let eIdx : TreeIdx S q (.leaf j) ≃ LeafIdx S q j :=
        { toFun := fun f => f ⟨j, Finset.mem_singleton_self j⟩
          invFun := fun x i =>
            cast (congrArg (LeafIdx S q) (Finset.mem_singleton.mp i.property).symm) x
          left_inv := fun f => by
            funext ⟨i, hi⟩
            have hij : i = j := Finset.mem_singleton.mp hi
            subst hij; rfl
          right_inv := fun _ => rfl }
      LinearEquiv.funCongrLeft k k eIdx.symm
  | .node l r, hval =>
      let eL := treeArrEquiv hval.1
      let eR := treeArrEquiv hval.2.1
      let eIdx : TreeIdx S q (.node l r) ≃ TreeIdx S q l × TreeIdx S q r :=
        { toFun := fun f =>
            (fun j => f ⟨j.val, Finset.mem_union_left _ j.property⟩,
             fun j => f ⟨j.val, Finset.mem_union_right _ j.property⟩)
          invFun := fun p j =>
            if hl : j.val ∈ l.leaves then p.1 ⟨j.val, hl⟩
            else p.2 ⟨j.val, (Finset.mem_union.mp j.property).resolve_left hl⟩
          left_inv := fun f => by
            funext ⟨j, hj⟩
            by_cases hl : j ∈ l.leaves
            · simp [hl]
            · simp [hl]
          right_inv := fun ⟨fl, fr⟩ => by
            apply Prod.ext
            · funext ⟨j, hj⟩; simp [hj]
            · funext ⟨j, hj⟩
              have hnl : j ∉ l.leaves := Finset.disjoint_right.mp hval.2.2 hj
              simp [hnl] }
      let eProd : (TreeIdx S q (.node l r) → k) ≃ₗ[k]
          (TreeIdx S q l → k) ⊗[k] (TreeIdx S q r → k) :=
        (LinearEquiv.funCongrLeft k k eIdx.symm).trans
          ((Pi.basisFun k (TreeIdx S q l × TreeIdx S q r)).equiv
            ((Pi.basisFun k (TreeIdx S q l)).tensorProduct (Pi.basisFun k (TreeIdx S q r)))
            (Equiv.refl _))
      eProd.trans (TensorProduct.congr eL eR)

/-- `treeArrEquiv` maps a product function `fun idx => f (idx|_l) * g (idx|_r)` to
`treeArrEquiv hl f ⊗ₜ treeArrEquiv hr g`! -/
theorem treeArrEquiv_node_prod {l r : LamTree J} (hval : (LamTree.node l r).IsValid)
    (f : TreeIdx S q l → k) (g : TreeIdx S q r → k) :
    treeArrEquiv k S q hval
      (fun idx =>
        f (fun j => idx ⟨j.val, Finset.mem_union_left _ j.property⟩) *
        g (fun j => idx ⟨j.val, Finset.mem_union_right _ j.property⟩)) =
    treeArrEquiv k S q hval.1 f ⊗ₜ[k] treeArrEquiv k S q hval.2.1 g := by
  classical
  -- Expand `f = ∑ a, f a • Pi.single a 1` and `g = ∑ b, g b • Pi.single b 1`!
  have hf : f = ∑ a : TreeIdx S q l, f a • Pi.single (M := fun _ : TreeIdx S q l => k) a (1 : k) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hg : g = ∑ b : TreeIdx S q r, g b • Pi.single (M := fun _ : TreeIdx S q r => k) b (1 : k) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  -- Even simpler: prove on single basis functions `Pi.single a 1 * Pi.single b 1`, then sum!
  have hfn :
      (fun idx : TreeIdx S q (.node l r) =>
        f (fun j => idx ⟨j.val, Finset.mem_union_left _ j.property⟩) *
        g (fun j => idx ⟨j.val, Finset.mem_union_right _ j.property⟩)) =
      ∑ a : TreeIdx S q l, ∑ b : TreeIdx S q r,
        (f a * g b) •
          (fun idx : TreeIdx S q (.node l r) =>
            (Pi.single (M := fun _ : TreeIdx S q l => k) a (1 : k) (fun j => idx ⟨j.val, Finset.mem_union_left _ j.property⟩)) *
            (Pi.single (M := fun _ : TreeIdx S q r => k) b (1 : k) (fun j => idx ⟨j.val, Finset.mem_union_right _ j.property⟩))) := by
    ext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    symm
    rw [Finset.sum_eq_single (fun j : {j : J // j ∈ l.leaves} => idx ⟨j.val, Finset.mem_union_left _ j.property⟩)]
    · rw [Finset.sum_eq_single (fun j : {j : J // j ∈ r.leaves} => idx ⟨j.val, Finset.mem_union_right _ j.property⟩)]
      · simp
      · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Pi.single_apply, Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfn, map_sum]
  conv_rhs => rw [hf, hg, map_sum, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, map_smul, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    smul_smul, mul_comm (g b)]
  congr 1
  -- Reduce to single basis vector `(a, b)`!
  let eIdx : TreeIdx S q (.node l r) ≃ TreeIdx S q l × TreeIdx S q r :=
    { toFun := fun f =>
        (fun j => f ⟨j.val, Finset.mem_union_left _ j.property⟩,
         fun j => f ⟨j.val, Finset.mem_union_right _ j.property⟩)
      invFun := fun p j =>
        if hl : j.val ∈ l.leaves then p.1 ⟨j.val, hl⟩
        else p.2 ⟨j.val, (Finset.mem_union.mp j.property).resolve_left hl⟩
      left_inv := fun f => by funext ⟨j, hj⟩; by_cases hl : j ∈ l.leaves <;> simp [hl]
      right_inv := fun ⟨fl, fr⟩ => by
        apply Prod.ext
        · funext ⟨j, hj⟩; simp [hj]
        · funext ⟨j, hj⟩
          have hnl : j ∉ l.leaves := Finset.disjoint_right.mp hval.2.2 hj
          simp [hnl] }
  have hsingle :
      (LinearEquiv.funCongrLeft k k eIdx.symm)
        (fun idx =>
          Pi.single (M := fun _ : TreeIdx S q l => k) a (1 : k)
            (fun j => idx ⟨j.val, Finset.mem_union_left _ j.property⟩) *
          Pi.single (M := fun _ : TreeIdx S q r => k) b (1 : k)
            (fun j => idx ⟨j.val, Finset.mem_union_right _ j.property⟩)) =
      Pi.basisFun k (TreeIdx S q l × TreeIdx S q r) (a, b) := by
    ext ⟨a', b'⟩
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.basisFun_apply,
      Pi.single_apply, Prod.mk.injEq]
    have h1 : (fun j : {j : J // j ∈ l.leaves} =>
        eIdx.symm (a', b') ⟨j.val, Finset.mem_union_left _ j.property⟩) = a' := by
      funext ⟨j, hj⟩; simp [eIdx, hj]
    have h2 : (fun j : {j : J // j ∈ r.leaves} =>
        eIdx.symm (a', b') ⟨j.val, Finset.mem_union_right _ j.property⟩) = b' := by
      funext ⟨j, hj⟩
      have hnl : j ∉ l.leaves := Finset.disjoint_right.mp hval.2.2 hj
      simp [eIdx, hnl]
    rw [h1, h2]
    by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
  change (TensorProduct.congr (treeArrEquiv k S q hval.1) (treeArrEquiv k S q hval.2.1))
      (((Pi.basisFun k (TreeIdx S q l × TreeIdx S q r)).equiv
        ((Pi.basisFun k (TreeIdx S q l)).tensorProduct (Pi.basisFun k (TreeIdx S q r)))
        (Equiv.refl _)) ((LinearEquiv.funCongrLeft k k eIdx.symm) _)) = _
  rw [hsingle, Module.Basis.equiv_apply]
  simp only [Equiv.refl_apply, Module.Basis.tensorProduct_apply, TensorProduct.congr_tmul,
    Pi.basisFun_apply]

/-- `treeArrEquiv` maps the indicator of a global assignment `z` to `rawBasis k S q t z`! -/
theorem treeArrEquiv_single_leafProj :
    ∀ {t : LamTree J} (hval : t.IsValid) (z : Assign q),
      treeArrEquiv k S q hval (Pi.single (fun j => leafProj z j.val) (1 : k)) =
      rawBasis k S q t z := by
  classical
  intro t
  induction t with
  | leaf j =>
    intro _ z
    dsimp only [treeArrEquiv, rawBasis]
    funext x
    change Pi.single (M := fun _ : TreeIdx S q (.leaf j) => k)
      (fun i : {i : J // i ∈ ({j} : Finset J)} => leafProj z i.val) (1 : k)
      (fun i : {i : J // i ∈ ({j} : Finset J)} =>
        cast (congrArg (LeafIdx S q) (Finset.mem_singleton.mp i.property).symm) x) =
      Pi.single (M := fun _ : LeafIdx S q j => k) (leafProj z j) (1 : k) x
    have hiff : (fun i : {i : J // i ∈ ({j} : Finset J)} =>
        cast (congrArg (LeafIdx S q) (Finset.mem_singleton.mp i.property).symm) x) =
        (fun i : {i : J // i ∈ ({j} : Finset J)} => leafProj z i.val) ↔ x = leafProj z j := by
      constructor
      · intro h
        have := congrFun h ⟨j, Finset.mem_singleton_self j⟩
        simpa using this
      · intro h; subst h
        funext ⟨i, hi⟩
        have hij : i = j := Finset.mem_singleton.mp hi
        subst hij; rfl
    by_cases hx : x = leafProj z j
    · rw [hiff.mpr hx, hx]
      exact (@Pi.single_eq_same _ (fun _ => k) _ _ _ (1 : k)).trans
            (@Pi.single_eq_same _ (fun _ => k) _ _ _ (1 : k)).symm
    · exact (@Pi.single_eq_of_ne _ (fun _ => k) _ _ _ _ (fun h => hx (hiff.mp h)) (1 : k)).trans
            (@Pi.single_eq_of_ne _ (fun _ => k) _ _ _ _ hx (1 : k)).symm
  | node l r ihl ihr =>
    intro hval z
    have heq :
        (Pi.single (M := fun _ : TreeIdx S q (.node l r) => k)
          (fun j : {j : J // j ∈ (LamTree.node l r).leaves} => leafProj z j.val) (1 : k)) =
        (fun idx : TreeIdx S q (.node l r) =>
          Pi.single (M := fun _ : TreeIdx S q l => k)
            (fun j : {j : J // j ∈ l.leaves} => leafProj z j.val) (1 : k)
            (fun j => idx ⟨j.val, Finset.mem_union_left _ j.property⟩) *
          Pi.single (M := fun _ : TreeIdx S q r => k)
            (fun j : {j : J // j ∈ r.leaves} => leafProj z j.val) (1 : k)
            (fun j => idx ⟨j.val, Finset.mem_union_right _ j.property⟩)) := by
      ext idx
      simp only [Pi.single_apply]
      have hiff :
          idx = (fun j : {j : J // j ∈ (LamTree.node l r).leaves} => leafProj z j.val) ↔
          (fun j : {j : J // j ∈ l.leaves} => idx ⟨j.val, Finset.mem_union_left _ j.property⟩) =
            (fun j : {j : J // j ∈ l.leaves} => leafProj z j.val) ∧
          (fun j : {j : J // j ∈ r.leaves} => idx ⟨j.val, Finset.mem_union_right _ j.property⟩) =
            (fun j : {j : J // j ∈ r.leaves} => leafProj z j.val) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩; funext ⟨j, hj⟩
          rcases Finset.mem_union.mp hj with hjl | hjr
          · exact congrFun h1 ⟨j, hjl⟩
          · exact congrFun h2 ⟨j, hjr⟩
      by_cases h : idx = fun j : {j : J // j ∈ (LamTree.node l r).leaves} => leafProj z j.val
      · rw [if_pos h, if_pos (hiff.mp h).1, if_pos (hiff.mp h).2, mul_one]
      · rw [if_neg h]
        by_cases h1 : (fun j : {j : J // j ∈ l.leaves} => idx ⟨j.val, Finset.mem_union_left _ j.property⟩) =
            (fun j : {j : J // j ∈ l.leaves} => leafProj z j.val)
        · have h2 : (fun j : {j : J // j ∈ r.leaves} => idx ⟨j.val, Finset.mem_union_right _ j.property⟩) ≠
              (fun j : {j : J // j ∈ r.leaves} => leafProj z j.val) := fun h2 => h (hiff.mpr ⟨h1, h2⟩)
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    rw [heq, treeArrEquiv_node_prod, ihl hval.1 z, ihr hval.2.1 z]
    rfl

/-- **Key Path-Killing Lemma**:
If `D : TreeIdx S q t → k` factors across path `p : SubtreePath t` as
`D idx = u (idx|_{p.target}) * w (idx|_{t \ p.target})` where `treeArrEquiv p_val u ∈ st.atPath p`,
then `evalMap (buildQuotTree st) (treeArrEquiv hval D) = 0`! -/
theorem evalMap_buildQuotTree_kills_path_factor :
    ∀ {t : LamTree J} (hval : t.IsValid) (st : SubspaceTree k S q t) (p : SubtreePath t)
      (u : TreeIdx S q p.target → k)
      (w : (∀ j : {j : J // j ∈ t.leaves \ p.target.leaves}, LeafIdx S q j.val) → k),
      treeArrEquiv k S q (p.target_isValid hval) u ∈ st.atPath p →
      evalMap k S q (buildQuotTree k S q st)
        (treeArrEquiv k S q hval fun idx =>
          u (fun j => idx ⟨j.val, p.target_leaves_subset j.property⟩) *
          w (fun j => idx ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)) = 0 := by
  classical
  intro t
  induction t with
  | leaf j =>
    intro hval st p u w hu
    cases st with | leaf U =>
    cases p
    let c : k := w (fun x => absurd (Finset.mem_sdiff.mp x.property).1 (Finset.mem_sdiff.mp x.property).2)
    have hD : (fun idx : TreeIdx S q (.leaf j) =>
        u (fun x => idx ⟨x.val, Finset.Subset.refl _ x.property⟩) *
        w (fun x => idx ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)) = c • u := by
      funext idx
      change u idx * w _ = c * u idx
      rw [mul_comm]
      congr 1; apply congrArg w; funext ⟨x, hx⟩
      exfalso; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx).1
    have hsm : treeArrEquiv k S q hval (c • u) = c • treeArrEquiv k S q hval u :=
      (treeArrEquiv k S q hval).map_smul c u
    rw [hD, hsm, (evalMap k S q (buildQuotTree k S q (.leaf U))).map_smul]
    exact smul_eq_zero.mpr (Or.inr (evalMap_buildQuotTree_eq_zero_of_mem_root k S q (.leaf U) hu))
  | node l r ihl ihr =>
    intro hval st p u w hu
    cases st with | node sl sr U =>
    cases p with
    | here =>
      let c : k := w (fun x => absurd (Finset.mem_sdiff.mp x.property).1 (Finset.mem_sdiff.mp x.property).2)
      have hD : (fun idx : TreeIdx S q (.node l r) =>
          u (fun x => idx ⟨x.val, Finset.Subset.refl _ x.property⟩) *
          w (fun x => idx ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)) = c • u := by
        funext idx
        change u idx * w _ = c * u idx
        rw [mul_comm]
        congr 1; apply congrArg w; funext ⟨x, hx⟩
        exfalso; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx).1
      have hsm : treeArrEquiv k S q hval (c • u) = c • treeArrEquiv k S q hval u :=
        (treeArrEquiv k S q hval).map_smul c u
      rw [hD, hsm, (evalMap k S q (buildQuotTree k S q (.node sl sr U))).map_smul]
      exact smul_eq_zero.mpr (Or.inr (evalMap_buildQuotTree_eq_zero_of_mem_root k S q (.node sl sr U) hu))
    | left p' =>
      -- Expand `w` as a sum over `r`-indices so `D` becomes a sum of `D_L(idx_l) * g(idx_r)`!
      let eComp : (∀ j : {j : J // j ∈ (l.leaves ∪ r.leaves) \ p'.target.leaves}, LeafIdx S q j.val) ≃
          (∀ j : {j : J // j ∈ l.leaves \ p'.target.leaves}, LeafIdx S q j.val) × TreeIdx S q r :=
        { toFun := fun f =>
            (fun j => f ⟨j.val, Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp j.property).1,
                 (Finset.mem_sdiff.mp j.property).2⟩⟩,
             fun j => f ⟨j.val, Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_right _ j.property,
                 fun hp => Finset.disjoint_right.mp hval.2.2 j.property (p'.target_leaves_subset hp)⟩⟩)
          invFun := fun pair j =>
            if hl : j.val ∈ l.leaves then
              pair.1 ⟨j.val, Finset.mem_sdiff.mpr ⟨hl, (Finset.mem_sdiff.mp j.property).2⟩⟩
            else
              pair.2 ⟨j.val, (Finset.mem_union.mp (Finset.mem_sdiff.mp j.property).1).resolve_left hl⟩
          left_inv := fun f => by
            funext ⟨j, hj⟩
            by_cases hl : j ∈ l.leaves <;> simp [hl]
          right_inv := fun ⟨fl, fr⟩ => by
            apply Prod.ext
            · funext ⟨j, hj⟩; simp [(Finset.mem_sdiff.mp hj).1]
            · funext ⟨j, hj⟩
              have hnl : j ∉ l.leaves := Finset.disjoint_right.mp hval.2.2 hj
              simp [hnl] }
      have hdecomp :
          (fun idx : TreeIdx S q (.node l r) =>
            u (fun j => idx ⟨j.val, Finset.Subset.trans p'.target_leaves_subset Finset.subset_union_left j.property⟩) *
            w (fun j => idx ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)) =
          ∑ b : TreeIdx S q r,
            (fun idx : TreeIdx S q (.node l r) =>
              (u (fun j => idx ⟨j.val, Finset.Subset.trans p'.target_leaves_subset Finset.subset_union_left j.property⟩) *
               w (eComp.symm (fun j => idx ⟨j.val, Finset.mem_union_left _ (Finset.mem_sdiff.mp j.property).1⟩, b))) *
              Pi.single (M := fun _ => k) b (1 : k) (fun j => idx ⟨j.val, Finset.mem_union_right _ j.property⟩)) := by
        ext idx
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single (fun j : {j : J // j ∈ r.leaves} => idx ⟨j.val, Finset.mem_union_right _ j.property⟩)]
        · simp only [Pi.single_eq_same, mul_one]
          congr 1; apply congrArg w
          funext ⟨j, hj⟩
          dsimp only [eComp, Equiv.coe_fn_symm_mk]
          by_cases hl : j ∈ l.leaves <;> simp [hl]
        · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp, map_sum, map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [treeArrEquiv_node_prod k S q hval
        (fun idxL => u (fun j => idxL ⟨j.val, p'.target_leaves_subset j.property⟩) *
                     w (eComp.symm (fun j => idxL ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩, b)))
        (Pi.single (M := fun _ => k) b (1 : k))]
      have hkillL := ihl hval.1 sl p' u (fun idxLC => w (eComp.symm (idxLC, b))) hu
      have hkillL' : evalMap k S q (buildQuotTree k S q sl)
          (treeArrEquiv k S q hval.1 fun idxL =>
            u (fun j => idxL ⟨j.val, p'.target_leaves_subset j.property⟩) *
            w (eComp.symm (fun j => idxL ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩, b))) = 0 := hkillL
      change (nodeKer k S q (buildQuotTree k S q (.node sl sr U))).mkQ
        (TensorProduct.map (evalMap k S q (buildQuotTree k S q sl))
                           (evalMap k S q (buildQuotTree k S q sr))
          (treeArrEquiv k S q hval.1 _ ⊗ₜ[k] treeArrEquiv k S q hval.2.1 _)) = 0
      rw [TensorProduct.map_tmul, hkillL', TensorProduct.zero_tmul]
      exact map_zero _
    | right p' =>
      let eComp : (∀ j : {j : J // j ∈ (l.leaves ∪ r.leaves) \ p'.target.leaves}, LeafIdx S q j.val) ≃
          TreeIdx S q l × (∀ j : {j : J // j ∈ r.leaves \ p'.target.leaves}, LeafIdx S q j.val) :=
        { toFun := fun f =>
            (fun j => f ⟨j.val, Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ j.property,
                 fun hp => Finset.disjoint_left.mp hval.2.2 j.property (p'.target_leaves_subset hp)⟩⟩,
             fun j => f ⟨j.val, Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp j.property).1,
                 (Finset.mem_sdiff.mp j.property).2⟩⟩)
          invFun := fun pair j =>
            if hl : j.val ∈ l.leaves then pair.1 ⟨j.val, hl⟩
            else
              pair.2 ⟨j.val, Finset.mem_sdiff.mpr
                ⟨(Finset.mem_union.mp (Finset.mem_sdiff.mp j.property).1).resolve_left hl,
                 (Finset.mem_sdiff.mp j.property).2⟩⟩
          left_inv := fun f => by
            funext ⟨j, hj⟩
            by_cases hl : j ∈ l.leaves <;> simp [hl]
          right_inv := fun ⟨fl, fr⟩ => by
            apply Prod.ext
            · funext ⟨j, hj⟩; simp [hj]
            · funext ⟨j, hj⟩
              have hnl : j ∉ l.leaves := Finset.disjoint_right.mp hval.2.2 (Finset.mem_sdiff.mp hj).1
              simp [hnl] }
      have hdecomp :
          (fun idx : TreeIdx S q (.node l r) =>
            u (fun j => idx ⟨j.val, Finset.Subset.trans p'.target_leaves_subset Finset.subset_union_right j.property⟩) *
            w (fun j => idx ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)) =
          ∑ a : TreeIdx S q l,
            (fun idx : TreeIdx S q (.node l r) =>
              Pi.single (M := fun _ => k) a (1 : k) (fun j => idx ⟨j.val, Finset.mem_union_left _ j.property⟩) *
              (u (fun j => idx ⟨j.val, Finset.Subset.trans p'.target_leaves_subset Finset.subset_union_right j.property⟩) *
               w (eComp.symm (a, fun j => idx ⟨j.val, Finset.mem_union_right _ (Finset.mem_sdiff.mp j.property).1⟩)))) := by
        ext idx
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single (fun j : {j : J // j ∈ l.leaves} => idx ⟨j.val, Finset.mem_union_left _ j.property⟩)]
        · simp only [Pi.single_eq_same, one_mul]
          congr 1; apply congrArg w
          funext ⟨j, hj⟩
          dsimp only [eComp, Equiv.coe_fn_symm_mk]
          by_cases hl : j ∈ l.leaves <;> simp [hl]
        · intro a _ ha; simp [Pi.single_apply, Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp, map_sum, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [treeArrEquiv_node_prod k S q hval
        (Pi.single (M := fun _ => k) a (1 : k))
        (fun idxR => u (fun j => idxR ⟨j.val, p'.target_leaves_subset j.property⟩) *
                     w (eComp.symm (a, fun j => idxR ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)))]
      have hkillR := ihr hval.2.1 sr p' u (fun idxRC => w (eComp.symm (a, idxRC))) hu
      have hkillR' : evalMap k S q (buildQuotTree k S q sr)
          (treeArrEquiv k S q hval.2.1 fun idxR =>
            u (fun j => idxR ⟨j.val, p'.target_leaves_subset j.property⟩) *
            w (eComp.symm (a, fun j => idxR ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩))) = 0 := hkillR
      change (nodeKer k S q (buildQuotTree k S q (.node sl sr U))).mkQ
        (TensorProduct.map (evalMap k S q (buildQuotTree k S q sl))
                           (evalMap k S q (buildQuotTree k S q sr))
          (treeArrEquiv k S q hval.1 _ ⊗ₜ[k] treeArrEquiv k S q hval.2.1 _)) = 0
      rw [TensorProduct.map_tmul, hkillR', TensorProduct.tmul_zero]
      exact map_zero _

/-- Canonical site-basis equivalence `LeafIdx S q j ≃ Fin (Fintype.card (LeafIdx S q j))`. -/
noncomputable def leafEquiv (j : J) : LeafIdx S q j ≃ Fin (Fintype.card (LeafIdx S q j)) :=
  Fintype.equivFin (LeafIdx S q j)

/-- Concrete shared-index monomial `SiteTensor k J` for hyperedges `S : Fin H → Finset J` and
dimensions `q : Fin H → ℕ`. -/
noncomputable def monomialTensor : SiteTensor k J where
  dims j := Fintype.card (LeafIdx S q j)
  coeff idx := ∑ z : Assign q, if (∀ j : J, leafEquiv S q j (leafProj z j) = idx j) then 1 else 0

/-- **HEADLINE BRIDGE THEOREM (Concrete Laminar Small-Rank Obstruction on `SiteTensor k J`)**:
Over ANY field `k`, for ANY valid covering binary laminar tree `T : LamTree J`, hyperedges
`S : Fin H → Finset J` of size `≥ 2` with positive dimensions `q : Fin H → ℕ`, and ANY finite
family of same-dimension tensors `D : ι → SiteTensor k J` summing entrywise to
`monomialTensor k S q` with each `D i` assigned to a subtree path `assign i : SubtreePath T`:
$$1 \le \sum_{i : \iota} \frac{(\mathrm{flattenMatrix}\ (\mathrm{assign}\ i).\mathrm{cut}\ (D\ i)).\mathrm{rank}}{\mathrm{cutRank}\ S\ q\ (\mathrm{assign}\ i).\mathrm{target}.\mathrm{leaves}}!$$ -/
theorem laminar_siteTensor_decomposition_obstruction
    (hcard : ∀ α : Fin H, 2 ≤ (S α).card)
    (hq : ∀ α : Fin H, 0 < q α)
    {T : LamTree J} (hval : T.IsValid) (hcover : T.leaves = Finset.univ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → SiteTensor k J)
    (hdims : ∀ i : ι, (D i).dims = (monomialTensor k S q).dims)
    (hsum : ∀ idx : ∀ j : J, Fin ((monomialTensor k S q).dims j),
      (monomialTensor k S q).coeff idx = ∑ i : ι, (D i).coeff (fun j => (hdims i ▸ idx j)))
    (assign : ι → SubtreePath T) :
    1 ≤ ∑ i : ι,
      ((flattenMatrix (assign i).cut (D i)).rank : ℝ) /
        (cutRank S q (assign i).target.leaves : ℝ) := by
  classical
  -- Step 1: Translate each `D i` into a `TreeIdx S q T → k` array `arr i` and extract its
  -- exact rank factorization across `(assign i).cut`!
  let toFin : TreeIdx S q T → (∀ j : J, Fin ((monomialTensor k S q).dims j)) :=
    fun idx j => leafEquiv S q j (idx ⟨j, hcover ▸ Finset.mem_univ j⟩)
  let arr : ι → (TreeIdx S q T → k) :=
    fun i idx => (D i).coeff (fun j => hdims i ▸ toFin idx j)
  -- For each `i`, get `u_i : Fin r_i → (TreeIdx S q (assign i).target → k)` and `w_i` factoring `arr i`!
  have hfac : ∀ i : ι,
      ∃ (u : Fin (flattenMatrix (assign i).cut (D i)).rank → TreeIdx S q (assign i).target → k)
        (w : Fin (flattenMatrix (assign i).cut (D i)).rank →
             (∀ j : {j : J // j ∈ T.leaves \ (assign i).target.leaves}, LeafIdx S q j.val) → k),
        ∀ idx : TreeIdx S q T,
          arr i idx = ∑ s : Fin (flattenMatrix (assign i).cut (D i)).rank,
            u s (fun j => idx ⟨j.val, (assign i).target_leaves_subset j.property⟩) *
            w s (fun j => idx ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩) := by
    intro i
    rcases matrix_rank_factorization (flattenMatrix (assign i).cut (D i)) with ⟨uM, vM, hM⟩
    let toLeft : TreeIdx S q (assign i).target → LeftIdx (D i) (assign i).cut :=
      fun idxL j =>
        have hj : j.val ∈ (assign i).target.leaves := of_decide_eq_true j.property
        hdims i ▸ leafEquiv S q j.val (idxL ⟨j.val, hj⟩)
    let toRight :
        (∀ j : {j : J // j ∈ T.leaves \ (assign i).target.leaves}, LeafIdx S q j.val) →
        RightIdx (D i) (assign i).cut :=
      fun idxR j =>
        have hnj : j.val ∉ (assign i).target.leaves := of_decide_eq_false j.property
        have hjT : j.val ∈ T.leaves := hcover ▸ Finset.mem_univ j.val
        hdims i ▸ leafEquiv S q j.val (idxR ⟨j.val, Finset.mem_sdiff.mpr ⟨hjT, hnj⟩⟩)
    refine ⟨fun s idxL => uM s (toLeft idxL), fun s idxR => vM s (toRight idxR), fun idx => ?_⟩
    have hidx_eq :
        (splitIdxEquiv (D i) (assign i).cut).symm
          (toLeft (fun j => idx ⟨j.val, (assign i).target_leaves_subset j.property⟩),
           toRight (fun j => idx ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)) =
        (fun j => hdims i ▸ toFin idx j) := by
      funext j
      cases hc : (assign i).cut j
      · rw [splitIdxEquiv_symm_of_false _ _ _ _ hc]
      · rw [splitIdxEquiv_symm_of_true _ _ _ _ hc]
    have h1 := hM
      (toLeft (fun j => idx ⟨j.val, (assign i).target_leaves_subset j.property⟩))
      (toRight (fun j => idx ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩))
    simpa only [flattenMatrix, hidx_eq, arr] using h1
  choose uFac wFac hFac_eq using hfac
  -- Step 2: Define the subspace `sub i ≤ rawSpace (assign i).target` spanned by `treeArrEquiv (uFac i s)`!
  let sub : ∀ i : ι, Submodule k (rawSpace k S q (assign i).target) :=
    fun i => Submodule.span k (Set.range fun s =>
      treeArrEquiv k S q ((assign i).target_isValid hval) (uFac i s))
  have hsub_dim : ∀ i : ι, Module.finrank k (sub i) ≤ (flattenMatrix (assign i).cut (D i)).rank := by
    intro i
    calc
      Module.finrank k (sub i)
        ≤ (Set.range fun s =>
            treeArrEquiv k S q ((assign i).target_isValid hval) (uFac i s)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ (Finset.univ : Finset (Fin (flattenMatrix (assign i).cut (D i)).rank)).card := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = (flattenMatrix (assign i).cut (D i)).rank := by simp
  -- Step 3: Build the `SubspaceTree` and bottom-up `QuotTree`!
  let st : SubspaceTree k S q T := SubspaceTree.ofIndexed k S q assign sub
  let qt : QuotTree k S q T := buildQuotTree k S q st
  -- Step 4: Show `evalMap qt (treeArrEquiv hval (arr i)) = 0` for EVERY `i : ι`!
  have hkill_i : ∀ i : ι, evalMap k S q qt (treeArrEquiv k S q hval (arr i)) = 0 := by
    intro i
    have harr_eq : arr i = ∑ s : Fin (flattenMatrix (assign i).cut (D i)).rank,
        (fun idx : TreeIdx S q T =>
          uFac i s (fun j => idx ⟨j.val, (assign i).target_leaves_subset j.property⟩) *
          wFac i s (fun j => idx ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)) := by
      ext idx; simp [Finset.sum_apply, hFac_eq i idx]
    rw [harr_eq, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    refine evalMap_buildQuotTree_kills_path_factor k S q hval st (assign i) (uFac i s) (wFac i s) ?_
    have hat : st.atPath (assign i) =
        ⨆ (i' : ι) (h : assign i' = assign i),
          castSub k S q (congrArg SubtreePath.target h) (sub i') := by
      dsimp only [st, SubspaceTree.ofIndexed]
      exact SubspaceTree.atPath_ofPathFn k S q _ (assign i)
    rw [hat]
    have hmem_sub : treeArrEquiv k S q ((assign i).target_isValid hval) (uFac i s) ∈ sub i :=
      Submodule.subset_span ⟨s, rfl⟩
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem rfl hmem_sub)
  -- Step 5: Show `∑ z, rawBasis T z = treeArrEquiv hval (∑ i, arr i)`, hence `evalMap qt` kills `M`!
  have hM_arr :
      (fun idx : TreeIdx S q T => (monomialTensor k S q).coeff (toFin idx)) =
      ∑ z : Assign q, Pi.single (M := fun _ => k) (fun j : {j : J // j ∈ T.leaves} => leafProj z j.val) (1 : k) := by
    ext idx
    simp only [monomialTensor, Finset.sum_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hiff :
        (∀ j : J, leafEquiv S q j (leafProj z j) = toFin idx j) ↔
        idx = (fun j : {j : J // j ∈ T.leaves} => leafProj z j.val) := by
      constructor
      · intro h
        funext ⟨j, hj⟩
        have h1 := (leafEquiv S q j).injective (h j)
        exact h1.symm
      · intro h j
        have := congrFun h ⟨j, hcover ▸ Finset.mem_univ j⟩
        dsimp only [toFin]
        rw [this]
    by_cases h : idx = (fun j : {j : J // j ∈ T.leaves} => leafProj z j.val)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have hM_sum :
      (fun idx : TreeIdx S q T => (monomialTensor k S q).coeff (toFin idx)) = ∑ i : ι, arr i := by
    ext idx
    simp only [Finset.sum_apply, arr]
    exact hsum (toFin idx)
  have hkillM : evalMap k S q qt (∑ z : Assign q, rawBasis k S q T z) = 0 := by
    have h1 : (∑ z : Assign q, rawBasis k S q T z) =
        treeArrEquiv k S q hval (∑ i : ι, arr i) := by
      rw [← hM_sum, hM_arr, map_sum]
      refine Finset.sum_congr rfl fun z _ => (treeArrEquiv_single_leafProj k S q hval z).symm
    rw [h1, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => hkill_i i
  -- Step 6: Chain `laminar_small_rank_obstruction` + `budgetSum_buildQuotTree_le` + `subspaceBudgetSum_ofIndexed_le`!
  have hobs : 1 ≤ budgetSum k S q qt :=
    laminar_small_rank_obstruction k S q hcard hq hval hcover qt hkillM
  have hbud : budgetSum k S q qt ≤ subspaceBudgetSum k S q st :=
    budgetSum_buildQuotTree_le k S q hq st
  have hidx_bud : subspaceBudgetSum k S q st ≤
      ∑ i : ι, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) :=
    subspaceBudgetSum_ofIndexed_le k S q hq assign sub
  have hrank_bud :
      ∑ i : ι, (Module.finrank k (sub i) : ℝ) / (cutRank S q (assign i).target.leaves : ℝ) ≤
      ∑ i : ι, ((flattenMatrix (assign i).cut (D i)).rank : ℝ) /
        (cutRank S q (assign i).target.leaves : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hcr_pos : (0 : ℝ) < (cutRank S q (assign i).target.leaves : ℝ) := by
      exact_mod_cast cutRank_pos S q hq (assign i).target.leaves
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsub_dim i) (le_of_lt hcr_pos)
  linarith

end SiteTensorBridge

end LaminarDecomposition

end HyperbolicTensorSpectrum
