import HyperbolicTensorSpectrum.LaminarWeights
import HyperbolicTensorSpectrum.FilteredSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The Laminar Small-Rank Obstruction Lemma (Every Field `k`, Zero Representation Theory)

This module proves the **Laminar Small-Rank Obstruction Lemma** (Lemma 7.2) in full generality over an arbitrary field `k`:

Let `J` be a finite set of sites, `S : Fin H → Finset J` finitely many hyperedges (each of size
`≥ 2`) with positive label cardinalities `q : Fin H → ℕ`, and `T : LamTree J` a valid binary
laminar tree partitioning `J` (`T.leaves = Finset.univ`).

Let `M` be the shared-index monomial tensor $\bigotimes_{\alpha : \mathrm{Fin}\,H} \Delta_{S_\alpha}(q_\alpha)$
represented in the tree tensor space `rawSpace T`. Suppose `M = ∑_{t ∈ subtrees(T)} D_t` where
each summand `D_t` is supported across cut `t.leaves` on a subspace `K_raw t` of dimension
`≤ k_t` (equivalently, flattening rank across `t.leaves` is at most `k_t`).

Then:
$$1 \le \sum_{t \in \mathrm{subtrees}(T)} \frac{k_t}{r_t(M)},$$
where $r_t(M) = \prod_{\alpha : \mathrm{Crosses}\,t.\mathrm{leaves}\,(S_\alpha)} q_\alpha$ is the
exact flattening rank of `M` across cut `t.leaves`!

Proof architecture (zero representation theory, zero characteristic assumptions, zero `sorry`):
1. `FilteredSpace` + `LaminarWeights`: assign explicit integer incidence weights on each leaf
   summing to `0` per hyperedge and separating all boundary label tuples at every subtree `t`.
2. Bottom-up quotient tree `QuotTree`: at each subtree `t`, quotient `preSpace t` by the image
   of the rank-`≤ k_t` support subspace `K_raw t`, producing a composite map killing `M`.
3. By structural induction on `t` using `FilteredSpace.tensorFiltered_sum_survives` (our
   Two-Functional Tensor Separation Lemma) and `FilteredSpace.quotient_survives_of_not_mem_badDegrees`,
   any label assignment `z` avoiding `badDegrees(t)` at every subtree `t` has surviving conditional
   boundary vector at the root — impossible since `evalRoot(M) = 0`.
4. Exact fiber counting over crossing hyperedges (`card_fiber_nodeWeight_le`) and union bound
   yield `1 ≤ ∑ t, k_t / r_t(M)`.
-/

open scoped BigOperators TensorProduct

namespace HyperbolicTensorSpectrum

open LaminarWeights FilteredSpace

/-! ### Binary Laminar Trees -/

/-- A rooted binary laminar tree whose leaves are sites in `J`. Any finite laminar family on `J`
can be refined to a `LamTree J` by inserting zero-budget internal binary splitting nodes. -/
inductive LamTree (J : Type*) : Type _
  | leaf (j : J) : LamTree J
  | node (l r : LamTree J) : LamTree J

namespace LamTree

variable {J : Type*} [DecidableEq J]

/-- The set of sites appearing as leaves of a subtree. -/
def leaves : LamTree J → Finset J
  | leaf j => {j}
  | node l r => l.leaves ∪ r.leaves

/-- Validity: the leaf sets of left and right children are pairwise disjoint at every internal node. -/
def IsValid : LamTree J → Prop
  | leaf _ => True
  | node l r => l.IsValid ∧ r.IsValid ∧ Disjoint l.leaves r.leaves

/-- Number of nodes (subtrees) in a binary laminar tree. -/
def size : LamTree J → ℕ
  | leaf _ => 1
  | node l r => 1 + l.size + r.size

end LamTree

/-! ### Hyperedge Assignments, Crossing Ranks, and Fiber Counting -/

section Assignments

variable {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
  (S : Fin H → Finset J) (q : Fin H → ℕ)

/-- Global label assignments `z : ∀ α : Fin H, Fin (q α)` for the shared-index monomial
`M = ⨂_α Δ_{S_α}(q_α)`. -/
abbrev Assign (q : Fin H → ℕ) : Type := ∀ α : Fin H, Fin (q α)

/-- Local label tuple visible at site `j` (labels of all hyperedges incident to `j`). -/
abbrev LeafIdx (S : Fin H → Finset J) (q : Fin H → ℕ) (j : J) : Type :=
  ∀ α : {α : Fin H // j ∈ S α}, Fin (q α.val)

/-- Restriction of a global assignment `z` to the local basis index at leaf `j`. -/
def leafProj {S : Fin H → Finset J} {q : Fin H → ℕ} (z : Assign q) (j : J) : LeafIdx S q j :=
  fun α => z α.val

/-- Exact flattening rank of `M = ⨂_α Δ_{S_α}(q_α)` across cut `A`:
product of `q α` over all hyperedges `α` crossing `A`. -/
noncomputable def cutRank (A : Finset J) : ℕ :=
  by
    classical
    exact ∏ α ∈ Finset.univ.filter (fun α : Fin H => Crosses A (S α)), q α

theorem cutRank_pos (hq : ∀ α, 0 < q α) (A : Finset J) : 0 < cutRank S q A := by
  classical
  unfold cutRank
  exact Finset.prod_pos fun α _ => hq α

/-- **Exact Fiber Counting Bound**:
For ANY subset `A ⊆ J` and ANY fixed target degree `d : ℤ`, the number of global assignments `z`
with `nodeWeight S q A z = d` satisfies:
`cutRank S q A * |{z | nodeWeight S q A z = d}| ≤ |Assign q|`! -/
theorem cutRank_mul_card_fiber_le (A : Finset J) (d : ℤ) :
    cutRank S q A *
      ((Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z = d)).card ≤
    Fintype.card (Assign q) := by
  classical
  let crossSet : Finset (Fin H) := Finset.univ.filter (fun α => Crosses A (S α))
  let nonCrossSet : Finset (Fin H) := Finset.univ.filter (fun α => ¬ Crosses A (S α))
  let fiber : Finset (Assign q) := Finset.univ.filter (fun z => nodeWeight S q A z = d)
  by_cases hfib : fiber.Nonempty
  · rcases hfib with ⟨z₀, hz₀⟩
    have hz₀_eq : nodeWeight S q A z₀ = d := (Finset.mem_filter.mp hz₀).2
    -- Map `z ∈ fiber` injectively into `∀ α : nonCrossSet, Fin (q α.val)`!
    let proj : Assign q → (∀ α : {α : Fin H // α ∈ nonCrossSet}, Fin (q α.val)) :=
      fun z α => z α.val
    have hinj : Set.InjOn proj (fiber : Set (Assign q)) := by
      intro z₁ hz₁ z₂ hz₂ hproj
      have hw1 : nodeWeight S q A z₁ = d := (Finset.mem_filter.mp hz₁).2
      have hw2 : nodeWeight S q A z₂ = d := (Finset.mem_filter.mp hz₂).2
      have hcross_eq : ∀ α, Crosses A (S α) → z₁ α = z₂ α :=
        (nodeWeight_eq_iff_agree_crossing S q A z₁ z₂).mp (hw1.trans hw2.symm)
      funext α
      by_cases hc : Crosses A (S α)
      · exact hcross_eq α hc
      · have hmem : α ∈ nonCrossSet := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hc⟩
        exact congrFun hproj ⟨α, hmem⟩
    have hcard_fib : fiber.card ≤
        Fintype.card (∀ α : {α : Fin H // α ∈ nonCrossSet}, Fin (q α.val)) := by
      calc
        fiber.card = (fiber.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card _ := Finset.card_le_univ _
    have hcard_nonCross :
        Fintype.card (∀ α : {α : Fin H // α ∈ nonCrossSet}, Fin (q α.val)) =
        ∏ α ∈ nonCrossSet, q α := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact Finset.prod_coe_sort nonCrossSet q
    have hcard_assign : Fintype.card (Assign q) = ∏ α : Fin H, q α := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
    have hprod_split : (∏ α ∈ crossSet, q α) * (∏ α ∈ nonCrossSet, q α) = ∏ α : Fin H, q α := by
      rw [← Finset.prod_union]
      · congr 1
        ext α
        simp [crossSet, nonCrossSet, em]
      · rw [Finset.disjoint_left]
        intro α h1 h2
        simp only [crossSet, nonCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1
    rw [hcard_nonCross] at hcard_fib
    rw [hcard_assign, ← hprod_split]
    unfold cutRank
    exact Nat.mul_le_mul_left _ hcard_fib
  · rw [Finset.not_nonempty_iff_eq_empty] at hfib
    dsimp only [fiber] at hfib
    rw [hfib, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- Union bound over any finite set of bad degrees `B : Finset ℤ`:
`cutRank S q A * |{z | nodeWeight S q A z ∈ B}| ≤ B.card * |Assign q|`. -/
theorem cutRank_mul_card_bad_le (A : Finset J) (B : Finset ℤ) :
    cutRank S q A *
      ((Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z ∈ B)).card ≤
    B.card * Fintype.card (Assign q) := by
  classical
  have hsub :
      (Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z ∈ B) ⊆
      B.biUnion (fun d => (Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z = d)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hz ⊢
    exact ⟨nodeWeight S q A z, hz, rfl⟩
  have hcard_le :
      ((Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z ∈ B)).card ≤
      ∑ d ∈ B, ((Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z = d)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc
    cutRank S q A *
        ((Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z ∈ B)).card
      ≤ cutRank S q A *
          ∑ d ∈ B, ((Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z = d)).card :=
        Nat.mul_le_mul_left _ hcard_le
    _ = ∑ d ∈ B, cutRank S q A *
          ((Finset.univ : Finset (Assign q)).filter (fun z => nodeWeight S q A z = d)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _d ∈ B, Fintype.card (Assign q) :=
        Finset.sum_le_sum fun d _ => cutRank_mul_card_fiber_le S q A d
    _ = B.card * Fintype.card (Assign q) := by simp

end Assignments

/-! ### Bottom-Up Filtered Quotient Trees and Core Obstruction Theorem -/

section QuotientTree

universe u

variable (k : Type u) [Field k] {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
  (S : Fin H → Finset J) (q : Fin H → ℕ)

/-- Leaf incidence weight `ω_j(x) = ∑_{α : j ∈ S α} incidenceWeight S q α j (x α)`. -/
noncomputable def leafWeight (j : J) (x : LeafIdx S q j) : ℤ :=
  ∑ α : {α : Fin H // j ∈ S α}, incidenceWeight S q α.val j (x α)

/-- Leaf weight on `leafProj z j` equals the full sum of incidence weights at site `j`. -/
theorem leafWeight_leafProj (j : J) (z : Assign q) :
    leafWeight S q j (leafProj z j) = ∑ α : Fin H, incidenceWeight S q α j (z α) := by
  unfold leafWeight leafProj
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun α : Fin H => j ∈ S α)))]
  · refine Finset.sum_bij (fun (α : {α : Fin H // j ∈ S α}) _ => α.val)
      (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun α hα => ⟨⟨α, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · intro α _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact incidenceWeight_of_not_mem S q α hnot (z α)

/-- Global finite lower and upper bounds for all leaf weights. -/
noncomputable def leafWeightBound : ℤ :=
  (∑ α : Fin H, ((q α : ℤ) + 1) * ((Fintype.card J : ℤ) + 1) * (weightRadix (J := J) q) ^ α.val) + 1

theorem leafWeight_bounds (j : J) (x : LeafIdx S q j) :
    -leafWeightBound (J := J) q < leafWeight S q j x ∧
    leafWeight S q j x ≤ leafWeightBound (J := J) q := by
  have habs : |leafWeight S q j x| ≤
      ∑ α : Fin H, ((q α : ℤ) + 1) * ((Fintype.card J : ℤ) + 1) * (weightRadix (J := J) q) ^ α.val := by
    unfold leafWeight
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ α : {α : Fin H // j ∈ S α},
        |incidenceWeight S q α.val j (x α)| ≤
        ((q α.val : ℤ) + 1) * ((Fintype.card J : ℤ) + 1) * (weightRadix (J := J) q) ^ α.val.val := by
      intro α
      unfold incidenceWeight
      rw [abs_mul, abs_mul]
      have hz : |((x α).val : ℤ) + 1| ≤ (q α.val : ℤ) + 1 := by
        have hlt : ((x α).val : ℤ) < (q α.val : ℤ) := by exact_mod_cast (x α).isLt
        have hnn : (0 : ℤ) ≤ (x α).val := Nat.cast_nonneg _
        rw [abs_of_nonneg (by omega)]; omega
      have hc : |zeroSumCoeff (S α.val) j| ≤ (Fintype.card J : ℤ) + 1 := by
        have h1 := (sum_zeroSumCoeff_subset_spec ({j} : Finset J) (S α.val)).1
        simp only [Finset.sum_singleton] at h1
        have h2 : ((S α.val).card : ℤ) ≤ (Fintype.card J : ℤ) := by
          exact_mod_cast Finset.card_le_univ (S α.val)
        linarith
      have hR : 0 ≤ (weightRadix (J := J) q) ^ α.val.val :=
        pow_nonneg (by linarith [two_le_weightRadix (J := J) q]) _
      rw [abs_of_nonneg hR]
      have h1 : |((x α).val : ℤ) + 1| * |zeroSumCoeff (S α.val) j| ≤
          ((q α.val : ℤ) + 1) * ((Fintype.card J : ℤ) + 1) :=
        mul_le_mul hz hc (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hR
    refine le_trans (Finset.sum_le_sum fun α _ => hterm α) ?_
    have hinj :
        (∑ α : {α : Fin H // j ∈ S α},
          ((q α.val : ℤ) + 1) * ((Fintype.card J : ℤ) + 1) * (weightRadix (J := J) q) ^ α.val.val) =
        ∑ α ∈ Finset.univ.filter (fun α : Fin H => j ∈ S α),
          ((q α : ℤ) + 1) * ((Fintype.card J : ℤ) + 1) * (weightRadix (J := J) q) ^ α.val := by
      refine Finset.sum_bij (fun α _ => α.val)
        (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun α hα => ⟨⟨α, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun α _ _ => ?_
    have hR : 0 ≤ (weightRadix (J := J) q) ^ α.val :=
      pow_nonneg (by linarith [two_le_weightRadix (J := J) q]) _
    positivity
  unfold leafWeightBound
  have h1 := abs_le.mp habs
  constructor <;> linarith

theorem neg_leafWeightBound_le :
    -leafWeightBound (J := J) q ≤ leafWeightBound (J := J) q := by
  unfold leafWeightBound
  have hnn : (0 : ℤ) ≤
      ∑ α : Fin H, ((q α : ℤ) + 1) * ((Fintype.card J : ℤ) + 1) * (weightRadix (J := J) q) ^ α.val := by
    refine Finset.sum_nonneg fun α _ => ?_
    have hR : 0 ≤ (weightRadix (J := J) q) ^ α.val :=
      pow_nonneg (by linarith [two_le_weightRadix (J := J) q]) _
    positivity
  linarith

/-- The leaf `FilteredSpace k` at site `j`, with basis vectors `Pi.single x 1` at weight `leafWeight S q j x`. -/
noncomputable def leafSpace (j : J) : FilteredSpace.{u, u} k :=
  basisFiltered (leafWeight S q j)
    (-leafWeightBound (J := J) q) (leafWeightBound (J := J) q)
    (fun x => (leafWeight_bounds S q j x).1)
    (fun x => (leafWeight_bounds S q j x).2)
    (neg_leafWeightBound_le q)

/-- Bundle of a quotient-tree type and its output filtered space map. -/
structure QuotTreeSpec (k : Type u) [Field k] where
  Q : Type u
  out : Q → FilteredSpace.{u, u} k

/-- Recursive construction of `(QuotTree t, outSpace)` attached to a binary laminar tree `t : LamTree J`:
- At `leaf j`: a subspace `K ≤ (leafSpace j).V`, outputting `(leafSpace j).quotientFiltered K`.
- At `node l r`: quotient trees `(ql, qr)` plus `K ≤ (outSpace ql ⊗ outSpace qr).V`, outputting the quotient. -/
noncomputable def quotTreeSpec (t : LamTree J) : QuotTreeSpec.{u} k :=
  LamTree.rec
    (motive := fun _ => QuotTreeSpec.{u} k)
    (fun j =>
      { Q := Submodule k (leafSpace k S q j).V
        out := fun K => (leafSpace k S q j).quotientFiltered K })
    (fun _ _ sl sr =>
      { Q := Σ (ql : sl.Q) (qr : sr.Q),
               Submodule k (tensorFiltered (sl.out ql) (sr.out qr)).V
        out := fun ⟨ql, qr, K⟩ =>
          (tensorFiltered (sl.out ql) (sr.out qr)).quotientFiltered K })
    t

/-- Type of bottom-up quotient trees attached to `t : LamTree J`. -/
abbrev QuotTree (t : LamTree J) : Type u := (quotTreeSpec k S q t).Q

namespace QuotTree

open scoped Classical

/-- Output filtered vector space after quotienting at the root of `qt`. -/
noncomputable def outSpace {t : LamTree J} (qt : QuotTree k S q t) : FilteredSpace.{u, u} k :=
  (quotTreeSpec k S q t).out qt

/-- Leaf destructor returning the leaf kernel subspace cleanly without unfolding `LamTree.rec`. -/
def leafKer {j : J} (qt : QuotTree k S q (.leaf j)) : Submodule k (leafSpace k S q j).V := qt

/-- Left child of a node quotient tree (keeps clean `QuotTree k S q l` type!). -/
def leftChild {l r : LamTree J} (qt : QuotTree k S q (.node l r)) : QuotTree k S q l := qt.1

/-- Right child of a node quotient tree (keeps clean `QuotTree k S q r` type!). -/
def rightChild {l r : LamTree J} (qt : QuotTree k S q (.node l r)) : QuotTree k S q r := qt.2.1

/-- Root kernel subspace of a node quotient tree (keeps clean `outSpace` types!). -/
def nodeKer {l r : LamTree J} (qt : QuotTree k S q (.node l r)) :
    Submodule k (tensorFiltered (outSpace k S q (leftChild k S q qt))
                                (outSpace k S q (rightChild k S q qt))).V :=
  qt.2.2

/-- Pre-quotient filtered space at the root of `qt`. -/
noncomputable def preSpace : {t : LamTree J} → QuotTree k S q t → FilteredSpace.{u, u} k
  | .leaf j, _ => leafSpace k S q j
  | .node _ _, qt => tensorFiltered (outSpace k S q (leftChild k S q qt))
                                    (outSpace k S q (rightChild k S q qt))

/-- The quotient kernel subspace at the root of `qt`. -/
noncomputable def rootKer : {t : LamTree J} → (qt : QuotTree k S q t) → Submodule k (preSpace k S q qt).V
  | .leaf _, qt => leafKer k S q qt
  | .node _ _, qt => nodeKer k S q qt

/-- Canonical quotient map `preSpace qt →ₗ[k] outSpace qt`. -/
noncomputable def rootMkQ : {t : LamTree J} → (qt : QuotTree k S q t) →
    (preSpace k S q qt).V →ₗ[k] (outSpace k S q qt).V
  | .leaf _, qt => (leafKer k S q qt).mkQ
  | .node _ _, qt => (nodeKer k S q qt).mkQ

/-- Raw (unquotiented) filtered tensor space of a binary laminar tree `t`. -/
noncomputable def rawFiltered : LamTree J → FilteredSpace.{u, u} k
  | .leaf j => leafSpace k S q j
  | .node l r => tensorFiltered (rawFiltered l) (rawFiltered r)

/-- Raw (unquotiented) tensor vector space of a binary laminar tree `t`. -/
abbrev rawSpace (t : LamTree J) : Type u := (rawFiltered k S q t).V

/-- Basis elementary tensor in `rawSpace t` corresponding to global assignment `z`. -/
noncomputable def rawBasis : (t : LamTree J) → Assign q → rawSpace k S q t
  | .leaf j, z => Pi.single (leafProj z j) (1 : k)
  | .node l r, z => rawBasis l z ⊗ₜ[k] rawBasis r z

/-- Composite tree quotient map `rawSpace t →ₗ[k] outSpace qt`. -/
noncomputable def evalMap : {t : LamTree J} → (qt : QuotTree k S q t) →
    rawSpace k S q t →ₗ[k] (outSpace k S q qt).V
  | .leaf _, qt => (leafKer k S q qt).mkQ
  | .node _ _, qt =>
      (nodeKer k S q qt).mkQ.comp
        (TensorProduct.map (evalMap (leftChild k S q qt)) (evalMap (rightChild k S q qt)))

/-- Conditional boundary vector `condVec qt z`:
sum of `evalMap qt (rawBasis t z')` over all assignments `z'` that agree with `z` outside
the internal hyperedges `S α ⊆ t.leaves`! -/
noncomputable def condVec {t : LamTree J} (qt : QuotTree k S q t) (z : Assign q) :
    (outSpace k S q qt).V :=
  ∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ t.leaves) → z' α = z α),
    evalMap k S q qt (rawBasis k S q t z')

/-- Pre-quotient conditional boundary vector `preCondVec qt z`. -/
noncomputable def preCondVec : {t : LamTree J} → (qt : QuotTree k S q t) → Assign q →
    (preSpace k S q qt).V
  | .leaf j, _, z =>
      ∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ ({j} : Finset J)) → z' α = z α),
        (Pi.single (leafProj z' j) (1 : k) : (leafSpace k S q j).V)
  | .node l r, qt, z =>
      ∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ l.leaves ∪ r.leaves) → z' α = z α),
        evalMap k S q (leftChild k S q qt) (rawBasis k S q l z') ⊗ₜ[k]
        evalMap k S q (rightChild k S q qt) (rawBasis k S q r z')

theorem rootMkQ_preCondVec {t : LamTree J} (qt : QuotTree k S q t) (z : Assign q) :
    rootMkQ k S q qt (preCondVec k S q qt z) = condVec k S q qt z := by
  cases t with
  | leaf j =>
    change (leafKer k S q qt).mkQ
      (∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ ({j} : Finset J)) → z' α = z α),
        (Pi.single (leafProj z' j) (1 : k) : (leafSpace k S q j).V)) =
      ∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ ({j} : Finset J)) → z' α = z α),
        (leafKer k S q qt).mkQ (Pi.single (leafProj z' j) (1 : k) : (leafSpace k S q j).V)
    exact map_sum (leafKer k S q qt).mkQ _ _
  | node l r =>
    change (nodeKer k S q qt).mkQ
      (∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ l.leaves ∪ r.leaves) → z' α = z α),
        evalMap k S q (leftChild k S q qt) (rawBasis k S q l z') ⊗ₜ[k]
        evalMap k S q (rightChild k S q qt) (rawBasis k S q r z')) =
      ∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ l.leaves ∪ r.leaves) → z' α = z α),
        (nodeKer k S q qt).mkQ
          (evalMap k S q (leftChild k S q qt) (rawBasis k S q l z') ⊗ₜ[k]
           evalMap k S q (rightChild k S q qt) (rawBasis k S q r z'))
    exact map_sum (nodeKer k S q qt).mkQ _ _

/-- Predicate: assignment `z` avoids `badDegrees` at every subtree of `qt`. -/
def GoodAssign : {t : LamTree J} → QuotTree k S q t → Assign q → Prop
  | .leaf j, qt, z =>
      nodeWeight S q {j} z ∉ (leafSpace k S q j).badDegrees (leafKer k S q qt)
  | .node l r, qt, z =>
      GoodAssign (leftChild k S q qt) z ∧
      GoodAssign (rightChild k S q qt) z ∧
      nodeWeight S q (l.leaves ∪ r.leaves) z ∉
        (tensorFiltered (outSpace k S q (leftChild k S q qt))
                        (outSpace k S q (rightChild k S q qt))).badDegrees (nodeKer k S q qt)

/-- Sum of `finrank (K_t) / cutRank t` over all subtrees of `qt`. -/
noncomputable def budgetSum : {t : LamTree J} → QuotTree k S q t → ℝ
  | .leaf j, qt => (Module.finrank k (leafKer k S q qt) : ℝ) / (cutRank S q {j} : ℝ)
  | .node l r, qt =>
      budgetSum (leftChild k S q qt) + budgetSum (rightChild k S q qt) +
      (Module.finrank k (nodeKer k S q qt) : ℝ) / (cutRank S q (l.leaves ∪ r.leaves) : ℝ)

/-- Single-assignment filtration membership:
`evalMap qt (rawBasis t z) ∈ (outSpace qt).F (nodeWeight S q t.leaves z)`. -/
theorem evalMap_rawBasis_mem_filtration :
    ∀ {t : LamTree J} (qt : QuotTree k S q t) (_hval : t.IsValid) (w : Assign q),
      evalMap k S q qt (rawBasis k S q t w) ∈ (outSpace k S q qt).F (nodeWeight S q t.leaves w) := by
  intro t
  induction t with
  | leaf j =>
    intro qt _ w
    change (leafKer k S q qt).mkQ (Pi.single (leafProj w j) (1 : k) : (leafSpace k S q j).V) ∈
      ((leafSpace k S q j).F (nodeWeight S q {j} w)).map (leafKer k S q qt).mkQ
    refine Submodule.mem_map_of_mem ?_
    have hsurv := single_survives_basisFiltered (k := k) (leafWeight S q j)
      (fun x => (leafWeight_bounds S q j x).1)
      (fun x => (leafWeight_bounds S q j x).2)
      (neg_leafWeightBound_le q) (leafProj w j)
    have hw : leafWeight S q j (leafProj w j) = nodeWeight S q {j} w := by
      rw [leafWeight_leafProj]; unfold nodeWeight
      refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_singleton]
    rw [hw] at hsurv
    exact hsurv.1
  | node l r ihl ihr =>
    intro qt hu w
    let ql := leftChild k S q qt
    let qr := rightChild k S q qt
    let K := nodeKer k S q qt
    change K.mkQ (evalMap k S q ql (rawBasis k S q l w) ⊗ₜ[k] evalMap k S q qr (rawBasis k S q r w)) ∈
      ((tensorFiltered (outSpace k S q ql) (outSpace k S q qr)).F (nodeWeight S q (l.leaves ∪ r.leaves) w)).map K.mkQ
    refine Submodule.mem_map_of_mem ?_
    have hadd : nodeWeight S q l.leaves w + nodeWeight S q r.leaves w =
        nodeWeight S q (l.leaves ∪ r.leaves) w := by
      unfold nodeWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => (Finset.sum_union hu.2.2).symm
    exact tmul_mem_tensorFiltered (le_of_eq hadd) (ihl ql hu.1 w) (ihr qr hu.2.1 w)

/-- Every assignment `z` has `condVec qt z ∈ (outSpace qt).F (nodeWeight t.leaves z)`. -/
theorem condVec_mem_filtration :
    ∀ {t : LamTree J} (qt : QuotTree k S q t) (_hval : t.IsValid) (z : Assign q),
      condVec k S q qt z ∈ (outSpace k S q qt).F (nodeWeight S q t.leaves z) := by
  intro t
  cases t with
  | leaf j =>
    intro qt _ z
    rw [← rootMkQ_preCondVec]
    change (leafKer k S q qt).mkQ (preCondVec k S q qt z) ∈
      ((leafSpace k S q j).F (nodeWeight S q {j} z)).map (leafKer k S q qt).mkQ
    refine Submodule.mem_map_of_mem ?_
    dsimp only [preCondVec]
    refine Submodule.sum_mem _ fun z' hz' => ?_
    have hag : ∀ α : Fin H, ¬ (S α ⊆ {j}) → z' α = z α := (Finset.mem_filter.mp hz').2
    have hw : leafWeight S q j (leafProj z' j) = nodeWeight S q {j} z := by
      rw [leafWeight_leafProj]
      unfold nodeWeight
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_singleton]
      by_cases hsub : S α ⊆ {j}
      · have hzero : ∑ x ∈ ({j} : Finset J), zeroSumCoeff (S α) x = 0 := by
          by_contra hne
          have hcr := (sum_zeroSumCoeff_subset_spec {j} (S α)).2.mp hne
          rcases hcr.2 with ⟨x, hx⟩
          rw [Finset.mem_sdiff] at hx
          exact hx.2 (hsub hx.1)
        simp only [Finset.sum_singleton] at hzero
        simp [incidenceWeight, hzero]
      · rw [hag α hsub]
    have hsurv := single_survives_basisFiltered (k := k) (leafWeight S q j)
      (fun x => (leafWeight_bounds S q j x).1)
      (fun x => (leafWeight_bounds S q j x).2)
      (neg_leafWeightBound_le q) (leafProj z' j)
    rw [hw] at hsurv
    exact hsurv.1
  | node l r =>
    intro qt hval z
    let ql := leftChild k S q qt
    let qr := rightChild k S q qt
    let K := nodeKer k S q qt
    rw [← rootMkQ_preCondVec]
    change K.mkQ (preCondVec k S q qt z) ∈
      ((tensorFiltered (outSpace k S q ql) (outSpace k S q qr)).F (nodeWeight S q (l.leaves ∪ r.leaves) z)).map K.mkQ
    refine Submodule.mem_map_of_mem ?_
    dsimp only [preCondVec]
    refine Submodule.sum_mem _ fun z' hz' => ?_
    have hag : ∀ α : Fin H, ¬ (S α ⊆ l.leaves ∪ r.leaves) → z' α = z α := (Finset.mem_filter.mp hz').2
    have hadd : nodeWeight S q l.leaves z' + nodeWeight S q r.leaves z' =
        nodeWeight S q (l.leaves ∪ r.leaves) z := by
      have h1 : nodeWeight S q l.leaves z' + nodeWeight S q r.leaves z' =
          nodeWeight S q (l.leaves ∪ r.leaves) z' := by
        unfold nodeWeight
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => (Finset.sum_union hval.2.2).symm
      rw [h1]
      exact (nodeWeight_eq_iff_agree_crossing S q (l.leaves ∪ r.leaves) z' z).mpr fun α hcr =>
        hag α (fun hsub => by
          rcases hcr.2 with ⟨x, hx⟩
          rw [Finset.mem_sdiff] at hx
          exact hx.2 (hsub hx.1))
    exact tmul_mem_tensorFiltered (le_of_eq hadd)
      (evalMap_rawBasis_mem_filtration k S q ql hval.1 z')
      (evalMap_rawBasis_mem_filtration k S q qr hval.2.1 z')

/-- **Key Inductive Survival Theorem**:
Assume every hyperedge has size `≥ 2` (`hcard : ∀ α, 2 ≤ (S α).card`).
If an assignment `z` is good at every subtree of `qt` (`GoodAssign qt z`), then `condVec qt z`
survives at exact degree `nodeWeight S q t.leaves z`:
`condVec qt z ∈ (outSpace qt).F d` AND `condVec qt z ∉ (outSpace qt).F (d - 1)`! -/
theorem condVec_survives_of_good
    (hcard : ∀ α : Fin H, 2 ≤ (S α).card) :
    ∀ {t : LamTree J} (qt : QuotTree k S q t) (_hval : t.IsValid) (z : Assign q),
      GoodAssign k S q qt z →
      condVec k S q qt z ∈ (outSpace k S q qt).F (nodeWeight S q t.leaves z) ∧
      condVec k S q qt z ∉ (outSpace k S q qt).F (nodeWeight S q t.leaves z - 1) := by
  intro t
  induction t with
  | leaf j =>
    intro qt _ z hgood
    let K := leafKer k S q qt
    have hpre_eq : preCondVec k S q qt z = (Pi.single (leafProj z j) (1 : k) : (leafSpace k S q j).V) := by
      change (∑ z' ∈ Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ ({j} : Finset J)) → z' α = z α),
        (Pi.single (leafProj z' j) (1 : k) : (leafSpace k S q j).V)) =
        (Pi.single (leafProj z j) (1 : k) : (leafSpace k S q j).V)
      rw [Finset.sum_eq_single z]
      · intro z' hz' hne
        exfalso; apply hne; funext α
        have hag := (Finset.mem_filter.mp hz').2 α
        apply hag
        intro hsub
        have h1 : (S α).card ≤ ({j} : Finset J).card := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at h1
        have := hcard α
        omega
      · intro hmem
        exfalso; apply hmem
        simp
    rw [← rootMkQ_preCondVec, hpre_eq]
    have hsurv := single_survives_basisFiltered (k := k) (leafWeight S q j)
      (fun x => (leafWeight_bounds S q j x).1)
      (fun x => (leafWeight_bounds S q j x).2)
      (neg_leafWeightBound_le q) (leafProj z j)
    have hw : leafWeight S q j (leafProj z j) = nodeWeight S q {j} z := by
      rw [leafWeight_leafProj]; unfold nodeWeight
      refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_singleton]
    rw [hw] at hsurv
    exact quotient_survives_of_not_mem_badDegrees (leafSpace k S q j) K hsurv.1 hsurv.2 hgood
  | node l r ihl ihr =>
    intro qt hval z hgood
    let ql := leftChild k S q qt
    let qr := rightChild k S q qt
    let K := nodeKer k S q qt
    let bridgeSet : Finset (Fin H) :=
      Finset.univ.filter fun α => S α ⊆ l.leaves ∪ r.leaves ∧ ¬ (S α ⊆ l.leaves) ∧ ¬ (S α ⊆ r.leaves)
    let patch : (∀ α : {α : Fin H // α ∈ bridgeSet}, Fin (q α.val)) → Assign q :=
      fun β α => if h : α ∈ bridgeSet then β ⟨α, h⟩ else z α
    have hfactor :
        preCondVec k S q qt z =
        ∑ β : (∀ α : {α : Fin H // α ∈ bridgeSet}, Fin (q α.val)),
          condVec k S q ql (patch β) ⊗ₜ[k] condVec k S q qr (patch β) := by
      have hdisj_sub : ∀ α : Fin H, S α ⊆ l.leaves → ¬ (S α ⊆ r.leaves) := by
        intro α hl hr
        have hne : (S α).Nonempty := Finset.card_pos.mp (by have := hcard α; omega)
        rcases hne with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hval.2.2 (hl hx) (hr hx)
      have hexpand : ∀ β,
          condVec k S q ql (patch β) ⊗ₜ[k] condVec k S q qr (patch β) =
          ∑ z' ∈ Finset.univ.filter (fun z' : Assign q =>
              (∀ α : Fin H, ¬ (S α ⊆ l.leaves ∪ r.leaves) → z' α = z α) ∧
              (∀ α : {α : Fin H // α ∈ bridgeSet}, z' α.val = β α)),
            evalMap k S q ql (rawBasis k S q l z') ⊗ₜ[k] evalMap k S q qr (rawBasis k S q r z') := by
        intro β
        unfold condVec
        rw [TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun p _ => fun α : Fin H =>
            if S α ⊆ l.leaves then p.1 α
            else if S α ⊆ r.leaves then p.2 α
            else patch β α)
          ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          constructor
          · intro α hnsub
            have hnl : ¬ (S α ⊆ l.leaves) := fun h => hnsub (Finset.Subset.trans h Finset.subset_union_left)
            have hnr : ¬ (S α ⊆ r.leaves) := fun h => hnsub (Finset.Subset.trans h Finset.subset_union_right)
            have hnb : α ∉ bridgeSet := by simp [bridgeSet, hnsub]
            simp [hnl, hnr, patch, hnb]
          · intro α
            have hmem := (Finset.mem_filter.mp α.property).2
            simp [hmem.2.1, hmem.2.2, patch, α.property]
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          apply Prod.ext
          · funext α
            by_cases hl : S α ⊆ l.leaves
            · have := congrFun heq α; simpa [hl] using this
            · rw [hp₁.1 α hl, hp₂.1 α hl]
          · funext α
            by_cases hr : S α ⊆ r.leaves
            · have hnl : ¬ (S α ⊆ l.leaves) := fun hl => hdisj_sub α hl hr
              have := congrFun heq α; simpa [hnl, hr] using this
            · rw [hp₁.2 α hr, hp₂.2 α hr]
        · intro z' hz'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
          let p₁ : Assign q := fun α => if S α ⊆ l.leaves then z' α else patch β α
          let p₂ : Assign q := fun α => if S α ⊆ r.leaves then z' α else patch β α
          refine ⟨(p₁, p₂), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun α hl => by simp [p₁, hl], fun α hr => by simp [p₂, hr]⟩
          · funext α
            by_cases hl : S α ⊆ l.leaves
            · simp [p₁, hl]
            · by_cases hr : S α ⊆ r.leaves
              · simp [p₂, hl, hr]
              · simp only [hl, hr, ↓reduceIte]
                by_cases hsub : S α ⊆ l.leaves ∪ r.leaves
                · have hb : α ∈ bridgeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hsub, hl, hr⟩
                  simp only [patch, hb, ↓reduceDIte]
                  exact (hz'.2 ⟨α, hb⟩).symm
                · have hnb : α ∉ bridgeSet := by simp [bridgeSet, hsub]
                  simp only [patch, hnb, ↓reduceDIte]
                  exact (hz'.1 α hsub).symm
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hraw_eq : ∀ {u : LamTree J} (w₁ w₂ : Assign q),
              (∀ α : Fin H, (u.leaves ∩ S α).Nonempty → w₁ α = w₂ α) →
              rawBasis k S q u w₁ = rawBasis k S q u w₂ := by
            intro u w₁ w₂ hag
            induction u with
            | leaf j' =>
              simp only [rawBasis]
              congr 1; funext α
              exact hag α.val ⟨j', Finset.mem_inter.mpr ⟨Finset.mem_singleton_self j', α.property⟩⟩
            | node u₁ u₂ ih1 ih2 =>
              simp only [rawBasis]
              congr 1
              · exact ih1 fun α ⟨x, hx⟩ => hag α ⟨x, Finset.mem_inter.mpr
                  ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
              · exact ih2 fun α ⟨x, hx⟩ => hag α ⟨x, Finset.mem_inter.mpr
                  ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
          congr 2
          · apply hraw_eq
            intro α ⟨x, hx⟩
            by_cases hl : S α ⊆ l.leaves
            · simp [hl]
            · have hnr : ¬ (S α ⊆ r.leaves) := fun hr =>
                Finset.disjoint_left.mp hval.2.2 (Finset.mem_inter.mp hx).1 (hr (Finset.mem_inter.mp hx).2)
              simp only [hl, hnr, ↓reduceIte]
              exact hp.1 α hl
          · apply hraw_eq
            intro α ⟨x, hx⟩
            by_cases hr : S α ⊆ r.leaves
            · have hnl : ¬ (S α ⊆ l.leaves) := fun hl => hdisj_sub α hl hr
              simp [hnl, hr]
            · have hnl : ¬ (S α ⊆ l.leaves) := fun hl =>
                Finset.disjoint_right.mp hval.2.2 (Finset.mem_inter.mp hx).1 (hl (Finset.mem_inter.mp hx).2)
              simp only [hnl, hr, ↓reduceIte]
              exact hp.2 α hr
      simp_rw [hexpand]
      rw [Finset.sum_sigma']
      dsimp only [preCondVec]
      refine Finset.sum_bij
        (fun z' _ => ⟨fun α => z' α.val, z'⟩)
        (fun z' hz' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
          simp; exact hz')
        (fun _ _ _ _ h => by simpa using congrArg Sigma.snd h)
        (fun s hs => by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
          refine ⟨s.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, ?_⟩
          cases s with | mk β z' =>
          simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
          funext α; exact hs.2 α)
        (fun _ _ => rfl)
    let β₀ : ∀ α : {α : Fin H // α ∈ bridgeSet}, Fin (q α.val) := fun α => z α.val
    have hpatch₀ : patch β₀ = z := by
      funext α
      by_cases hb : α ∈ bridgeSet <;> simp [patch, β₀, hb]
    have hdeg : ∀ β,
        nodeWeight S q l.leaves (patch β) + nodeWeight S q r.leaves (patch β) =
        nodeWeight S q (l.leaves ∪ r.leaves) z := by
      intro β
      have h1 : nodeWeight S q l.leaves (patch β) + nodeWeight S q r.leaves (patch β) =
          nodeWeight S q (l.leaves ∪ r.leaves) (patch β) := by
        unfold nodeWeight
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => (Finset.sum_union hval.2.2).symm
      rw [h1]
      exact (nodeWeight_eq_iff_agree_crossing S q (l.leaves ∪ r.leaves) (patch β) z).mpr fun α hcr => by
        have hnb : α ∉ bridgeSet := by
          intro hb
          have hsub := (Finset.mem_filter.mp hb).2.1
          rcases hcr.2 with ⟨x, hx⟩
          rw [Finset.mem_sdiff] at hx
          exact hx.2 (hsub hx.1)
        simp [patch, hnb]
    have huniq : ∀ β, β ≠ β₀ →
        nodeWeight S q l.leaves (patch β) ≠ nodeWeight S q l.leaves (patch β₀) := by
      intro β hne heq
      have hcr_eq := (nodeWeight_eq_iff_agree_crossing S q l.leaves (patch β) (patch β₀)).mp heq
      apply hne; funext α
      have hmem := (Finset.mem_filter.mp α.property).2
      have hcross_l : Crosses l.leaves (S α.val) := by
        constructor
        · by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hmem.2.2
          intro x hx
          rcases Finset.mem_union.mp (hmem.1 hx) with hxl | hxr
          · exact absurd (Finset.mem_inter.mpr ⟨hxl, hx⟩) (by rw [hempty]; exact Finset.notMem_empty x)
          · exact hxr
        · by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hmem.2.1 hempty
      have h1 := hcr_eq α.val hcross_l
      simpa [patch, α.property] using h1
    have hsurvL := ihl ql hval.1 z hgood.1
    have hsurvR := ihr qr hval.2.1 z hgood.2.1
    have hpre_surv := tensorFiltered_sum_survives
      (U₁ := outSpace k S q ql) (U₂ := outSpace k S q qr)
      Finset.univ
      (fun β => nodeWeight S q l.leaves (patch β))
      (fun β => nodeWeight S q r.leaves (patch β))
      (nodeWeight S q (l.leaves ∪ r.leaves) z)
      (fun β => condVec k S q ql (patch β))
      (fun β => condVec k S q qr (patch β))
      (fun β _ => hdeg β)
      (fun β _ => condVec_mem_filtration k S q ql hval.1 (patch β))
      (fun β _ => condVec_mem_filtration k S q qr hval.2.1 (patch β))
      (Finset.mem_univ β₀)
      (by rw [hpatch₀]; exact hsurvL.2)
      (by rw [hpatch₀]; exact hsurvR.2)
      (fun β _ hne => huniq β hne)
    rw [← hfactor] at hpre_surv
    rw [← rootMkQ_preCondVec]
    exact quotient_survives_of_not_mem_badDegrees
      (tensorFiltered (outSpace k S q ql) (outSpace k S q qr)) K hpre_surv.1 hpre_surv.2 hgood.2.2

/-- Union-bound counting of bad assignments across the entire quotient tree `qt`:
`|(Assign q).filter (fun z => ¬ GoodAssign qt z)| ≤ budgetSum qt * |Assign q|`! -/
theorem card_not_good_le_budgetSum (hq : ∀ α, 0 < q α) :
    ∀ {t : LamTree J} (qt : QuotTree k S q t),
      (((Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q qt z)).card : ℝ) ≤
        budgetSum k S q qt * (Fintype.card (Assign q) : ℝ) := by
  intro t
  induction t with
  | leaf j =>
    intro qt
    let K := leafKer k S q qt
    have hbad :
        (Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q qt z) =
        (Finset.univ : Finset (Assign q)).filter
          (fun z => nodeWeight S q {j} z ∈ (leafSpace k S q j).badDegrees K) := by
      ext z; simp [GoodAssign, K]
    rw [hbad]
    have h1 := cutRank_mul_card_bad_le S q {j} ((leafSpace k S q j).badDegrees K)
    have h2 := card_badDegrees_le (leafSpace k S q j) K
    have h3 : cutRank S q {j} *
        ((Finset.univ : Finset (Assign q)).filter
          (fun z => nodeWeight S q {j} z ∈ (leafSpace k S q j).badDegrees K)).card ≤
        Module.finrank k K * Fintype.card (Assign q) :=
      le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hcr_pos : (0 : ℝ) < (cutRank S q {j} : ℝ) := by exact_mod_cast cutRank_pos S q hq {j}
    have h3r : (cutRank S q {j} : ℝ) *
        (((Finset.univ : Finset (Assign q)).filter
          (fun z => nodeWeight S q {j} z ∈ (leafSpace k S q j).badDegrees K)).card : ℝ) ≤
        (Module.finrank k K : ℝ) * (Fintype.card (Assign q) : ℝ) := by
      exact_mod_cast h3
    change (((Finset.univ : Finset (Assign q)).filter
      (fun z => nodeWeight S q {j} z ∈ (leafSpace k S q j).badDegrees K)).card : ℝ) ≤
      ((Module.finrank k K : ℝ) / (cutRank S q {j} : ℝ)) * (Fintype.card (Assign q) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀' hcr_pos]
    linarith
  | node l r ihl ihr =>
    intro qt
    let ql := leftChild k S q qt
    let qr := rightChild k S q qt
    let K := nodeKer k S q qt
    let A := l.leaves ∪ r.leaves
    let badL := (Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q ql z)
    let badR := (Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q qr z)
    let badRoot := (Finset.univ : Finset (Assign q)).filter
      (fun z => nodeWeight S q A z ∈ (tensorFiltered (outSpace k S q ql) (outSpace k S q qr)).badDegrees K)
    have hsub :
        (Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q qt z) ⊆
        (badL ∪ badR) ∪ badRoot := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodAssign, not_and_or,
        not_not] at hz
      simp only [Finset.mem_union, badL, badR, badRoot, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hcard_union :
        (((Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q qt z)).card : ℝ) ≤
        (badL.card : ℝ) + (badR.card : ℝ) + (badRoot.card : ℝ) := by
      have hnat :
          ((Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q qt z)).card ≤
          badL.card + badR.card + badRoot.card := by
        calc
          _ ≤ ((badL ∪ badR) ∪ badRoot).card := Finset.card_le_card hsub
          _ ≤ (badL ∪ badR).card + badRoot.card := Finset.card_union_le _ _
          _ ≤ badL.card + badR.card + badRoot.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      exact_mod_cast hnat
    have hroot : (badRoot.card : ℝ) ≤
        ((Module.finrank k K : ℝ) / (cutRank S q A : ℝ)) * (Fintype.card (Assign q) : ℝ) := by
      have h1 := cutRank_mul_card_bad_le S q A
        ((tensorFiltered (outSpace k S q ql) (outSpace k S q qr)).badDegrees K)
      have h2 := card_badDegrees_le (tensorFiltered (outSpace k S q ql) (outSpace k S q qr)) K
      have h3 : cutRank S q A * badRoot.card ≤ Module.finrank k K * Fintype.card (Assign q) :=
        le_trans h1 (Nat.mul_le_mul_right _ h2)
      have hcr_pos : (0 : ℝ) < (cutRank S q A : ℝ) := by exact_mod_cast cutRank_pos S q hq A
      have h3r : (cutRank S q A : ℝ) * (badRoot.card : ℝ) ≤
          (Module.finrank k K : ℝ) * (Fintype.card (Assign q) : ℝ) := by exact_mod_cast h3
      rw [div_mul_eq_mul_div, le_div_iff₀' hcr_pos]
      linarith
    have hbud : budgetSum k S q qt =
        budgetSum k S q ql + budgetSum k S q qr + (Module.finrank k K : ℝ) / (cutRank S q A : ℝ) := rfl
    rw [hbud]
    linarith [hcard_union, ihl ql, ihr qr, hroot]

/-- **MAIN LEMMA (Laminar Small-Rank Obstruction, Lemma 7.2, Every Field `k`)**:
Let `T : LamTree J` be a valid binary laminar tree covering all sites `J` (`T.leaves = Finset.univ`),
`S : Fin H → Finset J` hyperedges of size `≥ 2` with positive dimensions `q : Fin H → ℕ`, and
`qt : QuotTree k S q T` any bottom-up tree of quotient maps.
If `qt` kills the shared-index monomial tensor `M = ∑_{z : Assign q} rawBasis T z`, i.e.,
`evalMap qt (∑ z, rawBasis T z) = 0`, then:
$$1 \le \sum_{t \in \mathrm{subtrees}(T)} \frac{\operatorname{finrank}_k(K_t)}{r_t(M)}!$$ -/
theorem laminar_small_rank_obstruction
    (hcard : ∀ α : Fin H, 2 ≤ (S α).card)
    (hq : ∀ α : Fin H, 0 < q α)
    {T : LamTree J} (hval : T.IsValid) (hcover : T.leaves = Finset.univ)
    (qt : QuotTree k S q T)
    (hkill : evalMap k S q qt (∑ z : Assign q, rawBasis k S q T z) = 0) :
    1 ≤ budgetSum k S q qt := by
  classical
  have hcond_zero : ∀ z : Assign q, condVec k S q qt z = 0 := by
    intro z
    unfold condVec
    have hfilt : Finset.univ.filter (fun z' : Assign q => ∀ α : Fin H, ¬ (S α ⊆ T.leaves) → z' α = z α) =
        Finset.univ := by
      ext z'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hcover]
      intro α hnsub
      exact absurd (Finset.subset_univ (S α)) hnsub
    rw [hfilt, ← map_sum, hkill]
  have hall_bad : ∀ z : Assign q, ¬ GoodAssign k S q qt z := by
    intro z hgood
    have hsurv := condVec_survives_of_good k S q hcard qt hval z hgood
    rw [hcond_zero z] at hsurv
    exact hsurv.2 (Submodule.zero_mem _)
  have hle := card_not_good_le_budgetSum k S q hq qt
  have hall_filt :
      (Finset.univ : Finset (Assign q)).filter (fun z => ¬ GoodAssign k S q qt z) = Finset.univ := by
    ext z; simp [hall_bad z]
  rw [hall_filt, Finset.card_univ] at hle
  have hpos_assign : (0 : ℝ) < (Fintype.card (Assign q) : ℝ) := by
    have hnat : 0 < Fintype.card (Assign q) := by
      rw [Fintype.card_pi]
      exact Finset.prod_pos fun α _ => by simpa using hq α
    exact_mod_cast hnat
  nlinarith

end QuotTree

end QuotientTree

end HyperbolicTensorSpectrum
