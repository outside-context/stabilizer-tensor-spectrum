import HyperbolicTensorSpectrum.StrassenExtension
import HyperbolicTensorSpectrum.UnboundedBeyondCut
import HyperbolicTensorSpectrum.TensorNetwork

/-!
# Headline Theorems: Zero-Axiom Laminar Crofton–Strassen & Unconditional Linear Beyond-All-Cuts Separation

This module combines our zero-axiom Strassen extension machinery (`StrassenExtension.lean`)
with our arbitrary-field Laminar Monotonicity Theorem (`LaminarMonotonicity.lean`) to prove
the crown-jewel theorems of the project completely unconditionally over EVERY field `k`
(characteristic `0` AND characteristic `p`), with **0 `sorry`, 0 custom axioms**:

1. **`laminar_crofton_strassen_theorem` (Headline Theorem 1 — Metric-Tree / Bruhat–Tits-Tree Spectrality)**:
   For EVERY field `k`, finite site set `J` (`2 ≤ |J|`), valid covering binary laminar tree
   `T : LamTree J`, proper subtree paths `paths : Fin L → SubtreePath T`, and nonnegative
   normalized weights `w : Fin L → ℝ` (`∑ l, w l = 1`), there exists a genuine
   `F : SpectralPoint k J` attaining the exact laminar Crofton value on EVERY shared-index monomial:
   $$F(M.\mathrm{toTensor}\ k) = \prod_{\ell : \mathrm{Fin}\ L} r_{\ell}(M)^{w_\ell},$$
   hence exact Steiner-hull GHZ prices `δ_F(S) = ∑_{ℓ crosses S} w_ℓ` and exact tree metric
   distances `d_F(a, b) = ∑_{ℓ separates a, b} w_ℓ`!
2. **`star_tree_spectralPoint_exists`**:
   Explicit realization of the equal-leg `r`-star tree `K_{1,r}` (`r ≥ 3`) as a `SpectralPoint k (Fin r)`
   over EVERY field `k`, with `H_r(E_{ab}(2)) = 2` (`a ≠ b`) and `H_r(Δ_univ(2)) = r`.
3. **`unconditional_linear_beyond_all_cuts_separation` (Headline Theorem 2 — Unconditional `r/2` Separation)**:
   For EVERY field `k`, ALL `r ≥ 3`, and ALL `d ≥ 2`:
   - `uEq k r d` and `ghzTensor k Finset.univ (d + 1)` have **IDENTICAL exact rank `d + 1`**
     across ALL `2^(r-1) - 1` nontrivial bipartite cuts, YET
   - **UNCONDITIONALLY** (`∃ F : SpectralPoint k (Fin r)`, ZERO existential assumptions on `F`!),
     `F` separates `Δ_univ(d + 1)` from `U_eq(r, d)` by ratio `→ r / 2` as `d → ∞`!
4. **`unconditional_beyond_rt_equilateral_gap`**:
   Unconditional 3-party beyond-Ryu–Takayanagi equilateral gap over EVERY field `k`.
5. **`spectralPoint_restrict_subset` (ETG §2.2)**:
   For ANY `F : SpectralPoint k J` and any subset `S : Finset J` with `0 < F.ghzPrice S`,
   the renormalized evaluation `X ↦ (F (padTensor S X)) ^ (1 / F.ghzPrice S)` is a genuine
   `SpectralPoint k S`!
-/

open scoped BigOperators
open HyperbolicTensorSpectrum.SiteTensor
open HyperbolicTensorSpectrum.LaminarWeights
open HyperbolicTensorSpectrum.LaminarDecomposition
open HyperbolicTensorSpectrum.LaminarMonotonicity
open HyperbolicTensorSpectrum.StrassenExtension

namespace HyperbolicTensorSpectrum

namespace LaminarCroftonStrassen

/-! ### 1. Headline Theorem 1: Universal Laminar Crofton–Strassen Theorem (Every Field `k`) -/

section MainLaminarTheorem

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]

/-- **HEADLINE THEOREM 1 (Universal Laminar Crofton–Strassen Theorem, Every Field `k`, 0 Axioms)**:
For ANY field `k`, finite site set `J` (`2 ≤ |J|`), valid covering binary laminar tree
`T : LamTree J`, proper subtree paths `paths : Fin L → SubtreePath T`, and nonnegative weights
`w : Fin L → ℝ` summing to `1`, there exists a genuine `SpectralPoint k J` attaining the exact
weighted laminar Crofton value on EVERY shared-index monomial `M : MonomialSpec J`! -/
theorem laminar_crofton_strassen_theorem
    {T : LamTree J} (hval : T.IsValid) (hcover : T.leaves = Finset.univ)
    (hJ : 2 ≤ Fintype.card J)
    {L : ℕ} (paths : Fin L → SubtreePath T)
    (hproper : ∀ l : Fin L, Crosses (paths l).target.leaves Finset.univ)
    (w : Fin L → ℝ) (hw : ∀ l : Fin L, 0 ≤ w l) (hw_sum : ∑ l : Fin L, w l = 1) :
    ∃ F : SpectralPoint k J, ∀ M : MonomialSpec J,
      F (M.toTensor k) = laminarVal paths w M :=
  strassen_monomial_extension hJ (laminarVal paths w)
    (fun M => laminarVal_pos paths w M)
    (fun M N => laminarVal_mul paths w M N)
    (fun Ms => laminarVal_prodIdx paths w Ms)
    (fun hm => laminarVal_fullDiag paths w hproper hw_sum hJ hm)
    (fun Ms Ns hres => laminar_monomial_sum_mono hval hcover hJ paths hproper w hw hw_sum Ms Ns hres)

/-- Helper: concrete equivalence `(MonomialSpec.ghz S hS q hq).toTensor k ≈ₜ ghzTensor k S q`. -/
theorem monomialSpec_ghz_toTensor_equiv (k : Type*) [Field k]
    (S : Finset J) (hS : 2 ≤ S.card) {q : ℕ} (hq : 0 < q) :
    (MonomialSpec.ghz S hS q hq).toTensor k ≈ₜ ghzTensor k S q := by
  classical
  let eLeaf (j : J) :
      LeafIdx (MonomialSpec.ghz S hS q hq).S (MonomialSpec.ghz S hS q hq).q j ≃
      Fin ((ghzTensor k S q).dims j) :=
    if hj : j ∈ S then
      { toFun := fun x => (x ⟨(0 : Fin 1), hj⟩).cast (by simp [ghzTensor, hj, MonomialSpec.ghz])
        invFun := fun v ⟨α, _⟩ => by
          have hα1 : α.val < 1 := α.isLt
          have h0 : α = (0 : Fin 1) := Fin.ext (by change α.val = 0; omega)
          subst h0
          exact v.cast (by simp [ghzTensor, hj, MonomialSpec.ghz])
        left_inv := fun x => by
          funext ⟨α, hα⟩
          have hα1 : α.val < 1 := α.isLt
          have h0 : α = (0 : Fin 1) := Fin.ext (by change α.val = 0; omega)
          subst h0
          exact Fin.ext rfl
        right_inv := fun v => Fin.ext rfl }
    else
      { toFun := fun _ => (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [ghzTensor, hj])
        invFun := fun _ ⟨α, hα⟩ => False.elim (hj (by simpa [MonomialSpec.ghz] using hα))
        left_inv := fun x => by
          funext ⟨α, hα⟩; exact False.elim (hj (by simpa [MonomialSpec.ghz] using hα))
        right_inv := fun v => by
          apply Fin.ext
          have hv : v.val < 1 := by simpa [ghzTensor, hj] using v.isLt
          change 0 = v.val; omega }
  let eSite (j : J) :
      Fin (((MonomialSpec.ghz S hS q hq).toTensor k).dims j) ≃ Fin ((ghzTensor k S q).dims j) :=
    (leafEquiv (MonomialSpec.ghz S hS q hq).S (MonomialSpec.ghz S hS q hq).q j).symm.trans (eLeaf j)
  refine equiv_of_siteBijection eSite fun idx => ?_
  let eZ : Assign (MonomialSpec.ghz S hS q hq).q ≃ Fin q :=
    { toFun := fun z => z (0 : Fin 1)
      invFun := fun r _ => r
      left_inv := fun z => by
        funext α
        have hα1 : α.val < 1 := α.isLt
        have h0 : α = (0 : Fin 1) := Fin.ext (by change α.val = 0; omega); subst h0; rfl
      right_inv := fun _ => rfl }
  have hL : ((MonomialSpec.ghz S hS q hq).toTensor k).coeff idx =
      ∑ z : Assign (MonomialSpec.ghz S hS q hq).q,
        if ∀ j : J, leafEquiv (MonomialSpec.ghz S hS q hq).S (MonomialSpec.ghz S hS q hq).q j
            (leafProj z j) = idx j then (1 : k) else 0 := by
    unfold MonomialSpec.toTensor monomialTensor; dsimp only
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
  have hR : (ghzTensor k S q).coeff (fun j => eSite j (idx j)) =
      if ∃ r : Fin q, ∀ j ∈ S, (eSite j (idx j)).val = r.val then (1 : k) else 0 := by
    unfold ghzTensor; dsimp only; split_ifs <;> rfl
  rw [hL, hR]
  rw [Fintype.sum_equiv eZ _
    (fun r : Fin q =>
      if ∀ j : J, leafEquiv (MonomialSpec.ghz S hS q hq).S (MonomialSpec.ghz S hS q hq).q j
          (leafProj (eZ.symm r) j) = idx j then (1 : k) else 0)
    (fun z => by rw [eZ.symm_apply_apply])]
  have hmatch : ∀ r : Fin q,
      (∀ j : J, leafEquiv (MonomialSpec.ghz S hS q hq).S (MonomialSpec.ghz S hS q hq).q j
          (leafProj (eZ.symm r) j) = idx j) ↔
      (∀ j ∈ S, (eSite j (idx j)).val = r.val) := by
    intro r
    constructor
    · intro h j hj
      have hj' := h j
      have h1 : eSite j (idx j) = eLeaf j (leafProj (eZ.symm r) j) := by
        rw [← hj']
        exact congrArg (eLeaf j)
          ((leafEquiv (MonomialSpec.ghz S hS q hq).S (MonomialSpec.ghz S hS q hq).q j).symm_apply_apply _)
      rw [h1]
      dsimp only [eLeaf]
      rw [dif_pos hj]
      rfl
    · intro h j
      apply (leafEquiv (MonomialSpec.ghz S hS q hq).S (MonomialSpec.ghz S hS q hq).q j).symm.injective
      rw [Equiv.symm_apply_apply]
      funext ⟨α, hα⟩
      have hα1 : α.val < 1 := α.isLt
      have h0 : α = (0 : Fin 1) := Fin.ext (by change α.val = 0; omega)
      subst h0
      have hj : j ∈ S := by simpa [MonomialSpec.ghz] using hα
      have hval := h j hj
      dsimp only [eSite, Equiv.trans_apply, eLeaf] at hval
      rw [dif_pos hj] at hval
      exact Fin.ext hval.symm
  by_cases hex : ∃ r : Fin q, ∀ j ∈ S, (eSite j (idx j)).val = r.val
  · rw [if_pos hex]
    rcases hex with ⟨r₀, hr₀⟩
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos ((hmatch r₀).mpr hr₀)]
    · intro r _ hne
      rw [if_neg]; intro h
      have hr := (hmatch r).mp h
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨j₀, hj₀⟩
      exact hne (Fin.ext ((hr j₀ hj₀).symm.trans (hr₀ j₀ hj₀)))
    · intro h; exact absurd (Finset.mem_univ r₀) h
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]; intro h; exact hex ⟨r, (hmatch r).mp h⟩

open scoped Classical in
/-- **Corollary (Exact Laminar GHZ Prices & Tree Wire Metric)**:
For any spectral point `F` realizing `laminarVal paths w`:
- Every subset `S` with `2 ≤ S.card` has exact Crofton / Steiner-hull price
  `F.ghzPrice S = ∑ l ∈ univ.filter (Crosses (paths l).target.leaves S), w l`,
- Every pair of distinct sites `a ≠ b` has exact tree wire distance
  `F.wireDist a b = ∑ l ∈ univ.filter (Crosses (paths l).target.leaves {a, b}), w l`! -/
theorem laminar_crofton_strassen_ghz_and_wire
    {T : LamTree J} (hval : T.IsValid) (hcover : T.leaves = Finset.univ)
    (hJ : 2 ≤ Fintype.card J)
    {L : ℕ} (paths : Fin L → SubtreePath T)
    (hproper : ∀ l : Fin L, Crosses (paths l).target.leaves Finset.univ)
    (w : Fin L → ℝ) (hw : ∀ l : Fin L, 0 ≤ w l) (hw_sum : ∑ l : Fin L, w l = 1) :
    ∃ F : SpectralPoint k J,
      (∀ M : MonomialSpec J, F (M.toTensor k) = laminarVal paths w M) ∧
      (∀ S : Finset J, 2 ≤ S.card →
        F.ghzPrice S = ∑ l : Fin L, if Crosses (paths l).target.leaves S then w l else 0) ∧
      (∀ a b : J, a ≠ b →
        F.wireDist a b = ∑ l : Fin L, if Crosses (paths l).target.leaves {a, b} then w l else 0) := by
  obtain ⟨F, hF⟩ := laminar_crofton_strassen_theorem (k := k) hval hcover hJ paths hproper w hw hw_sum
  have hghz : ∀ S : Finset J, 2 ≤ S.card →
      F.ghzPrice S = ∑ l : Fin L, if Crosses (paths l).target.leaves S then w l else 0 := by
    intro S hS
    unfold SpectralPoint.ghzPrice SpectralPoint.price
    have heq : F (ghzTensor k S 2) =
        (2 : ℝ) ^ (∑ l : Fin L, if Crosses (paths l).target.leaves S then w l else 0) := by
      rw [← F.map_equiv (monomialSpec_ghz_toTensor_equiv k S hS (by norm_num : 0 < 2)),
          hF (MonomialSpec.ghz S hS 2 (by norm_num))]
      unfold laminarVal
      have hterm : ∀ l : Fin L,
          (((MonomialSpec.ghz S hS 2 (by norm_num)).cutRank (paths l).target.leaves : ℝ) ^ (w l)) =
          (2 : ℝ) ^ (if Crosses (paths l).target.leaves S then w l else 0) := by
        intro l
        rw [MonomialSpec.cutRank_ghz]
        by_cases hc : Crosses (paths l).target.leaves S
        · rw [if_pos hc, if_pos hc]; norm_num
        · rw [if_neg hc, if_neg hc]; simp
      simp_rw [hterm]
      rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨F, hF, hghz, fun a b hab => ?_⟩
  unfold SpectralPoint.wireDist wireTensor
  exact hghz {a, b} (by rw [Finset.card_pair hab])

end MainLaminarTheorem

/-! ### 2. Explicit `r`-Star Tree Construction & Unconditional Linear Beyond-All-Cuts Separation -/

section StarTreeAndUnconditionalSeparation

variable {k : Type*} [Field k]

/-- Construct a valid binary laminar tree whose leaves are `{a, a + 1, ..., a + n - 1} ⊆ Fin r`. -/
def rangeLamTree (r : ℕ) : (a n : ℕ) → (hn : 1 ≤ n) → (h : a + n ≤ r) → LamTree (Fin r)
  | a, 1, _, h => LamTree.leaf ⟨a, by omega⟩
  | a, n + 2, _, h =>
    LamTree.node (LamTree.leaf ⟨a, by omega⟩) (rangeLamTree r (a + 1) (n + 1) (by omega) (by omega))

theorem rangeLamTree_leaves (r a n : ℕ) (hn : 1 ≤ n) (h : a + n ≤ r) :
    (rangeLamTree r a n hn h).leaves =
      Finset.univ.filter fun j : Fin r => a ≤ j.val ∧ j.val < a + n := by
  induction n generalizing a with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      dsimp only [rangeLamTree, LamTree.leaves]
      ext j; simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl; simp only [Fin.val_mk]; omega
      · intro hj; exact Fin.ext (by simp only [Fin.val_mk]; omega)
    | succ m' =>
      dsimp only [rangeLamTree, LamTree.leaves]
      rw [ih (a + 1) (by omega) (by omega)]
      ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | hj)
        · simp only [Fin.val_mk]; omega
        · omega
      · intro hj
        by_cases hja : j.val = a
        · left; exact Fin.ext (by simp only [Fin.val_mk]; omega)
        · right; omega

theorem rangeLamTree_isValid (r a n : ℕ) (hn : 1 ≤ n) (h : a + n ≤ r) :
    (rangeLamTree r a n hn h).IsValid := by
  induction n generalizing a with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => trivial
    | succ m' =>
      refine ⟨trivial, ih (a + 1) (by omega) (by omega), ?_⟩
      rw [rangeLamTree_leaves, Finset.disjoint_left]
      intro j hj1 hj2
      simp only [LamTree.leaves, Finset.mem_singleton] at hj1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj2
      rw [hj1] at hj2; simp only [Fin.val_mk] at hj2; omega

/-- Path inside `rangeLamTree r a n` descending directly to the singleton leaf `⟨i, hi⟩` (`a ≤ i < a + n`). -/
def rangeLeafPath (r : ℕ) :
    (a n : ℕ) → (hn : 1 ≤ n) → (h : a + n ≤ r) → (i : Fin r) →
    (ha : a ≤ i.val) → (hb : i.val < a + n) →
    SubtreePath (rangeLamTree r a n hn h)
  | a, 1, _, _, _, _, _ => SubtreePath.here
  | a, n + 2, hn, h, i, ha, hb =>
    if hia : i.val = a then
      SubtreePath.left SubtreePath.here
    else
      SubtreePath.right (rangeLeafPath r (a + 1) (n + 1) (by omega) (by omega) i (by omega) (by omega))

theorem rangeLeafPath_target (r : ℕ) :
    ∀ (a n : ℕ) (hn : 1 ≤ n) (h : a + n ≤ r)
      (i : Fin r) (ha : a ≤ i.val) (hb : i.val < a + n),
      (rangeLeafPath r a n hn h i ha hb).target = LamTree.leaf i
  | a, 1, _, h, i, ha, hb => by
    have heq : (⟨a, by omega⟩ : Fin r) = i := Fin.ext (by change a = i.val; omega)
    dsimp only [rangeLeafPath, SubtreePath.target, rangeLamTree]
    rw [heq]
  | a, n + 2, hn, h, i, ha, hb => by
    unfold rangeLeafPath
    by_cases hia : i.val = a
    · simp only [dif_pos hia, SubtreePath.target, rangeLamTree]
      exact congrArg LamTree.leaf (Fin.ext hia.symm)
    · simp only [dif_neg hia, SubtreePath.target, rangeLamTree]
      exact rangeLeafPath_target r (a + 1) (n + 1) (by omega) (by omega) i (by omega) (by omega)

/-- **EXPLICIT `r`-STAR TREE SPECTRAL POINT EXISTENCE (Every Field `k`, Every `r ≥ 3`)**:
Over EVERY field `k` and for every `r ≥ 3`, there exists a genuine `SpectralPoint k (Fin r)`
realizing the equal-leg `r`-star tree `K_{1,r}`:
- `scaledPrice F r (wireTensor k a b 2) = 2` for all `a ≠ b`,
- `scaledPrice F r (ghzTensor k Finset.univ 2) = r`! -/
theorem star_tree_spectralPoint_exists (k : Type*) [Field k] {r : ℕ} (hr : 3 ≤ r) :
    ∃ F : SpectralPoint k (Fin r),
      (∀ a b : Fin r, a ≠ b → scaledPrice F r (wireTensor k a b 2) = 2) ∧
      scaledPrice F r (ghzTensor k Finset.univ 2) = r := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ Fintype.card (Fin r) := by simp; omega
  let T : LamTree (Fin r) := rangeLamTree r 0 r hr1 (by omega)
  have hval : T.IsValid := rangeLamTree_isValid r 0 r hr1 (by omega)
  have hcover : T.leaves = Finset.univ := by
    rw [rangeLamTree_leaves]
    ext j; simp
  let paths : Fin r → SubtreePath T := fun i =>
    rangeLeafPath r 0 r hr1 (by omega) i (Nat.zero_le _) (by simp)
  have hleaf : ∀ i : Fin r, (paths i).target.leaves = {i} := fun i => by
    dsimp only [paths]; rw [rangeLeafPath_target]; rfl
  have hproper : ∀ i : Fin r, Crosses (paths i).target.leaves Finset.univ := by
    intro i; rw [hleaf i]
    refine ⟨⟨i, by simp⟩, ?_⟩
    have hex : ∃ j : Fin r, j ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hi0]; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
    rcases hex with ⟨j, hj⟩
    exact ⟨j, by simp [hj]⟩
  let w : Fin r → ℝ := fun _ => 1 / (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hw : ∀ i : Fin r, 0 ≤ w i := fun _ => by dsimp only [w]; positivity
  have hw_sum : ∑ i : Fin r, w i = 1 := by
    dsimp only [w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hr_pos)]
  obtain ⟨F, _, hghz, hwire⟩ :=
    laminar_crofton_strassen_ghz_and_wire (k := k) hval hcover hr2 paths hproper w hw hw_sum
  refine ⟨F, ?_, ?_⟩
  · intro a b hab
    have hwd := hwire a b hab
    have hcross_iff : ∀ i : Fin r, Crosses (paths i).target.leaves {a, b} ↔ i = a ∨ i = b := by
      intro i; rw [hleaf i]
      constructor
      · rintro ⟨⟨x, hx⟩, _⟩
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert] at hx
        rcases hx with ⟨rfl, h1 | h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · rintro (rfl | rfl)
        · exact ⟨⟨i, by simp⟩, ⟨b, by simp [hab.symm]⟩⟩
        · exact ⟨⟨i, by simp⟩, ⟨a, by simp [hab]⟩⟩
    have hsum : (∑ i : Fin r, if Crosses (paths i).target.leaves {a, b} then w i else 0) =
        2 / (r : ℝ) := by
      have h1 : (∑ i : Fin r, if Crosses (paths i).target.leaves {a, b} then w i else 0) =
          ∑ i : Fin r, if i ∈ ({a, b} : Finset (Fin r)) then (1 / (r : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : Crosses (paths i).target.leaves {a, b} ↔ i ∈ ({a, b} : Finset (Fin r)) := by
          rw [hcross_iff i]; simp
        by_cases h : i ∈ ({a, b} : Finset (Fin r))
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_pair hab, nsmul_eq_mul]
      ring
    rw [hsum] at hwd
    unfold scaledPrice
    change (r : ℝ) * F.wireDist a b = 2
    rw [hwd]; field_simp [ne_of_gt hr_pos]
  · have hgu := hghz Finset.univ (by simp; omega)
    have hsum : (∑ i : Fin r, if Crosses (paths i).target.leaves Finset.univ then w i else 0) = 1 := by
      have h1 : (∑ i : Fin r, if Crosses (paths i).target.leaves Finset.univ then w i else 0) =
          ∑ i : Fin r, w i := Finset.sum_congr rfl fun i _ => by rw [if_pos (hproper i)]
      rw [h1, hw_sum]
    rw [hsum] at hgu
    unfold scaledPrice
    change (r : ℝ) * F.ghzPrice Finset.univ = r
    rw [hgu, mul_one]

/-- **HEADLINE THEOREM 2 (UNCONDITIONAL Linear `r/2` Beyond-All-Bipartite-Cut-Ranks Separation,
EVERY Field `k`, ZERO Existential Assumptions!)**:
For EVERY field `k`, ALL `r ≥ 3`, and ALL `d ≥ 2`:
1. Every nontrivial bipartite flattening cut of `uEq k r d` AND `ghzTensor k Finset.univ (d + 1)`
   has **IDENTICAL exact rank `d + 1`** (so ALL `2^(r-1) - 1` bipartite flattening-rank cuts
   cannot distinguish `U_eq(r, d)` from `GHZ_r(d + 1)`!),
2. **UNCONDITIONALLY**, there exists a genuine `SpectralPoint k (Fin r)` separating them by:
   - `scaledPrice F r (ghzTensor k Finset.univ (d + 1)) = r * log₂(d + 1)`,
   - `scaledPrice F r (uEq k r d) ≤ 2 * log₂(d - 1) + r * log₂(r(r + 1)/2)`
   (asymptotic separation ratio `→ r / 2` as `d → ∞`, valid over EVERY field `k`!). -/
theorem unconditional_linear_beyond_all_cuts_separation (k : Type*) [Field k]
    {r d : ℕ} (hr : 3 ≤ r) (hd : 2 ≤ d) :
    (∀ (cut : Fin r → Bool), (∃ a, cut a = true) → (∃ b, cut b = false) →
      (flattenMatrix cut (uEq k r d)).rank = d + 1 ∧
      (flattenMatrix cut (ghzTensor k Finset.univ (d + 1))).rank = d + 1) ∧
    (∃ F : SpectralPoint k (Fin r),
      scaledPrice F r (ghzTensor k Finset.univ (d + 1)) = (r : ℝ) * Real.logb 2 (d + 1 : ℕ) ∧
      scaledPrice F r (uEq k r d) ≤
        2 * Real.logb 2 (d - 1 : ℕ) + (r : ℝ) * Real.logb 2 ((r : ℝ) * ((r : ℝ) + 1) / 2)) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro cut hT hF
    refine ⟨uEq_flatteningRank_eq k hd cut hT hF, ?_⟩
    rw [flatteningRank_ghz cut Finset.univ (by omega : 1 ≤ d + 1)]
    have hcr : (∃ x ∈ (Finset.univ : Finset (Fin r)), cut x = true) ∧
               (∃ y ∈ (Finset.univ : Finset (Fin r)), cut y = false) := by
      rcases hT with ⟨a, ha⟩; rcases hF with ⟨b, hb⟩
      exact ⟨⟨a, Finset.mem_univ a, ha⟩, ⟨b, Finset.mem_univ b, hb⟩⟩
    rw [if_pos hcr]
  · obtain ⟨F, hwire, hghz⟩ := star_tree_spectralPoint_exists k hr
    exact ⟨F, uEq_starTree_linear_separation k hr hd F hwire hghz⟩

/-- **UNCONDITIONAL 3-Party Beyond-Ryu–Takayanagi Equilateral Gap (Every Field `k`, Zero Assumptions)**:
Over EVERY field `k`, there exists a genuine `SpectralPoint k (Fin 3)` realizing the equilateral
triangle metric with `H(Δ_{0,1,2}(q)) = (3/2) log₂ q` and `H(U_q) ≤ log₂(q - 1) + (3/2) log₂ 3`
for EVERY `q ≥ 2`! -/
theorem unconditional_beyond_rt_equilateral_gap (k : Type*) [Field k] :
    ∃ F : SpectralPoint k (Fin 3), ∀ {q : ℕ}, 2 ≤ q →
      scaledPrice F (3 / 2) (ghzTensor k Finset.univ q) = (3 / 2 : ℝ) * Real.logb 2 q ∧
      scaledPrice F (3 / 2) (littleCW k q) ≤ Real.logb 2 (q - 1 : ℕ) + (3 / 2 : ℝ) * Real.logb 2 3 := by
  obtain ⟨F, hwire, hghz⟩ := star_tree_spectralPoint_exists k (r := 3) (le_refl 3)
  have hsc : ∀ T : SiteTensor k (Fin 3), scaledPrice F (3 / 2) T = scaledPrice F (3 : ℕ) T / 2 := by
    intro T; unfold scaledPrice; push_cast; ring
  have hw01 : scaledPrice F (3 / 2) (wireTensor k 0 1 2) = 1 := by
    rw [hsc, hwire 0 1 (by decide)]; norm_num
  have hw12 : scaledPrice F (3 / 2) (wireTensor k 1 2 2) = 1 := by
    rw [hsc, hwire 1 2 (by decide)]; norm_num
  have hw02 : scaledPrice F (3 / 2) (wireTensor k 0 2 2) = 1 := by
    rw [hsc, hwire 0 2 (by decide)]; norm_num
  have hg : scaledPrice F (3 / 2) (ghzTensor k Finset.univ 2) = 3 / 2 := by
    rw [hsc, hghz]; norm_num
  exact ⟨F, fun hq => beyond_rt_equilateral_gap k F hw01 hw12 hw02 hg hq⟩

/-- Exact bipartite flattening rank of `littleCW k q` (`q ≥ 2`): equals `q` across EVERY
nontrivial bipartition cut `cut : Fin 3 → Bool` over EVERY field `k`! -/
theorem littleCW_flatteningRank_eq (k : Type*) [Field k] {q : ℕ} (hq : 2 ≤ q)
    (cut : Fin 3 → Bool) (hT : ∃ a, cut a = true) (hF : ∃ b, cut b = false) :
    (flattenMatrix cut (littleCW k q)).rank = q := by
  -- Every nontrivial cut of `Fin 3` splits into one of the 3 canonical `(a₀, b₀, c₀)` triples!
  let IsTriple (a₀ b₀ c₀ : Fin 3) : Prop :=
    (a₀ = 0 ∧ b₀ = 1 ∧ c₀ = 2) ∨ (a₀ = 1 ∧ b₀ = 0 ∧ c₀ = 2) ∨ (a₀ = 2 ∧ b₀ = 0 ∧ c₀ = 1)
  have h1 : (∃ a₀ b₀ c₀ : Fin 3, IsTriple a₀ b₀ c₀ ∧
      cut a₀ = true ∧ cut b₀ = false ∧ cut c₀ = false) ∨
      (∃ a₀ b₀ c₀ : Fin 3, IsTriple a₀ b₀ c₀ ∧
      cut a₀ = false ∧ cut b₀ = true ∧ cut c₀ = true) := by
    rcases hT with ⟨a, ha⟩; rcases hF with ⟨b, hb⟩
    cases h0 : cut 0 <;> cases h1 : cut 1 <;> cases h2 : cut 2
    · fin_cases a <;> simp_all
    · left; exact ⟨2, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), h2, h0, h1⟩
    · left; exact ⟨1, 0, 2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h1, h0, h2⟩
    · right; exact ⟨0, 1, 2, Or.inl ⟨rfl, rfl, rfl⟩, h0, h1, h2⟩
    · left; exact ⟨0, 1, 2, Or.inl ⟨rfl, rfl, rfl⟩, h0, h1, h2⟩
    · right; exact ⟨1, 0, 2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h1, h0, h2⟩
    · right; exact ⟨2, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), h2, h0, h1⟩
    · fin_cases b <;> simp_all
  have hcoeff_id : ∀ (a₀ b₀ c₀ : Fin 3), IsTriple a₀ b₀ c₀ →
      ∀ (m m' : Fin q),
        let idx : Fin 3 → Fin q := fun s =>
          if s = a₀ then m
          else if s = b₀ then (if m'.val = 0 then ⟨1, by omega⟩ else m')
          else (if m'.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        (littleCW k q).coeff idx = if m = m' then 1 else 0 := by
    intro a₀ b₀ c₀ htr m m' idx
    have hne : a₀ ≠ b₀ ∧ a₀ ≠ c₀ ∧ b₀ ≠ c₀ := by
      rcases htr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hvalA : (idx a₀).val = m.val := by simp [idx]
    have hvalB : (idx b₀).val = if m'.val = 0 then 1 else m'.val := by
      dsimp only [idx]; rw [if_neg hne.1.symm, if_pos rfl]; split_ifs <;> rfl
    have hvalC : (idx c₀).val = if m'.val = 0 then 1 else 0 := by
      dsimp only [idx]; rw [if_neg hne.2.1.symm, if_neg hne.2.2.symm]; split_ifs <;> rfl
    have hsymm :
        (((idx 0).val = 0 ∧ 1 ≤ (idx 1).val ∧ (idx 1).val = (idx 2).val) ∨
         ((idx 1).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 2).val) ∨
         ((idx 2).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 1).val)) ↔
        (((idx a₀).val = 0 ∧ 1 ≤ (idx b₀).val ∧ (idx b₀).val = (idx c₀).val) ∨
         ((idx b₀).val = 0 ∧ 1 ≤ (idx a₀).val ∧ (idx a₀).val = (idx c₀).val) ∨
         ((idx c₀).val = 0 ∧ 1 ≤ (idx a₀).val ∧ (idx a₀).val = (idx b₀).val)) := by
      rcases htr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rfl
      · constructor <;>
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr (Or.inr ⟨h1, by omega, h3.symm⟩)
      · constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inl ⟨h1, by omega, h3.symm⟩)
          · exact Or.inr (Or.inr ⟨h1, by omega, h3.symm⟩)
          · exact Or.inl ⟨h1, h2, h3⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨h1, by omega, h3.symm⟩
          · exact Or.inr (Or.inl ⟨h1, by omega, h3.symm⟩)
    have hpred :
        (((idx a₀).val = 0 ∧ 1 ≤ (idx b₀).val ∧ (idx b₀).val = (idx c₀).val) ∨
         ((idx b₀).val = 0 ∧ 1 ≤ (idx a₀).val ∧ (idx a₀).val = (idx c₀).val) ∨
         ((idx c₀).val = 0 ∧ 1 ≤ (idx a₀).val ∧ (idx a₀).val = (idx b₀).val)) ↔ m = m' := by
      rw [hvalA, hvalB, hvalC]
      by_cases hm' : m'.val = 0
      · rw [if_pos hm', if_pos hm']
        constructor
        · rintro (⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩)
          · exact Fin.ext (by omega)
          · omega
          · omega
        · intro heq; left; exact ⟨by rw [heq, hm'], by omega, rfl⟩
      · rw [if_neg hm', if_neg hm']
        constructor
        · rintro (⟨_, _, heq⟩ | ⟨h0, _, _⟩ | ⟨_, _, heq⟩)
          · omega
          · omega
          · exact Fin.ext heq
        · intro heq; right; right; exact ⟨rfl, by rw [heq]; omega, congrArg Fin.val heq⟩
    dsimp only [littleCW]
    by_cases heq : m = m'
    · rw [if_pos (hsymm.mpr (hpred.mpr heq)), if_pos heq]
    · rw [if_neg (fun h => heq (hpred.mp (hsymm.mp h))), if_neg heq]
  have hmem_triple : ∀ (a₀ b₀ c₀ : Fin 3), IsTriple a₀ b₀ c₀ → ∀ s : Fin 3, s = a₀ ∨ s = b₀ ∨ s = c₀ := by
    intro a₀ b₀ c₀ htr s
    rcases htr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases s <;> simp
  rcases h1 with ⟨a₀, b₀, c₀, htr, ha, hb, hc⟩ | ⟨a₀, b₀, c₀, htr, ha, hb, hc⟩
  · -- Left side is `{a₀}` (cardinality `q`), right side is `{b₀, c₀}`!
    apply le_antisymm
    · have hcard : Fintype.card (LeftIdx (littleCW k q) cut) = q := by
        let eL : LeftIdx (littleCW k q) cut ≃ Fin q :=
          { toFun := fun l => l ⟨a₀, ha⟩
            invFun := fun v _ => v
            left_inv := fun l => by
              funext s
              have hs : s = ⟨a₀, ha⟩ := Subtype.ext (by
                rcases hmem_triple a₀ b₀ c₀ htr s.1 with h | h | h
                · exact h
                · exact absurd (h ▸ s.2) (by rw [hb]; decide)
                · exact absurd (h ▸ s.2) (by rw [hc]; decide))
              rw [hs]
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr eL, Fintype.card_fin]
      exact le_trans (Matrix.rank_le_card_height _) (le_of_eq hcard)
    · let v0 : Fin q := ⟨0, by omega⟩
      let v1 : Fin q := ⟨1, by omega⟩
      let rowF (m : Fin q) : LeftIdx (littleCW k q) cut := fun _ => m
      let colF (m' : Fin q) : RightIdx (littleCW k q) cut := fun s =>
        if s.1 = b₀ then (if m'.val = 0 then v1 else m')
        else (if m'.val = 0 then v1 else v0)
      have hsub : (flattenMatrix cut (littleCW k q)).submatrix rowF colF = (1 : Matrix (Fin q) (Fin q) k) := by
        ext m m'
        simp only [Matrix.submatrix_apply, flattenMatrix, Matrix.one_apply]
        have hjoin : (splitIdxEquiv (littleCW k q) cut).symm (rowF m, colF m') = (fun s : Fin 3 =>
            if s = a₀ then m
            else if s = b₀ then (if m'.val = 0 then v1 else m')
            else (if m'.val = 0 then v1 else v0)) := by
          funext s
          by_cases hsa : s = a₀
          · subst hsa
            rw [splitIdxEquiv_symm_of_true _ _ _ _ ha, if_pos rfl]
          · have hsf : cut s = false := by
              rcases hmem_triple a₀ b₀ c₀ htr s with h | h | h
              · exact absurd h hsa
              · rw [h, hb]
              · rw [h, hc]
            rw [splitIdxEquiv_symm_of_false _ _ _ _ hsf, if_neg hsa]
            rfl
        rw [hjoin]
        exact hcoeff_id a₀ b₀ c₀ htr m m'
      calc
        q = Fintype.card (Fin q) := (Fintype.card_fin q).symm
        _ = (1 : Matrix (Fin q) (Fin q) k).rank := Matrix.rank_one.symm
        _ = ((flattenMatrix cut (littleCW k q)).submatrix rowF colF).rank := by rw [hsub]
        _ ≤ (flattenMatrix cut (littleCW k q)).rank := Matrix.rank_submatrix_le _ _ _
  · -- Right side is `{a₀}` (cardinality `q`), left side is `{b₀, c₀}`!
    apply le_antisymm
    · have hcard : Fintype.card (RightIdx (littleCW k q) cut) = q := by
        let eR : RightIdx (littleCW k q) cut ≃ Fin q :=
          { toFun := fun r => r ⟨a₀, ha⟩
            invFun := fun v _ => v
            left_inv := fun r => by
              funext s
              have hs : s = ⟨a₀, ha⟩ := Subtype.ext (by
                rcases hmem_triple a₀ b₀ c₀ htr s.1 with h | h | h
                · exact h
                · exact absurd (h ▸ s.2) (by rw [hb]; decide)
                · exact absurd (h ▸ s.2) (by rw [hc]; decide))
              rw [hs]
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr eR, Fintype.card_fin]
      exact le_trans (Matrix.rank_le_card_width _) (le_of_eq hcard)
    · let v0 : Fin q := ⟨0, by omega⟩
      let v1 : Fin q := ⟨1, by omega⟩
      let rowF (m' : Fin q) : LeftIdx (littleCW k q) cut := fun s =>
        if s.1 = b₀ then (if m'.val = 0 then v1 else m')
        else (if m'.val = 0 then v1 else v0)
      let colF (m : Fin q) : RightIdx (littleCW k q) cut := fun _ => m
      have hsub : (flattenMatrix cut (littleCW k q)).submatrix rowF colF = (1 : Matrix (Fin q) (Fin q) k) := by
        ext m' m
        simp only [Matrix.submatrix_apply, flattenMatrix, Matrix.one_apply]
        have hjoin : (splitIdxEquiv (littleCW k q) cut).symm (rowF m', colF m) = (fun s : Fin 3 =>
            if s = a₀ then m
            else if s = b₀ then (if m'.val = 0 then v1 else m')
            else (if m'.val = 0 then v1 else v0)) := by
          funext s
          by_cases hsa : s = a₀
          · subst hsa
            rw [splitIdxEquiv_symm_of_false _ _ _ _ ha, if_pos rfl]
          · have hst : cut s = true := by
              rcases hmem_triple a₀ b₀ c₀ htr s with h | h | h
              · exact absurd h hsa
              · rw [h, hb]
              · rw [h, hc]
            rw [splitIdxEquiv_symm_of_true _ _ _ _ hst, if_neg hsa]
            rfl
        rw [hjoin, hcoeff_id a₀ b₀ c₀ htr m m']
        by_cases h : m' = m
        · subst h; simp
        · simp [h, Ne.symm h]
      calc
        q = Fintype.card (Fin q) := (Fintype.card_fin q).symm
        _ = (1 : Matrix (Fin q) (Fin q) k).rank := Matrix.rank_one.symm
        _ = ((flattenMatrix cut (littleCW k q)).submatrix rowF colF).rank := by rw [hsub]
        _ ≤ (flattenMatrix cut (littleCW k q)).rank := Matrix.rank_submatrix_le _ _ _

/-- **STRICT 3-Party Beyond-RT Equilateral Gap (`q ≥ 25`, Every Field `k`)**:
Over EVERY field `k`, there exists a genuine `SpectralPoint k (Fin 3)` realizing the equilateral
triangle metric (`scaledPrice F (3/2) (wireTensor k a b 2) = 1` for `a ≠ b`,
`scaledPrice F (3/2) (ghzTensor k univ 2) = 3/2`) such that:
1. For ALL `q ≥ 2`, every nontrivial bipartite cut gives identical exact flattening rank `q`
   for both `littleCW k q` and `ghzTensor k univ q`;
2. Above the sharp explicit threshold `q ≥ 25` (`25³ = 15625 > 15552 = 27 · 24²`),
   **strict separation**: `scaledPrice F (3 / 2) (littleCW k q) < scaledPrice F (3 / 2) (ghzTensor k Finset.univ q)`! -/
theorem unconditional_beyond_rt_equilateral_strict_gap (k : Type*) [Field k] :
    ∃ F : SpectralPoint k (Fin 3),
      (∀ a b : Fin 3, a ≠ b → scaledPrice F (3 / 2) (wireTensor k a b 2) = 1) ∧
      scaledPrice F (3 / 2) (ghzTensor k Finset.univ 2) = 3 / 2 ∧
      (∀ {q : ℕ}, 2 ≤ q → ∀ (cut : Fin 3 → Bool), (∃ a, cut a = true) → (∃ b, cut b = false) →
        (flattenMatrix cut (littleCW k q)).rank = q ∧
        (flattenMatrix cut (ghzTensor k Finset.univ q)).rank = q) ∧
      (∀ {q : ℕ}, 25 ≤ q →
        scaledPrice F (3 / 2) (littleCW k q) < scaledPrice F (3 / 2) (ghzTensor k Finset.univ q)) := by
  obtain ⟨F, hwire, hghz⟩ := star_tree_spectralPoint_exists k (r := 3) (le_refl 3)
  have hsc : ∀ T : SiteTensor k (Fin 3), scaledPrice F (3 / 2) T = scaledPrice F (3 : ℕ) T / 2 := by
    intro T; unfold scaledPrice; push_cast; ring
  have hw_eq : ∀ a b : Fin 3, a ≠ b → scaledPrice F (3 / 2) (wireTensor k a b 2) = 1 := by
    intro a b hab; rw [hsc, hwire a b hab]; norm_num
  have hg_eq : scaledPrice F (3 / 2) (ghzTensor k Finset.univ 2) = 3 / 2 := by
    rw [hsc, hghz]; norm_num
  refine ⟨F, hw_eq, hg_eq, ?_, fun {q} hq => ?_⟩
  · intro q hq cut hT hF
    refine ⟨littleCW_flatteningRank_eq k hq cut hT hF, ?_⟩
    rw [flatteningRank_ghz cut Finset.univ (by omega : 1 ≤ q)]
    rcases hT with ⟨a, ha⟩; rcases hF with ⟨b, hb⟩
    rw [if_pos ⟨⟨a, Finset.mem_univ a, ha⟩, ⟨b, Finset.mem_univ b, hb⟩⟩]
  · obtain ⟨hghz_q, hcw⟩ := beyond_rt_equilateral_gap k F
      (hw_eq 0 1 (by decide)) (hw_eq 1 2 (by decide)) (hw_eq 0 2 (by decide)) hg_eq (by omega : 2 ≤ q)
    rw [hghz_q]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hqR : (25 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hpoly : 27 * ((q : ℝ) - 1) ^ 2 < (q : ℝ) ^ 3 := by
      have hdiff : (q : ℝ) ^ 3 - 27 * ((q : ℝ) - 1) ^ 2 =
          ((q : ℝ) - 25) ^ 3 + 48 * ((q : ℝ) - 25) ^ 2 + 579 * ((q : ℝ) - 25) + 73 := by ring
      have h1 : 0 ≤ (q : ℝ) - 25 := by linarith
      have h2 : 0 ≤ ((q : ℝ) - 25) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ ((q : ℝ) - 25) ^ 3 := pow_nonneg h1 3
      linarith
    have hlog_lt : Real.log (27 * ((q : ℝ) - 1) ^ 2) < Real.log ((q : ℝ) ^ 3) :=
      Real.log_lt_log (by positivity) hpoly
    have hlog_lhs : Real.log (27 * ((q : ℝ) - 1) ^ 2) =
        3 * Real.log 3 + 2 * Real.log ((q : ℝ) - 1) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt (sq_pos_of_pos hq1_pos)),
          show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num,
          Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog_rhs : Real.log ((q : ℝ) ^ 3) = 3 * Real.log (q : ℝ) := by
      rw [Real.log_pow]; push_cast; rfl
    rw [hlog_lhs, hlog_rhs] at hlog_lt
    have hlogb_lt : Real.logb 2 (q - 1 : ℕ) + (3 / 2 : ℝ) * Real.logb 2 3 <
        (3 / 2 : ℝ) * Real.logb 2 q := by
      rw [hqm1]
      unfold Real.logb
      rw [show Real.log ((q : ℝ) - 1) / Real.log 2 + (3 / 2 : ℝ) * (Real.log 3 / Real.log 2) =
            (2 * Real.log ((q : ℝ) - 1) + 3 * Real.log 3) / (2 * Real.log 2) by ring,
          show (3 / 2 : ℝ) * (Real.log (q : ℝ) / Real.log 2) =
            (3 * Real.log (q : ℝ)) / (2 * Real.log 2) by ring]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith

/-- **STRICT UNCONDITIONAL LINEAR `r/2` BEYOND-ALL-CUTS SEPARATION (Every Field `k`, `r ≥ 3`)**:
For EVERY field `k` and EVERY `r ≥ 3`, there exists ONE fixed `F : SpectralPoint k (Fin r)` such that:
1. For ALL `d ≥ 2`, `uEq k r d` and `ghzTensor k univ (d + 1)` have identical exact flattening rank
   `d + 1` across ALL `2^(r-1) - 1` nontrivial bipartite cuts;
2. Above the explicit concrete threshold `d ≥ (r * (r + 1)) ^ r`, **STRICT SEPARATION**:
   `scaledPrice F r (uEq k r d) < scaledPrice F r (ghzTensor k Finset.univ (d + 1))`;
3. Asymptotic linear `r / 2` separation ratio: for EVERY `ε > 0`, there exists `d₀ : ℕ` such that
   for ALL `d ≥ d₀`,
   `((r : ℝ) / 2 - ε) * scaledPrice F r (uEq k r d) < scaledPrice F r (ghzTensor k Finset.univ (d + 1))`! -/
theorem unconditional_linear_beyond_all_cuts_strict_separation (k : Type*) [Field k]
    {r : ℕ} (hr : 3 ≤ r) :
    ∃ F : SpectralPoint k (Fin r),
      (∀ d : ℕ, 2 ≤ d → ∀ (cut : Fin r → Bool), (∃ a, cut a = true) → (∃ b, cut b = false) →
        (flattenMatrix cut (uEq k r d)).rank = d + 1 ∧
        (flattenMatrix cut (ghzTensor k Finset.univ (d + 1))).rank = d + 1) ∧
      (∀ d : ℕ, (r * (r + 1)) ^ r ≤ d →
        scaledPrice F r (uEq k r d) < scaledPrice F r (ghzTensor k Finset.univ (d + 1))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        ((r : ℝ) / 2 - ε) * scaledPrice F r (uEq k r d) <
          scaledPrice F r (ghzTensor k Finset.univ (d + 1))) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨F, hwire, hghz⟩ := star_tree_spectralPoint_exists k hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hBpos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) / 2 := by positivity
  refine ⟨F, ?_, ?_, ?_⟩
  · intro d hd cut hT hF
    refine ⟨uEq_flatteningRank_eq k hd cut hT hF, ?_⟩
    rw [flatteningRank_ghz cut Finset.univ (by omega : 1 ≤ d + 1)]
    have hcr : (∃ x ∈ (Finset.univ : Finset (Fin r)), cut x = true) ∧
               (∃ y ∈ (Finset.univ : Finset (Fin r)), cut y = false) := by
      rcases hT with ⟨a, ha⟩; rcases hF with ⟨b, hb⟩
      exact ⟨⟨a, Finset.mem_univ a, ha⟩, ⟨b, Finset.mem_univ b, hb⟩⟩
    rw [if_pos hcr]
  · intro d hd_big
    have h2_le_B : 2 ≤ (r * (r + 1)) ^ r := by
      have h12 : 12 ≤ r * (r + 1) := by nlinarith
      calc 2 ≤ 12 := by omega
        _ ≤ r * (r + 1) := h12
        _ ≤ (r * (r + 1)) ^ r := Nat.le_self_pow (by omega) _
    have hd2 : 2 ≤ d := le_trans h2_le_B hd_big
    obtain ⟨hG_eq, hU_le⟩ := uEq_starTree_linear_separation k hr hd2 F hwire hghz
    rw [hG_eq]
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hdp1 : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
    have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hdp1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hpow_B : ((r : ℝ) * ((r : ℝ) + 1) / 2) ^ r < (d : ℝ) + 1 := by
      have hlt1 : (r : ℝ) * ((r : ℝ) + 1) / 2 < (r : ℝ) * ((r : ℝ) + 1) := by linarith
      have hlt2 : ((r : ℝ) * ((r : ℝ) + 1) / 2) ^ r < ((r : ℝ) * ((r : ℝ) + 1)) ^ r :=
        pow_lt_pow_left₀ hlt1 (le_of_lt hBpos) (by omega)
      have hle3 : ((r : ℝ) * ((r : ℝ) + 1)) ^ r ≤ (d : ℝ) := by
        exact_mod_cast hd_big
      linarith
    have hpow_d : ((d : ℝ) - 1) ^ 2 * ((r : ℝ) * ((r : ℝ) + 1) / 2) ^ r < ((d : ℝ) + 1) ^ r := by
      have hsq : ((d : ℝ) - 1) ^ 2 < ((d : ℝ) + 1) ^ 2 := by nlinarith
      have hrm2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (r - 2) :=
        le_self_pow₀ (by linarith) (by omega)
      have hmul1 : ((d : ℝ) - 1) ^ 2 * ((r : ℝ) * ((r : ℝ) + 1) / 2) ^ r <
          ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 1) :=
        mul_lt_mul'' hsq hpow_B (by positivity) (by positivity)
      have hmul2 : ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 1) ≤
          ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 1) ^ (r - 2) :=
        mul_le_mul_of_nonneg_left hrm2 (by positivity)
      have hadd : ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 1) ^ (r - 2) = ((d : ℝ) + 1) ^ r := by
        rw [← pow_add, show 2 + (r - 2) = r by omega]
      linarith
    have hlog_lt := Real.log_lt_log (by positivity) hpow_d
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    have hlogb_lt : 2 * Real.logb 2 (d - 1 : ℕ) + (r : ℝ) * Real.logb 2 ((r : ℝ) * ((r : ℝ) + 1) / 2) <
        (r : ℝ) * Real.logb 2 (d + 1 : ℕ) := by
      rw [hdm1, hdp1]
      unfold Real.logb
      have h1 := div_lt_div_of_pos_right hlog_lt hlog2
      have hLHS : (2 * Real.log ((d : ℝ) - 1) + (r : ℝ) * Real.log ((r : ℝ) * ((r : ℝ) + 1) / 2)) / Real.log 2 =
          2 * (Real.log ((d : ℝ) - 1) / Real.log 2) +
            (r : ℝ) * (Real.log ((r : ℝ) * ((r : ℝ) + 1) / 2) / Real.log 2) := by ring
      have hRHS : ((r : ℝ) * Real.log ((d : ℝ) + 1)) / Real.log 2 =
          (r : ℝ) * (Real.log ((d : ℝ) + 1) / Real.log 2) := by ring
      linarith
    linarith
  · intro ε hε
    let C : ℝ := (r : ℝ) * Real.logb 2 ((r : ℝ) * ((r : ℝ) + 1) / 2)
    have hC_pos : 0 < C := by
      dsimp only [C]
      have h6 : (1 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) / 2 := by nlinarith
      exact mul_pos (by positivity) (Real.logb_pos (by norm_num) h6)
    obtain ⟨d₀, hd₀⟩ := exists_nat_gt (max (2 : ℝ) (Real.exp (((r : ℝ) / 2 * C / (2 * ε)) * Real.log 2) + 2))
    refine ⟨d₀, fun d hd => ?_⟩
    have hdR : max (2 : ℝ) (Real.exp (((r : ℝ) / 2 * C / (2 * ε)) * Real.log 2) + 2) < (d : ℝ) :=
      lt_of_lt_of_le hd₀ (by exact_mod_cast hd)
    have hd2 : 2 ≤ d := by
      have : (2 : ℝ) < (d : ℝ) := lt_of_le_of_lt (le_max_left _ _) hdR
      exact_mod_cast (le_of_lt this)
    obtain ⟨hG_eq, hU_le⟩ := uEq_starTree_linear_separation k hr hd2 F hwire hghz
    rw [hG_eq]
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hdp1 : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
    have hdm1_gt : Real.exp (((r : ℝ) / 2 * C / (2 * ε)) * Real.log 2) < (d : ℝ) - 1 := by
      have := lt_of_le_of_lt (le_max_right _ _) hdR
      linarith
    have hlog_gt : ((r : ℝ) / 2 * C / (2 * ε)) * Real.log 2 < Real.log ((d : ℝ) - 1) := by
      rw [← Real.log_exp (((r : ℝ) / 2 * C / (2 * ε)) * Real.log 2)]
      exact Real.log_lt_log (Real.exp_pos _) hdm1_gt
    have hlogb_gt : (r : ℝ) / 2 * C / (2 * ε) < Real.logb 2 (d - 1 : ℕ) := by
      rw [hdm1]; unfold Real.logb
      rwa [lt_div_iff₀ hlog2]
    have h2ε_gt : (r : ℝ) / 2 * C < 2 * ε * Real.logb 2 (d - 1 : ℕ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)] at hlogb_gt
      linarith
    have hlogb_mono : Real.logb 2 (d - 1 : ℕ) < Real.logb 2 (d + 1 : ℕ) := by
      rw [hdm1, hdp1]; unfold Real.logb
      exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith [Real.exp_pos (((r : ℝ) / 2 * C / (2 * ε)) * Real.log 2)]) (by linarith)) hlog2
    have hG_pos : 0 < (r : ℝ) * Real.logb 2 (d + 1 : ℕ) := by
      have hgt1 : (1 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < d + 1)
      exact mul_pos (by positivity) (Real.logb_pos (by norm_num) hgt1)
    by_cases hslope : (r : ℝ) / 2 - ε ≤ 0
    · have hU_nn : 0 ≤ scaledPrice F r (uEq k r d) := by
        unfold scaledPrice SpectralPoint.price
        have h1 : (1 : ℝ) ≤ F (uEq k r d) := by
          have := F.mono (one_restrict_of_not_isZero (uEq_not_isZero k (r := r) (d := d) (by omega) (by omega)))
          rwa [F.map_one] at this
        exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) h1)
      have hLHS_le : ((r : ℝ) / 2 - ε) * scaledPrice F r (uEq k r d) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hslope hU_nn
      linarith
    · push Not at hslope
      have hmul := mul_le_mul_of_nonneg_left hU_le (le_of_lt hslope)
      have hstep1 : ((r : ℝ) / 2 - ε) * (2 * Real.logb 2 (d - 1 : ℕ) + C) =
          (r : ℝ) * Real.logb 2 (d - 1 : ℕ) - 2 * ε * Real.logb 2 (d - 1 : ℕ) + ((r : ℝ) / 2 - ε) * C := by ring
      have hstep2 : ((r : ℝ) / 2 - ε) * C < (r : ℝ) / 2 * C := by nlinarith
      have hstep3 : (r : ℝ) * Real.logb 2 (d - 1 : ℕ) < (r : ℝ) * Real.logb 2 (d + 1 : ℕ) :=
        mul_lt_mul_of_pos_left hlogb_mono (by positivity)
      linarith

end StarTreeAndUnconditionalSeparation

/-! ### 3. Subset Normalization (ETG §2.2) -/

section SubsetNormalization

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

private theorem finProdFinEquiv_symm_cast {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (x : Fin (m₁ * n₁)) :
    (finProdFinEquiv.symm (x.cast (by rw [hm, hn]))).1.val = (finProdFinEquiv.symm x).1.val ∧
    (finProdFinEquiv.symm (x.cast (by rw [hm, hn]))).2.val = (finProdFinEquiv.symm x).2.val := by
  subst hm; subst hn; exact ⟨rfl, rfl⟩

/-- Extend a tensor `X : SiteTensor k S` on a subset `S : Finset J` to all sites `J` by adjoining
one-dimensional trivial spaces `k^1` at all sites `j ∉ S`. -/
def padTensor (S : Finset J) (X : SiteTensor k S) : SiteTensor k J where
  dims j := if h : j ∈ S then X.dims ⟨j, h⟩ else 1
  coeff idx := X.coeff fun s => (idx s.1).cast (by simp [s.2])

theorem padTensor_isZero_iff (S : Finset J) (X : SiteTensor k S) :
    (padTensor S X).IsZero ↔ X.IsZero := by
  constructor
  · intro h idx
    let idxJ : ∀ j : J, Fin ((padTensor S X).dims j) := fun j =>
      if hj : j ∈ S then
        (idx ⟨j, hj⟩).cast (by simp [padTensor, hj])
      else
        (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [padTensor, hj])
    have h0 := h idxJ
    simp only [padTensor] at h0
    convert h0 using 2
    funext s
    apply Fin.ext
    change (idx s).val = (idxJ s.1).val
    dsimp only [idxJ]
    rw [dif_pos s.2]; rfl
  · intro h idx; exact h _

theorem padTensor_mono (S : Finset J) {X Y : SiteTensor k S} (h : X ≤ₜ Y) :
    padTensor S X ≤ₜ padTensor S Y := by
  rcases h with ⟨A, hA⟩
  refine ⟨fun j r c =>
    if hj : j ∈ S then
      A ⟨j, hj⟩ (r.cast (by simp [padTensor, hj])) (c.cast (by simp [padTensor, hj]))
    else 1, fun idx => ?_⟩
  let rS : ∀ s : S, Fin (X.dims s) := fun s => (idx s.1).cast (by simp [padTensor, s.2])
  change X.coeff rS = _
  rw [hA rS]
  let eIdx : (∀ j : J, Fin ((padTensor S Y).dims j)) ≃ (∀ s : S, Fin (Y.dims s)) :=
    { toFun := fun i' s => (i' s.1).cast (by simp [padTensor, s.2])
      invFun := fun b j =>
        if hj : j ∈ S then
          (b ⟨j, hj⟩).cast (by simp [padTensor, hj])
        else
          (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [padTensor, hj])
      left_inv := fun i' => by
        funext j; apply Fin.ext
        by_cases hj : j ∈ S
        · change (if h : j ∈ S then ((i' j).cast (by simp [padTensor, h])).cast (by simp [padTensor, h])
              else (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [padTensor, h])).val = (i' j).val
          rw [dif_pos hj]; rfl
        · change (if h : j ∈ S then ((i' j).cast (by simp [padTensor, h])).cast (by simp [padTensor, h])
              else (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [padTensor, h])).val = (i' j).val
          rw [dif_neg hj]
          have hi : (i' j).val < 1 := by simpa [padTensor, hj] using (i' j).isLt
          change 0 = (i' j).val; omega
      right_inv := fun b => by
        funext s; apply Fin.ext
        dsimp only; simp only [Fin.val_cast]; rw [dif_pos s.2]; rfl }
  symm
  refine Fintype.sum_equiv eIdx _ _ fun i' => ?_
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [rS, eIdx, s.2]
  · intro j _ hj; simp [hj]

theorem padTensor_one_equiv (S : Finset J) :
    padTensor S (one : SiteTensor k S) ≈ₜ (one : SiteTensor k J) := by
  let e (j : J) : Fin ((padTensor S (one : SiteTensor k S)).dims j) ≃ Fin ((one : SiteTensor k J).dims j) := by
    change Fin (if h : j ∈ S then 1 else 1) ≃ Fin 1
    simp only [dite_eq_ite, ite_self]; exact Equiv.refl _
  exact equiv_of_siteBijection e fun _ => rfl

theorem padTensor_mul_equiv (S : Finset J) (X Y : SiteTensor k S) :
    padTensor S (X ⊗ₛ Y) ≈ₜ (padTensor S X ⊗ₛ padTensor S Y) := by
  let e (j : J) : Fin ((padTensor S (X ⊗ₛ Y)).dims j) ≃ Fin ((padTensor S X ⊗ₛ padTensor S Y).dims j) := by
    by_cases hj : j ∈ S
    · have h1 : (padTensor S (X ⊗ₛ Y)).dims j = X.dims ⟨j, hj⟩ * Y.dims ⟨j, hj⟩ := by
        simp [padTensor, tensorProd, hj]
      have h2 : (padTensor S X ⊗ₛ padTensor S Y).dims j = X.dims ⟨j, hj⟩ * Y.dims ⟨j, hj⟩ := by
        simp [padTensor, tensorProd, hj]
      exact (finCongr h1).trans (finCongr h2).symm
    · have h1 : (padTensor S (X ⊗ₛ Y)).dims j = 1 := by simp [padTensor, hj]
      have h2 : (padTensor S X ⊗ₛ padTensor S Y).dims j = 1 := by simp [padTensor, tensorProd, hj]
      exact (finCongr h1).trans (finCongr h2).symm
  refine equiv_of_siteBijection e fun idx => ?_
  have hpair : ∀ s : S,
      (finProdFinEquiv.symm
          ((idx s.1).cast (by simp [padTensor, tensorProd, s.2]) : Fin (X.dims s * Y.dims s))).1.val =
        ((finProdFinEquiv.symm (e s.1 (idx s.1))).1.cast (by simp [padTensor, s.2]) : Fin (X.dims s)).val ∧
      (finProdFinEquiv.symm
          ((idx s.1).cast (by simp [padTensor, tensorProd, s.2]) : Fin (X.dims s * Y.dims s))).2.val =
        ((finProdFinEquiv.symm (e s.1 (idx s.1))).2.cast (by simp [padTensor, s.2]) : Fin (Y.dims s)).val := by
    intro s
    have hX : X.dims s = (padTensor S X).dims s.1 := by simp [padTensor, s.2]
    have hY : Y.dims s = (padTensor S Y).dims s.1 := by simp [padTensor, s.2]
    let x : Fin (X.dims s * Y.dims s) := (idx s.1).cast (by simp [padTensor, tensorProd, s.2])
    have heq : e s.1 (idx s.1) = x.cast (by rw [hX, hY]; rfl) := by
      apply Fin.ext
      have hR : (e s.1 (idx s.1)).val = (idx s.1).val := by simp [e, s.2]
      exact hR
    have hcast := finProdFinEquiv_symm_cast hX hY x
    change (finProdFinEquiv.symm x).1.val = (finProdFinEquiv.symm (e s.1 (idx s.1))).1.val ∧
      (finProdFinEquiv.symm x).2.val = (finProdFinEquiv.symm (e s.1 (idx s.1))).2.val
    rw [heq]
    exact ⟨hcast.1.symm, hcast.2.symm⟩
  change X.coeff _ * Y.coeff _ = X.coeff _ * Y.coeff _
  congr 1
  · congr 1; funext s; exact Fin.ext (hpair s).1
  · congr 1; funext s; exact Fin.ext (hpair s).2

theorem padTensor_ghz_equiv (S : Finset J) (A : Finset S) (q : ℕ) :
    padTensor S (ghzTensor k A q) ≈ₜ ghzTensor k (A.image Subtype.val) q := by
  have hmem : ∀ j : J, j ∈ A.image Subtype.val ↔ ∃ h : j ∈ S, ⟨j, h⟩ ∈ A := by
    intro j; simp only [Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx⟩, hxA, rfl⟩; exact ⟨hx, hxA⟩
    · rintro ⟨hj, hA⟩; exact ⟨⟨j, hj⟩, hA, rfl⟩
  let e (j : J) : Fin ((padTensor S (ghzTensor k A q)).dims j) ≃ Fin ((ghzTensor k (A.image Subtype.val) q).dims j) := by
    have hdim : (padTensor S (ghzTensor k A q)).dims j = (ghzTensor k (A.image Subtype.val) q).dims j := by
      simp only [padTensor, ghzTensor]
      by_cases hj : j ∈ S
      · rw [dif_pos hj]
        by_cases hA : (⟨j, hj⟩ : S) ∈ A
        · rw [if_pos hA, if_pos ((hmem j).mpr ⟨hj, hA⟩)]
        · rw [if_neg hA, if_neg (fun hm => hA ((hmem j).mp hm).2)]
      · rw [dif_neg hj, if_neg (fun hm => hj ((hmem j).mp hm).1)]
    exact finCongr hdim
  refine equiv_of_siteBijection e fun idx => ?_
  have hL : (padTensor S (ghzTensor k A q)).coeff idx =
      if ∃ r : Fin q, ∀ s ∈ A, (idx s.1).val = r.val then (1 : k) else 0 := by
    unfold padTensor ghzTensor; dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1 h2
    · exact absurd h3 h1
    · rfl
  have hR : (ghzTensor k (A.image Subtype.val) q).coeff (fun j => e j (idx j)) =
      if ∃ r : Fin q, ∀ j ∈ A.image Subtype.val, (e j (idx j)).val = r.val then (1 : k) else 0 := by
    unfold ghzTensor; dsimp only; split_ifs <;> rfl
  rw [hL, hR]
  have hiff :
      (∃ r : Fin q, ∀ s ∈ A, (idx s.1).val = r.val) ↔
      (∃ r : Fin q, ∀ j ∈ A.image Subtype.val, (e j (idx j)).val = r.val) := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, fun j hj => ?_⟩
      rcases (hmem j).mp hj with ⟨hjS, hA⟩
      have h1 : (e j (idx j)).val = (idx j).val := by simp [e]
      rw [h1]; exact hr ⟨j, hjS⟩ hA
    · rintro ⟨r, hr⟩
      refine ⟨r, fun s hs => ?_⟩
      have h1 := hr s.1 ((hmem s.1).mpr ⟨s.2, hs⟩)
      have h2 : (e s.1 (idx s.1)).val = (idx s.1).val := by simp [e]
      rw [← h2, h1]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

/-- Helper: `padTensor S (directSumIdx f)` is bounded in `F`-value by `∑ i, F (padTensor S (f i))`,
because `padTensor S (directSumIdx f)` is an ordinary sum of zero-padded single-block tensors! -/
theorem map_padTensor_directSumIdx_le (F : SpectralPoint k J) (S : Finset J) [Nonempty S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → SiteTensor k S) :
    F (padTensor S (directSumIdx f)) ≤ ∑ i : ι, F (padTensor S (f i)) := by
  classical
  -- Decompose `padTensor S (directSumIdx f)` into the ordinary sum of its `ι`-blocks `B i`!
  let D := (padTensor S (directSumIdx f)).dims
  let hD (s : S) : D s.1 = Fintype.card ((i : ι) × Fin ((f i).dims s)) := by
    simp [D, padTensor, directSumIdx, s.2]
  let hFi (i : ι) (s : S) : (padTensor S (f i)).dims s.1 = (f i).dims s := by
    simp [padTensor, s.2]
  let getPair (idx : ∀ j : J, Fin (D j)) (s : S) : (i : ι) × Fin ((f i).dims s) :=
    (sumSiteEquiv f s).symm ((idx s.1).cast (hD s))
  let B : ι → SiteTensor k J := fun i =>
    { dims := D
      coeff := fun idx =>
        if ∀ s : S, (getPair idx s).1 = i
        then (padTensor S (directSumIdx f)).coeff idx else 0 }
  have hB_res : ∀ i : ι, B i ≤ₜ padTensor S (f i) := by
    intro i
    refine ⟨fun j r c =>
      if hj : j ∈ S then
        let s : S := ⟨j, hj⟩
        let p := (sumSiteEquiv f s).symm (r.cast (hD s))
        if hp : p.1 = i then
          if (hp ▸ p.2) = c.cast (hFi i s)
          then 1 else 0
        else 0
      else 1, fun idx => ?_⟩
    by_cases hall : ∀ s : S, (getPair idx s).1 = i
    · have hLHS : (B i).coeff idx =
          (f i).coeff fun s => (hall s) ▸ (getPair idx s).2 := by
        simp only [B, if_pos hall, padTensor, directSumIdx]
        rw [Finset.sum_eq_single i]
        · split_ifs with h'
          · rfl
          · exact absurd hall h'
        · intro i' _ hne
          rw [dif_neg]; intro h; obtain ⟨s₀⟩ := ‹Nonempty S›
          exact hne ((h s₀).symm.trans (hall s₀))
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hLHS]
      let c₀ : ∀ j : J, Fin ((padTensor S (f i)).dims j) := fun j =>
        if hj : j ∈ S then
          let s : S := ⟨j, hj⟩
          ((hall s) ▸ (getPair idx s).2).cast (hFi i s).symm
        else
          (⟨0, Nat.one_pos⟩ : Fin 1).cast (by simp [padTensor, hj])
      symm
      rw [Finset.sum_eq_single c₀]
      · have hprod : (∏ j : J,
            if hj : j ∈ S then
              let s : S := ⟨j, hj⟩
              let p := (sumSiteEquiv f s).symm ((idx j).cast (hD s))
              if hp : p.1 = i then
                if (hp ▸ p.2) = (c₀ j).cast (hFi i s)
                then (1 : k) else 0
              else 0
            else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          by_cases hj : j ∈ S
          · rw [dif_pos hj, dif_pos (hall ⟨j, hj⟩), if_pos]
            apply Fin.ext
            change (hall ⟨j, hj⟩ ▸ (getPair idx ⟨j, hj⟩).2).val = (c₀ j).val
            dsimp only [c₀]
            rw [dif_pos hj]; rfl
          · rw [dif_neg hj]
        rw [hprod, one_mul]
        simp only [padTensor]
        congr 1; funext s
        apply Fin.ext
        change (c₀ s.1).val = (hall s ▸ (getPair idx s).2).val
        dsimp only [c₀]
        rw [dif_pos s.2]; rfl
      · intro c' _ hne
        have hex : ∃ s₀ : S,
            ((hall s₀) ▸ (getPair idx s₀).2) ≠ (c' s₀.1).cast (hFi i s₀) := by
          by_contra hno; push Not at hno
          apply hne; funext j; apply Fin.ext
          by_cases hj : j ∈ S
          · have h1 := congrArg Fin.val (hno ⟨j, hj⟩)
            simp only [Fin.val_cast] at h1
            dsimp only [c₀]; rw [dif_pos hj]
            simp only [Fin.val_cast]; exact h1.symm
          · dsimp only [c₀]; rw [dif_neg hj]
            have hc' : (c' j).val < 1 := by simpa [padTensor, hj] using (c' j).isLt
            simp only [Fin.val_cast]; omega
        rcases hex with ⟨s₀, hs₀⟩
        have h0 : (∏ j : J,
            if hj : j ∈ S then
              let s : S := ⟨j, hj⟩
              let p := (sumSiteEquiv f s).symm ((idx j).cast (hD s))
              if hp : p.1 = i then
                if (hp ▸ p.2) = (c' j).cast (hFi i s)
                then (1 : k) else 0
              else 0
            else 1) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ s₀.1) ?_
          rw [dif_pos s₀.2, dif_pos (hall s₀), if_neg hs₀]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · have hLHS : (B i).coeff idx = 0 := by
        dsimp only [B]; exact if_neg hall
      rw [hLHS]; symm
      push Not at hall; rcases hall with ⟨s₀, hs₀⟩
      refine Finset.sum_eq_zero fun c' _ => ?_
      have h0 : (∏ j : J,
          if hj : j ∈ S then
            let s : S := ⟨j, hj⟩
            let p := (sumSiteEquiv f s).symm ((idx j).cast (hD s))
            if hp : p.1 = i then
              if (hp ▸ p.2) = (c' j).cast (hFi i s)
              then (1 : k) else 0
            else 0
          else 1) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ s₀.1) ?_
        rw [dif_pos s₀.2, dif_neg hs₀]
      rw [h0, zero_mul]
  -- Now prove `padTensor S (directSumIdx f) = sumSameDims D (univ.toList.map B)`!
  let iList : List ι := (Finset.univ : Finset ι).toList
  have heq : padTensor S (directSumIdx f) = sumSameDims D (iList.map B) := by
    change SiteTensor.mk D (padTensor S (directSumIdx f)).coeff =
           SiteTensor.mk D (sumSameDims D (iList.map B)).coeff
    congr 1; funext idx
    have hsum : (sumSameDims D (iList.map B)).coeff idx = ∑ i : ι, (B i).coeff idx := by
      simp only [sumSameDims, List.map_map]
      have hmap : List.map ((fun T : SiteTensor k J =>
            letI := Classical.decEq (J → ℕ)
            if h : T.dims = D then T.coeff (fun j => (idx j).cast (congrFun h.symm j)) else 0) ∘ B) iList =
          iList.map (fun i => (B i).coeff idx) := by
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_def, B, ↓reduceDIte, Fin.cast_refl, id_eq]
      rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe]
      change ((iList : Multiset ι).map _).sum = _
      rw [Finset.coe_toList]; rfl
    rw [hsum]
    by_cases hex : ∃ i₀ : ι, ∀ s : S, (getPair idx s).1 = i₀
    · rcases hex with ⟨i₀, hi₀⟩
      symm
      rw [Finset.sum_eq_single i₀]
      · dsimp only [B]; exact if_pos hi₀
      · intro i _ hne
        dsimp only [B]
        rw [if_neg]; intro h; obtain ⟨s₀⟩ := ‹Nonempty S›
        exact hne ((h s₀).symm.trans (hi₀ s₀))
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hex
      have hLHS : (padTensor S (directSumIdx f)).coeff idx = 0 := by
        simp only [padTensor, directSumIdx]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [dif_neg]; intro h
        rcases hex i with ⟨s₀, hs₀⟩; exact hs₀ (h s₀)
      rw [hLHS]; symm
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [B]; rw [if_neg]; intro h
      rcases hex i with ⟨s₀, hs₀⟩; exact hs₀ (h s₀)
  rw [heq]
  have hle := spectralPoint_sumSameDims_le F D (iList.map B) (fun T hT => by
    rcases List.mem_map.mp hT with ⟨i, _, rfl⟩; rfl)
  refine le_trans hle ?_
  rw [List.map_map]
  have hsumR : ∑ i : ι, F (padTensor S (f i)) = (iList.map fun i => F (padTensor S (f i))).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    change _ = ((iList : Multiset ι).map _).sum
    rw [Finset.coe_toList]; rfl
  rw [hsumR]
  exact List.sum_le_sum fun i _ => F.mono (hB_res i)

/-- **SUBSET NORMALIZATION THEOREM (ETG §2.2, 0 Axioms)**:
For ANY `F : SpectralPoint k J` and ANY subset `S : Finset J` with `0 < F.ghzPrice S`,
the renormalized evaluation
$$F_S(X) := F(\mathrm{pad}_S(X))^{1 / \delta_F(S)}$$
is a genuine `SpectralPoint k S` satisfying:
- `F_S.wireDist a b = F.wireDist a.1 b.1 / F.ghzPrice S` for all `a, b : S`,
- `F_S.ghzPrice A = F.ghzPrice (A.image Subtype.val) / F.ghzPrice S` for all `A : Finset S`! -/
noncomputable def spectralPoint_restrict_subset (F : SpectralPoint k J) (S : Finset J) [Nonempty S]
    (hδ : 0 < F.ghzPrice S) : SpectralPoint k S where
  toFun X := (F (padTensor S X)) ^ ((F.ghzPrice S)⁻¹)
  nonneg X := Real.rpow_nonneg (F.nonneg _) _
  map_zero := by
    rw [F.map_isZero ((padTensor_isZero_iff S zero).mpr isZero_zero)]
    exact Real.zero_rpow (inv_ne_zero (ne_of_gt hδ))
  map_one := by
    rw [F.map_equiv (padTensor_one_equiv S), F.map_one, Real.one_rpow]
  mono {X Y} hXY := Real.rpow_le_rpow (F.nonneg _) (F.mono (padTensor_mono S hXY))
    (inv_nonneg.mpr (le_of_lt hδ))
  map_mul X Y := by
    rw [F.map_equiv (padTensor_mul_equiv S X Y), F.map_mul,
        Real.mul_rpow (F.nonneg _) (F.nonneg _)]
  map_add U V := by
    classical
    let e : ℝ := F.ghzPrice S
    have he : 0 < e := hδ
    let G : SiteTensor k S → ℝ := fun X => F (padTensor S X)
    have hG_nn : ∀ X, 0 ≤ G X := fun X => F.nonneg _
    have hG_mono : ∀ {X Y}, X ≤ₜ Y → G X ≤ G Y := fun h => F.mono (padTensor_mono S h)
    have hG_equiv : ∀ {X Y}, X ≈ₜ Y → G X = G Y := fun h => le_antisymm (hG_mono h.1) (hG_mono h.2)
    have hG_mul : ∀ X Y, G (X ⊗ₛ Y) = G X * G Y := fun X Y => by
      dsimp only [G]; rw [F.map_equiv (padTensor_mul_equiv S X Y), F.map_mul]
    have hG_pow : ∀ X (n : ℕ), G (tensorPow X n) = (G X) ^ n := fun X n => by
      induction n with
      | zero =>
        have h1 : tensorPow X 0 ≈ₜ one := by
          rw [← toTQ_eq_iff, toTQ_tensorPow, pow_zero, toTQ_one]
        rw [hG_equiv h1, pow_zero]
        dsimp only [G]; rw [F.map_equiv (padTensor_one_equiv S), F.map_one]
      | succ n ih =>
        have h1 : tensorPow X (n + 1) ≈ₜ tensorPow X n ⊗ₛ X := by
          rw [← toTQ_eq_iff, toTQ_tensorPow, toTQ_mul, toTQ_tensorPow, pow_succ]
        rw [hG_equiv h1, hG_mul, ih, pow_succ]
    have hG_ghz : ∀ q : ℕ, 1 ≤ q → G (ghzTensor k Finset.univ q) = (q : ℝ) ^ e := by
      intro q hq
      have hpad : padTensor S (ghzTensor k Finset.univ q) ≈ₜ ghzTensor k S q := by
        have himg : (Finset.univ : Finset S).image Subtype.val = S := by
          ext j; simp
        simpa [himg] using padTensor_ghz_equiv (k := k) S Finset.univ q
      dsimp only [G]; rw [F.map_equiv hpad]
      have hpos : 0 < F (ghzTensor k S q) := F.pos_of_not_isZero (ghzTensor_not_isZero S hq)
      have hp := F.price_ghzTensor_eq S hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hpos]
      change (2 : ℝ) ^ (F.price (ghzTensor k S q)) = (q : ℝ) ^ e
      rw [hp, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hq_pos]
    -- Handle zero edge cases cleanly!
    by_cases hU0 : U.IsZero
    · have hUV : (U ⊕ₛ V) ≈ₜ V :=
        equiv_trans ⟨directSum_restrict_mono (zero_restrict hU0) (restrict_refl V),
          directSum_restrict_mono (zero_restrict isZero_zero) (restrict_refl V)⟩ (zero_directSum_equiv V)
      have hGU0 : G U = 0 := F.map_isZero ((padTensor_isZero_iff S U).mpr hU0)
      show (G (U ⊕ₛ V)) ^ e⁻¹ = (G U) ^ e⁻¹ + (G V) ^ e⁻¹
      rw [hG_equiv hUV, hGU0, Real.zero_rpow (inv_ne_zero (ne_of_gt he)), zero_add]
    by_cases hV0 : V.IsZero
    · have hUV : (U ⊕ₛ V) ≈ₜ U :=
        equiv_trans (directSum_comm U V)
          (equiv_trans ⟨directSum_restrict_mono (zero_restrict hV0) (restrict_refl U),
            directSum_restrict_mono (zero_restrict isZero_zero) (restrict_refl U)⟩ (zero_directSum_equiv U))
      have hGV0 : G V = 0 := F.map_isZero ((padTensor_isZero_iff S V).mpr hV0)
      show (G (U ⊕ₛ V)) ^ e⁻¹ = (G U) ^ e⁻¹ + (G V) ^ e⁻¹
      rw [hG_equiv hUV, hGV0, Real.zero_rpow (inv_ne_zero (ne_of_gt he)), add_zero]
    -- Main case: BOTH `U` and `V` are nonzero!
    set a : ℝ := (G U) ^ e⁻¹
    set b : ℝ := (G V) ^ e⁻¹
    set c : ℝ := (G (U ⊕ₛ V)) ^ e⁻¹
    have hGU_pos : 0 < G U := F.pos_of_not_isZero (fun h => hU0 ((padTensor_isZero_iff S U).mp h))
    have hGV_pos : 0 < G V := F.pos_of_not_isZero (fun h => hV0 ((padTensor_isZero_iff S V).mp h))
    have hGUV_pos : 0 < G (U ⊕ₛ V) :=
      F.pos_of_not_isZero (fun h => directSum_not_isZero_left hU0 ((padTensor_isZero_iff S _).mp h))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hGU_pos _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hGV_pos _
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hGUV_pos _
    -- Binomial block decomposition of `(U ⊕ₛ V)^⊗n` for EVERY `n ≥ 1`!
    have hblocks : ∀ n : ℕ, 1 ≤ n →
        (∀ j : Fin (n + 1),
          ((n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val)) ^ e ≤ (c ^ n) ^ e) ∧
        (c ^ n) ^ e ≤
          ∑ j : Fin (n + 1), ((n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val)) ^ e := by
      intro n hn
      let B : Fin 2 → SiteTensor k S := fun i => if i.val = 0 then U else V
      have hUV_eq : U ⊕ₛ V ≈ₜ directSumIdx B := by
        rw [← toTQ_eq_iff, toTQ_add, toTQ_directSumIdx, Fin.sum_univ_two]; rfl
      -- Group `Fin n → Fin 2` by number of `0`s (`j : Fin (n + 1)`)!
      let wt (f : Fin n → Fin 2) : Fin (n + 1) :=
        ⟨(Finset.univ.filter fun t : Fin n => f t = 0).card,
         Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
      let Fiber (j : Fin (n + 1)) := { f : Fin n → Fin 2 // wt f = j }
      have hcard_fib : ∀ j : Fin (n + 1), Fintype.card (Fiber j) = n.choose j.val := by
        intro j
        let eSet : Fiber j ≃ { A : Finset (Fin n) // A ∈ (Finset.univ : Finset (Fin n)).powersetCard j.val } :=
          { toFun := fun ⟨f, hf⟩ =>
              ⟨Finset.univ.filter (fun t => f t = 0),
               Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, congrArg Fin.val hf⟩⟩
            invFun := fun ⟨A, hA⟩ =>
              ⟨fun t => if t ∈ A then 0 else 1, Fin.ext (by
                have hfilt : Finset.univ.filter (fun t : Fin n => (if t ∈ A then (0 : Fin 2) else 1) = 0) = A := by
                  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases ht : t ∈ A
                  · rw [if_pos ht]; exact ⟨fun _ => ht, fun _ => rfl⟩
                  · rw [if_neg ht]; exact ⟨fun h => absurd (congrArg Fin.val h) (by decide), fun h => absurd h ht⟩
                dsimp only [wt]; rw [hfilt]; exact (Finset.mem_powersetCard.mp hA).2)⟩
            left_inv := fun ⟨f, _⟩ => by
              apply Subtype.ext; funext t; dsimp only
              by_cases h0 : f t = 0
              · simp [h0]
              · have h1 : f t = 1 :=
                  Fin.ext (by have := (f t).isLt; have : (f t).val ≠ 0 := fun hv => h0 (Fin.ext hv); omega)
                simp [h1]
            right_inv := fun ⟨A, _⟩ => by
              apply Subtype.ext; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases ht : t ∈ A
              · rw [if_pos ht]; exact ⟨fun _ => ht, fun _ => rfl⟩
              · rw [if_neg ht]; exact ⟨fun h => absurd (congrArg Fin.val h) (by decide), fun h => absurd h ht⟩ }
        rw [Fintype.card_congr eSet, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
      -- Each `f : Fiber j` satisfies `tensorProdIdx (B ∘ f) ≈ₜ tensorPow U j ⊗ₛ tensorPow V (n - j)`!
      let blk (j : Fin (n + 1)) : SiteTensor k S :=
        ghzTensor k Finset.univ (n.choose j.val) ⊗ₛ (tensorPow U j.val ⊗ₛ tensorPow V (n - j.val))
      have hpow_equiv : tensorPow (U ⊕ₛ V) n ≈ₜ directSumIdx blk := by
        rw [← toTQ_eq_iff, toTQ_tensorPow, toTQ_eq_iff.mpr hUV_eq, ← toTQ_tensorPow]
        have hpow_idx : toTQ (tensorPow (directSumIdx B) n) =
            toTQ (tensorProdIdx fun _ : Fin n => directSumIdx B) := by
          rw [toTQ_tensorPow, toTQ_tensorProdIdx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hdist := tensorProdIdx_directSumIdx_equiv (n := n) B
        rw [hpow_idx, toTQ_eq_iff.mpr hdist, toTQ_directSumIdx, toTQ_directSumIdx]
        let eTot : (Σ j : Fin (n + 1), Fiber j) ≃ (Fin n → Fin 2) :=
          { toFun := fun s => s.2.1
            invFun := fun f => ⟨wt f, ⟨f, rfl⟩⟩
            left_inv := fun ⟨j, ⟨f, hf⟩⟩ => by subst hf; rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_equiv eTot _ _ (fun _ => rfl), Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfib_eq : ∀ f : Fiber j,
            toTQ (tensorProdIdx (fun t => B (f.1 t))) =
            toTQ (tensorPow U j.val ⊗ₛ tensorPow V (n - j.val)) := by
          intro ⟨f, hf⟩
          rw [toTQ_tensorProdIdx, toTQ_mul, toTQ_tensorPow, toTQ_tensorPow]
          let S0 : Finset (Fin n) := Finset.univ.filter fun t => f t = 0
          have hS0 : S0.card = j.val := congrArg Fin.val hf
          have hS1 : S0ᶜ.card = n - j.val := by
            rw [Finset.card_compl, Fintype.card_fin, hS0]
          rw [← Finset.prod_mul_prod_compl S0]
          congr 1
          · have h1 : ∏ t ∈ S0, toTQ (B (f t)) = ∏ _t ∈ S0, toTQ U :=
              Finset.prod_congr rfl fun t ht => by
                have h0 : f t = 0 := (Finset.mem_filter.mp ht).2
                simp [B, h0]
            rw [h1, Finset.prod_const, hS0]
          · have h2 : ∏ t ∈ S0ᶜ, toTQ (B (f t)) = ∏ _t ∈ S0ᶜ, toTQ V :=
              Finset.prod_congr rfl fun t ht => by
                have h0 : f t ≠ 0 := by simpa [S0] using ht
                have h1 : (f t).val ≠ 0 := fun h => h0 (Fin.ext h)
                dsimp only [B]; rw [if_neg h1]
            rw [h2, Finset.prod_const, hS1]
        simp_rw [eTot, Equiv.coe_fn_mk, hfib_eq]
        rw [Finset.sum_const, Finset.card_univ, hcard_fib j, nsmul_eq_mul,
            ← toTQ_ghzUniv, ← toTQ_mul]
      have hG_blk : ∀ j : Fin (n + 1),
          G (blk j) = ((n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val)) ^ e := by
        intro j
        have hch : 1 ≤ n.choose j.val := Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
        dsimp only [blk]
        rw [hG_mul, hG_mul, hG_ghz _ hch, hG_pow, hG_pow]
        have hae : (a ^ j.val) ^ e = (G U) ^ j.val := by
          dsimp only [a]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hGU_pos),
              ← Real.rpow_mul (le_of_lt hGU_pos),
              show e⁻¹ * (j.val : ℝ) * e = (j.val : ℝ) by field_simp [ne_of_gt he],
              Real.rpow_natCast]
        have hbe : (b ^ (n - j.val)) ^ e = (G V) ^ (n - j.val) := by
          dsimp only [b]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hGV_pos),
              ← Real.rpow_mul (le_of_lt hGV_pos),
              show e⁻¹ * ((n - j.val : ℕ) : ℝ) * e = ((n - j.val : ℕ) : ℝ) by field_simp [ne_of_gt he],
              Real.rpow_natCast]
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), hae, hbe]
        ring
      have hG_cn : G (tensorPow (U ⊕ₛ V) n) = (c ^ n) ^ e := by
        rw [hG_pow]; symm
        dsimp only [c]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hGUV_pos),
            ← Real.rpow_mul (le_of_lt hGUV_pos),
            show e⁻¹ * (n : ℝ) * e = (n : ℝ) by field_simp [ne_of_gt he],
            Real.rpow_natCast]
      constructor
      · intro j
        rw [← hG_blk j, ← hG_cn, hG_equiv hpow_equiv]
        exact hG_mono (restrict_directSumIdx_single blk j)
      · rw [← hG_cn, hG_equiv hpow_equiv]
        have hsum_le := map_padTensor_directSumIdx_le F S blk
        refine le_trans hsum_le (le_of_eq ?_)
        refine Finset.sum_congr rfl fun j _ => hG_blk j
    -- Squeeze `c = a + b` by taking `n → ∞`!
    show c = a + b
    have hterm_sum : ∀ n : ℕ,
        ∑ j : Fin (n + 1), (n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val) = (a + b) ^ n := by
      intro n
      rw [add_pow, Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ) * a ^ j * b ^ (n - j))]
      refine Finset.sum_congr rfl fun j _ => by ring
    apply le_antisymm
    · -- Prove `c ≤ a + b`: for every `n ≥ 1`, `c^n ≤ (n + 1)^(1/e) * (a + b)^n`!
      by_contra hgt; push Not at hgt
      set α : ℝ := (a + b) / c
      have hα0 : 0 ≤ α := by positivity
      have hα1 : α < 1 := (div_lt_one hc_pos).mpr hgt
      -- Pick `K : ℕ` with `1 / e ≤ K`, so `(n + 1)^(1/e) ≤ (n + 1)^K`, then use `exists_poly_mul_pow_lt_one`!
      obtain ⟨K, hK⟩ := exists_nat_gt e⁻¹
      obtain ⟨n, hn1, hdom⟩ := exists_poly_mul_pow_lt_one K hα0 hα1
      have hup := (hblocks n hn1).2
      have hle_sum : ∀ j : Fin (n + 1),
          (n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val) ≤ (a + b) ^ n := fun j => by
        rw [← hterm_sum n]
        exact Finset.single_le_sum
          (f := fun i : Fin (n + 1) => (n.choose i.val : ℝ) * a ^ i.val * b ^ (n - i.val))
          (fun i _ => by positivity) (Finset.mem_univ j)
      have hsum_bd : (c ^ n) ^ e ≤ ((n + 1 : ℕ) : ℝ) * ((a + b) ^ n) ^ e := by
        calc
          (c ^ n) ^ e ≤ ∑ j : Fin (n + 1), ((n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val)) ^ e := hup
          _ ≤ ∑ _j : Fin (n + 1), ((a + b) ^ n) ^ e :=
              Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (by positivity) (hle_sum j) (le_of_lt he)
          _ = ((n + 1 : ℕ) : ℝ) * ((a + b) ^ n) ^ e := by simp
      have hrpow_bd := Real.rpow_le_rpow (by positivity) hsum_bd (inv_nonneg.mpr (le_of_lt he))
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt he), Real.rpow_one,
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt he), Real.rpow_one] at hrpow_bd
      have hpowK : ((n + 1 : ℕ) : ℝ) ^ e⁻¹ ≤ ((n + 1 : ℕ) : ℝ) ^ K := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1)) (le_of_lt hK)
      have hcn_pos : 0 < c ^ n := pow_pos hc_pos n
      have h1 : c ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ K * (a + b) ^ n :=
        le_trans hrpow_bd (mul_le_mul_of_nonneg_right hpowK (by positivity))
      have h2 : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ K * α ^ n := by
        have hα_eq : α ^ n = (a + b) ^ n / c ^ n := div_pow _ _ _
        rw [hα_eq, mul_div_assoc', le_div_iff₀ hcn_pos, one_mul]; exact h1
      linarith
    · -- Prove `a + b ≤ c`: for every `n ≥ 1`, `(a + b)^n ≤ (n + 1) * c^n`!
      by_contra hlt; push Not at hlt
      set α : ℝ := c / (a + b)
      have hα0 : 0 ≤ α := by positivity
      have hα1 : α < 1 := (div_lt_one (by positivity)).mpr hlt
      obtain ⟨n, hn1, hdom⟩ := exists_poly_mul_pow_lt_one 1 hα0 hα1
      have hlow := (hblocks n hn1).1
      have hterm_le : ∀ j : Fin (n + 1),
          (n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val) ≤ c ^ n := by
        intro j
        have h1 := Real.rpow_le_rpow (by positivity) (hlow j) (inv_nonneg.mpr (le_of_lt he))
        rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt he), Real.rpow_one,
             ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt he), Real.rpow_one] at h1
      have hsum_bd : (a + b) ^ n ≤ ((n + 1 : ℕ) : ℝ) * c ^ n := by
        rw [← hterm_sum n]
        calc
          ∑ j : Fin (n + 1), (n.choose j.val : ℝ) * a ^ j.val * b ^ (n - j.val)
            ≤ ∑ _j : Fin (n + 1), c ^ n := Finset.sum_le_sum fun j _ => hterm_le j
          _ = ((n + 1 : ℕ) : ℝ) * c ^ n := by simp
      have habn_pos : 0 < (a + b) ^ n := pow_pos (by positivity) n
      have h2 : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 1 * α ^ n := by
        rw [pow_one]
        have hα_eq : α ^ n = c ^ n / (a + b) ^ n := div_pow _ _ _
        rw [hα_eq, mul_div_assoc', le_div_iff₀ habn_pos, one_mul]; exact hsum_bd
      linarith

theorem spectralPoint_restrict_subset_ghzPrice (F : SpectralPoint k J) (S : Finset J) [Nonempty S]
    (hδ : 0 < F.ghzPrice S) (A : Finset S) :
    (spectralPoint_restrict_subset F S hδ).ghzPrice A =
      F.ghzPrice (A.image Subtype.val) / F.ghzPrice S := by
  unfold SpectralPoint.ghzPrice SpectralPoint.price spectralPoint_restrict_subset
  dsimp only
  rw [F.map_equiv (padTensor_ghz_equiv S A 2),
      Real.logb_rpow_eq_mul_logb_of_pos (F.pos_of_not_isZero (ghzTensor_not_isZero _ (by norm_num))),
      div_eq_inv_mul]
  rfl

theorem spectralPoint_restrict_subset_wireDist (F : SpectralPoint k J) (S : Finset J) [Nonempty S]
    (hδ : 0 < F.ghzPrice S) (a b : S) :
    (spectralPoint_restrict_subset F S hδ).wireDist a b =
      F.wireDist a.1 b.1 / F.ghzPrice S := by
  unfold SpectralPoint.wireDist wireTensor
  have h1 := spectralPoint_restrict_subset_ghzPrice F S hδ {a, b}
  have himg : ({a, b} : Finset S).image Subtype.val = {a.1, b.1} := by simp
  rwa [himg] at h1

end SubsetNormalization

end LaminarCroftonStrassen

end HyperbolicTensorSpectrum
