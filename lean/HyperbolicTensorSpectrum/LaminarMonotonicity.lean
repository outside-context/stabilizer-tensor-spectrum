import HyperbolicTensorSpectrum.LaminarDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Multinomial Type-Gap Monotonicity for Weighted Laminar Split Functionals

Proves the **Laminar Monotonicity Theorem** over EVERY field `k`:

Given a valid covering binary laminar tree `T : LamTree J` (`2 ≤ Fintype.card J`), a finite family
of proper subtree paths `paths : Fin L → SubtreePath T` (`Crosses (paths ℓ).target.leaves univ`)
with nonnegative weights `w : Fin L → ℝ` summing to `1`, define on any shared-index monomial
`M = ⨂_{α : Fin H} Δ_{S α}(q α)` (`|S α| ≥ 2`, `q α > 0`):
$$f(M) := \prod_{\ell : \mathrm{Fin}\ L} r_{\mathrm{paths}\ \ell}(M)^{w_\ell}.$$

**Headline Theorem (`laminar_monomial_sum_mono`)**:
If two finite direct sums of shared-index monomials satisfy
$$\bigoplus_{i : \mathrm{Fin}\ p} M_i \;\le_t\; \bigoplus_{j : \mathrm{Fin}\ s} N_j$$
in `SiteTensor k J`, then
$$\sum_{i : \mathrm{Fin}\ p} f(M_i) \;\le\; \sum_{j : \mathrm{Fin}\ s} f(N_j)!$$
-/

open scoped BigOperators
open HyperbolicTensorSpectrum.LaminarWeights
open HyperbolicTensorSpectrum.SiteTensor
open HyperbolicTensorSpectrum.LaminarDecomposition

namespace HyperbolicTensorSpectrum

namespace LaminarMonotonicity

/-! ### 1. General Site-Bijection Equivalence & Indexed Direct Sum / Tensor Product -/

section IndexedOps

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]

/-- Any sitewise family of index bijections preserving coefficients yields tensor equivalence `X ≈ₜ Y`. -/
theorem equiv_of_siteBijection {X Y : SiteTensor k J}
    (e : ∀ j : J, Fin (X.dims j) ≃ Fin (Y.dims j))
    (hcoeff : ∀ idx : ∀ j : J, Fin (X.dims j),
      X.coeff idx = Y.coeff (fun j => e j (idx j))) :
    X ≈ₜ Y := by
  constructor
  · refine ⟨fun j r c => if c = e j r then 1 else 0, fun idx => ?_⟩
    rw [Finset.sum_eq_single (fun j => e j (idx j))]
    · simp [hcoeff idx]
    · intro idx' _ hne
      have hex : ∃ j₀ : J, idx' j₀ ≠ e j₀ (idx j₀) := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      have h0 : (∏ j : J, if idx' j = e j (idx j) then (1 : k) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun j r c => if c = (e j).symm r then 1 else 0, fun idx => ?_⟩
    rw [Finset.sum_eq_single (fun j => (e j).symm (idx j))]
    · have h1 := hcoeff (fun j => (e j).symm (idx j))
      simp only [Equiv.apply_symm_apply] at h1
      simp [h1]
    · intro idx' _ hne
      have hex : ∃ j₀ : J, idx' j₀ ≠ (e j₀).symm (idx j₀) := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      have h0 : (∏ j : J, if idx' j = (e j).symm (idx j) then (1 : k) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Canonical site equivalence for an indexed direct sum `⨁_{i : ι} Ts i`. -/
noncomputable def sumSiteEquiv {ι : Type*} [Fintype ι] (Ts : ι → SiteTensor k J) (j : J) :
    (Σ i : ι, Fin ((Ts i).dims j)) ≃ Fin (Fintype.card (Σ i : ι, Fin ((Ts i).dims j))) :=
  Fintype.equivFin _

/-- Indexed direct sum `⨁_{i : ι} Ts i` in `SiteTensor k J`. -/
noncomputable def directSumIdx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ts : ι → SiteTensor k J) : SiteTensor k J where
  dims j := Fintype.card (Σ i : ι, Fin ((Ts i).dims j))
  coeff idx :=
    ∑ i : ι,
      if h : ∀ j : J, ((sumSiteEquiv Ts j).symm (idx j)).1 = i then
        (Ts i).coeff (fun j => (h j) ▸ ((sumSiteEquiv Ts j).symm (idx j)).2)
      else 0

/-- Canonical site equivalence for an indexed tensor product `⨂_{t : ι} Ts t`. -/
noncomputable def prodSiteEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (Ts : ι → SiteTensor k J) (j : J) :
    (∀ t : ι, Fin ((Ts t).dims j)) ≃ Fin (Fintype.card (∀ t : ι, Fin ((Ts t).dims j))) :=
  Fintype.equivFin _

/-- Indexed tensor product `⨂_{t : ι} Ts t` in `SiteTensor k J`. -/
noncomputable def tensorProdIdx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ts : ι → SiteTensor k J) : SiteTensor k J where
  dims j := Fintype.card (∀ t : ι, Fin ((Ts t).dims j))
  coeff idx := ∏ t : ι, (Ts t).coeff (fun j => ((prodSiteEquiv Ts j).symm (idx j)) t)

private theorem sigma_cast_snd {α : Type*} {β : α → Type*} {p : Σ a, β a} {a : α} {v : β a}
    (hp : p = ⟨a, v⟩) (h1 : p.1 = a) : h1 ▸ p.2 = v := by
  subst hp; rfl

private theorem sigma_mk_cast_snd {α : Type*} {β : α → Type*} (p : Σ a, β a) {a : α}
    (h1 : p.1 = a) : (⟨a, h1 ▸ p.2⟩ : Σ a, β a) = p := by
  rcases p with ⟨a', v'⟩; dsimp only at h1; subst h1; rfl

private theorem sigma_rec_apply {α : Type*} {β γ : α → Type*} {δ : Type*}
    (f : ∀ a, β a → γ a → δ) {p : Σ a, β a} {q : Σ a, γ a} {a : α} {v : γ a}
    (hp1 : p.1 = a) (hq : q = ⟨a, v⟩) (heq : p.1 = q.1) :
    f p.1 p.2 (heq ▸ q.2) = f a (hp1 ▸ p.2) v := by
  rcases p with ⟨pa, pb⟩; subst hq; dsimp only at hp1; subst hp1; rfl

/-- Restriction `X ≤ₜ directSumIdx Ts` splits `X` into a same-dimension sum `∑ i, D i`
where each `D i ≤ₜ Ts i`! -/
theorem restrict_directSumIdx_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : SiteTensor k J} {Ts : ι → SiteTensor k J} (h : X ≤ₜ directSumIdx Ts) :
    ∃ (D : ι → SiteTensor k J) (hdims : ∀ i, (D i).dims = X.dims),
      (∀ i, D i ≤ₜ Ts i) ∧
      (∀ idx : ∀ j : J, Fin (X.dims j),
        X.coeff idx = ∑ i : ι, (D i).coeff (fun j => hdims i ▸ idx j)) := by
  classical
  rcases h with ⟨A, hA⟩
  let D : ι → SiteTensor k J := fun i =>
    { dims := X.dims
      coeff := fun idx =>
        ∑ idx' : (∀ j : J, Fin ((Ts i).dims j)),
          (∏ j : J, A j (idx j) (sumSiteEquiv Ts j ⟨i, idx' j⟩)) * (Ts i).coeff idx' }
  refine ⟨D, fun _ => rfl, ?_, ?_⟩
  · intro i
    refine ⟨fun j r c => A j r (sumSiteEquiv Ts j ⟨i, c⟩), fun idx => rfl⟩
  · intro idx
    rw [hA idx]
    simp only [directSumIdx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [D]
    let embed : (∀ j : J, Fin ((Ts i).dims j)) → (∀ j : J, Fin ((directSumIdx Ts).dims j)) :=
      fun u j => sumSiteEquiv Ts j ⟨i, u j⟩
    have hembed_inj : Function.Injective embed := by
      intro u₁ u₂ heq; funext j
      exact eq_of_heq (Sigma.mk.inj_iff.mp ((sumSiteEquiv Ts j).injective (congrFun heq j))).2
    have hsub :
        (∑ idx' ∈ Finset.univ.image embed,
          (∏ j : J, A j (idx j) (idx' j)) *
            if h : ∀ j : J, ((sumSiteEquiv Ts j).symm (idx' j)).1 = i then
              (Ts i).coeff (fun j => (h j) ▸ ((sumSiteEquiv Ts j).symm (idx' j)).2)
            else 0) =
        ∑ idx' : (∀ j : J, Fin ((directSumIdx Ts).dims j)),
          (∏ j : J, A j (idx j) (idx' j)) *
            if h : ∀ j : J, ((sumSiteEquiv Ts j).symm (idx' j)).1 = i then
              (Ts i).coeff (fun j => (h j) ▸ ((sumSiteEquiv Ts j).symm (idx' j)).2)
            else 0 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun idx' _ hnot => ?_
      by_cases htag : ∀ j : J, ((sumSiteEquiv Ts j).symm (idx' j)).1 = i
      · exfalso; apply hnot; rw [Finset.mem_image]
        refine ⟨fun j => (htag j) ▸ ((sumSiteEquiv Ts j).symm (idx' j)).2, Finset.mem_univ _, ?_⟩
        funext j; dsimp only [embed]
        rw [sigma_mk_cast_snd _ (htag j)]
        exact (sumSiteEquiv Ts j).apply_symm_apply (idx' j)
      · rw [dif_neg htag, mul_zero]
    change (∑ idx' : (∀ j : J, Fin ((directSumIdx Ts).dims j)),
      (∏ j : J, A j (idx j) (idx' j)) *
        if h : ∀ j : J, ((sumSiteEquiv Ts j).symm (idx' j)).1 = i then
          (Ts i).coeff (fun j => (h j) ▸ ((sumSiteEquiv Ts j).symm (idx' j)).2)
        else 0) = _
    rw [← hsub, Finset.sum_image (fun _ _ _ _ h => hembed_inj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have htag : ∀ j : J, ((sumSiteEquiv Ts j).symm (embed u j)).1 = i := fun j => by simp [embed]
    rw [dif_pos htag]
    congr 2; funext j
    exact sigma_cast_snd (by simp [embed]) (htag j)

/-- Monotonicity of `directSumIdx` under pointwise restriction. -/
theorem directSumIdx_restrict_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xs Ys : ι → SiteTensor k J} (h : ∀ i, Xs i ≤ₜ Ys i) :
    directSumIdx Xs ≤ₜ directSumIdx Ys := by
  classical
  choose A hA using h
  refine ⟨fun j r c =>
    let pr := (sumSiteEquiv Xs j).symm r
    let pc := (sumSiteEquiv Ys j).symm c
    if heq : pr.1 = pc.1 then A pr.1 j pr.2 (heq ▸ pc.2) else 0, fun idx => ?_⟩
  simp only [directSumIdx]
  have hterm : ∀ i : ι,
      (if htag : ∀ j : J, ((sumSiteEquiv Xs j).symm (idx j)).1 = i then
        (Xs i).coeff (fun j => (htag j) ▸ ((sumSiteEquiv Xs j).symm (idx j)).2) else 0) =
      ∑ idx' : (∀ j : J, Fin ((directSumIdx Ys).dims j)),
        (∏ j : J,
          if heq : ((sumSiteEquiv Xs j).symm (idx j)).1 = ((sumSiteEquiv Ys j).symm (idx' j)).1 then
            A ((sumSiteEquiv Xs j).symm (idx j)).1 j ((sumSiteEquiv Xs j).symm (idx j)).2
              (heq ▸ ((sumSiteEquiv Ys j).symm (idx' j)).2)
          else 0) *
        (if htag' : ∀ j : J, ((sumSiteEquiv Ys j).symm (idx' j)).1 = i then
          (Ys i).coeff (fun j => (htag' j) ▸ ((sumSiteEquiv Ys j).symm (idx' j)).2) else 0) := by
    intro i
    by_cases htag : ∀ j : J, ((sumSiteEquiv Xs j).symm (idx j)).1 = i
    · rw [dif_pos htag, hA i]
      let embed : (∀ j : J, Fin ((Ys i).dims j)) → (∀ j : J, Fin ((directSumIdx Ys).dims j)) :=
        fun u j => sumSiteEquiv Ys j ⟨i, u j⟩
      have hembed_inj : Function.Injective embed := by
        intro u₁ u₂ heq; funext j
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((sumSiteEquiv Ys j).injective (congrFun heq j))).2
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hembed_inj h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have htag' : ∀ j : J, ((sumSiteEquiv Ys j).symm (embed u j)).1 = i := fun j => by simp [embed]
        rw [dif_pos htag']
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : ((sumSiteEquiv Xs j).symm (idx j)).1 = ((sumSiteEquiv Ys j).symm (embed u j)).1 := by
            rw [htag j, htag' j]
          rw [dif_pos h1]
          exact sigma_rec_apply (fun a => A a j) (htag j) (by simp [embed]) h1
        · congr 1; funext j
          exact sigma_cast_snd (by simp [embed]) (htag' j)
      · intro idx' _ hnot
        by_cases htag' : ∀ j : J, ((sumSiteEquiv Ys j).symm (idx' j)).1 = i
        · exfalso; apply hnot; rw [Finset.mem_image]
          refine ⟨fun j => (htag' j) ▸ ((sumSiteEquiv Ys j).symm (idx' j)).2, Finset.mem_univ _, ?_⟩
          funext j; dsimp only [embed]
          rw [sigma_mk_cast_snd _ (htag' j)]
          exact (sumSiteEquiv Ys j).apply_symm_apply (idx' j)
        · rw [dif_neg htag', mul_zero]
    · rw [dif_neg htag]
      symm
      refine Finset.sum_eq_zero fun idx' _ => ?_
      by_cases htag' : ∀ j : J, ((sumSiteEquiv Ys j).symm (idx' j)).1 = i
      · push_neg at htag
        rcases htag with ⟨j₀, hj₀⟩
        have hzero : ∏ j : J,
            (if heq : ((sumSiteEquiv Xs j).symm (idx j)).1 = ((sumSiteEquiv Ys j).symm (idx' j)).1 then
              A ((sumSiteEquiv Xs j).symm (idx j)).1 j ((sumSiteEquiv Xs j).symm (idx j)).2
                (heq ▸ ((sumSiteEquiv Ys j).symm (idx' j)).2)
            else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          have hne : ((sumSiteEquiv Xs j₀).symm (idx j₀)).1 ≠ ((sumSiteEquiv Ys j₀).symm (idx' j₀)).1 := by
            rw [htag' j₀]; exact hj₀
          rw [dif_neg hne]
        rw [hzero, zero_mul]
      · rw [dif_neg htag', mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  rw [← Finset.mul_sum]

/-- Projecting onto a single block `i₀` of a direct sum: `Ts i₀ ≤ₜ directSumIdx Ts` (`[Nonempty J]`). -/
theorem restrict_directSumIdx_single [Nonempty J] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ts : ι → SiteTensor k J) (i₀ : ι) :
    Ts i₀ ≤ₜ directSumIdx Ts := by
  classical
  refine ⟨fun j r c => if c = sumSiteEquiv Ts j ⟨i₀, r⟩ then 1 else 0, fun idx => ?_⟩
  let idx₀ : ∀ j : J, Fin ((directSumIdx Ts).dims j) := fun j => sumSiteEquiv Ts j ⟨i₀, idx j⟩
  rw [Finset.sum_eq_single idx₀]
  · have hprod : (∏ j : J, if idx₀ j = sumSiteEquiv Ts j ⟨i₀, idx j⟩ then (1 : k) else 0) = 1 :=
      Finset.prod_eq_one fun j _ => if_pos rfl
    rw [hprod, one_mul]
    simp only [directSumIdx]
    rw [Finset.sum_eq_single i₀]
    · have htag : ∀ j : J, ((sumSiteEquiv Ts j).symm (idx₀ j)).1 = i₀ := fun j => by simp [idx₀]
      rw [dif_pos htag]
      congr 1; funext j
      exact (sigma_cast_snd (by simp [idx₀]) (htag j)).symm
    · intro i _ hne
      have hnt : ¬ ∀ j : J, ((sumSiteEquiv Ts j).symm (idx₀ j)).1 = i := by
        intro htag
        obtain ⟨j₀⟩ := ‹Nonempty J›
        have h1 := htag j₀
        simp only [idx₀, Equiv.symm_apply_apply] at h1
        exact hne h1.symm
      rw [dif_neg hnt]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · intro idx' _ hne
    have hex : ∃ j₀ : J, idx' j₀ ≠ idx₀ j₀ := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hprod : (∏ j : J, if idx' j = sumSiteEquiv Ts j ⟨i₀, idx j⟩ then (1 : k) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [idx₀, hj₀])
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx₀) h

/-- Monotonicity of `tensorProdIdx` under pointwise restriction! -/
theorem tensorProdIdx_restrict_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Xs Ys : ι → SiteTensor k J} (h : ∀ t, Xs t ≤ₜ Ys t) :
    tensorProdIdx Xs ≤ₜ tensorProdIdx Ys := by
  classical
  choose A hA using h
  refine ⟨fun j r c =>
    ∏ t : ι, A t j (((prodSiteEquiv Xs j).symm r) t) (((prodSiteEquiv Ys j).symm c) t), fun idx => ?_⟩
  simp only [tensorProdIdx]
  simp_rw [hA]
  -- Swap product over `t : ι` and sum over `u : ∀ j, Fin ((Ys t).dims j)`!
  rw [Fintype.prod_sum]
  let eIdx : (∀ t : ι, ∀ j : J, Fin ((Ys t).dims j)) ≃ (∀ j : J, Fin ((tensorProdIdx Ys).dims j)) :=
    { toFun := fun f j => prodSiteEquiv Ys j (fun t => f t j)
      invFun := fun g t j => ((prodSiteEquiv Ys j).symm (g j)) t
      left_inv := fun f => by funext t j; simp
      right_inv := fun g => by funext j; exact (prodSiteEquiv Ys j).apply_symm_apply (g j) }
  refine Fintype.sum_equiv eIdx _ _ fun f => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ => ?_
    change A t j (((prodSiteEquiv Xs j).symm (idx j)) t) (f t j) =
      A t j (((prodSiteEquiv Xs j).symm (idx j)) t) (((prodSiteEquiv Ys j).symm (prodSiteEquiv Ys j (fun t' => f t' j))) t)
    rw [(prodSiteEquiv Ys j).symm_apply_apply]
  · refine Finset.prod_congr rfl fun t _ => ?_
    congr 1; funext j
    change f t j = ((prodSiteEquiv Ys j).symm (prodSiteEquiv Ys j (fun t' => f t' j))) t
    rw [(prodSiteEquiv Ys j).symm_apply_apply]

/-- Reindexing a `tensorProdIdx` along a bijection `e : ι₁ ≃ ι₂` gives an equivalent tensor. -/
theorem tensorProdIdx_reindex_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (Ts : ι₂ → SiteTensor k J) :
    tensorProdIdx (fun t => Ts (e t)) ≈ₜ tensorProdIdx Ts := by
  let ePi (j : J) : (∀ t : ι₁, Fin ((Ts (e t)).dims j)) ≃ (∀ t : ι₂, Fin ((Ts t).dims j)) :=
    { toFun := fun f t₂ => Fin.cast (by simp) (f (e.symm t₂))
      invFun := fun g t₁ => g (e t₁)
      left_inv := fun f => by
        funext t₁; apply Fin.ext
        change (f (e.symm (e t₁))).val = (f t₁).val
        rw [e.symm_apply_apply]
      right_inv := fun g => by
        funext t₂; apply Fin.ext
        change (g (e (e.symm t₂))).val = (g t₂).val
        rw [e.apply_symm_apply] }
  let eSite (j : J) :
      Fin ((tensorProdIdx (fun t => Ts (e t))).dims j) ≃ Fin ((tensorProdIdx Ts).dims j) :=
    (prodSiteEquiv (fun t => Ts (e t)) j).symm.trans ((ePi j).trans (prodSiteEquiv Ts j))
  refine equiv_of_siteBijection eSite fun idx => ?_
  change (∏ t : ι₁, (Ts (e t)).coeff (fun j => ((prodSiteEquiv (fun t => Ts (e t)) j).symm (idx j)) t)) =
    ∏ t : ι₂, (Ts t).coeff (fun j => ((prodSiteEquiv Ts j).symm (eSite j (idx j))) t)
  refine Fintype.prod_equiv e _ _ fun t => ?_
  congr 1; funext j
  have h1 : (prodSiteEquiv Ts j).symm (eSite j (idx j)) =
      ePi j ((prodSiteEquiv (fun t => Ts (e t)) j).symm (idx j)) := by
    dsimp only [eSite, Equiv.trans_apply]
    exact (prodSiteEquiv Ts j).symm_apply_apply _
  rw [h1]
  apply Fin.ext
  change ((prodSiteEquiv (fun t => Ts (e t)) j).symm (idx j) t).val =
    ((prodSiteEquiv (fun t => Ts (e t)) j).symm (idx j) (e.symm (e t))).val
  rw [e.symm_apply_apply]

/-- Reindexing a `directSumIdx` along a bijection `e : ι₁ ≃ ι₂` gives an equivalent tensor. -/
theorem directSumIdx_reindex_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (Ts : ι₂ → SiteTensor k J) :
    directSumIdx (fun i => Ts (e i)) ≈ₜ directSumIdx Ts := by
  let eSite : ∀ j : J,
      Fin ((directSumIdx (fun i => Ts (e i))).dims j) ≃ Fin ((directSumIdx Ts).dims j) :=
    fun j =>
      (sumSiteEquiv (fun i => Ts (e i)) j).symm.trans
        ((Equiv.sigmaCongrLeft (β := fun i => Fin ((Ts i).dims j)) e).trans (sumSiteEquiv Ts j))
  refine equiv_of_siteBijection eSite fun idx => ?_
  have heSite : ∀ j : J,
      (sumSiteEquiv Ts j).symm (eSite j (idx j)) =
      Equiv.sigmaCongrLeft (β := fun i => Fin ((Ts i).dims j)) e
        ((sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j)) := fun j => by
    dsimp only [eSite, Equiv.trans_apply]
    exact (sumSiteEquiv Ts j).symm_apply_apply _
  change (∑ i : ι₁,
      if h : ∀ j : J, ((sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j)).1 = i then
        (Ts (e i)).coeff (fun j => (h j) ▸ ((sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j)).2)
      else 0) =
    ∑ i' : ι₂,
      if h' : ∀ j : J, ((sumSiteEquiv Ts j).symm (eSite j (idx j))).1 = i' then
        (Ts i').coeff (fun j => (h' j) ▸ ((sumSiteEquiv Ts j).symm (eSite j (idx j))).2)
      else 0
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hiff :
      (∀ j : J, ((sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j)).1 = i) ↔
      (∀ j : J, ((sumSiteEquiv Ts j).symm (eSite j (idx j))).1 = e i) := by
    constructor
    · intro h j; rw [heSite j]; simp [h j]
    · intro h j; have hj := h j; rw [heSite j] at hj; exact e.injective (by simpa using hj)
  by_cases h : ∀ j : J, ((sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j)).1 = i
  · rw [dif_pos h, dif_pos (hiff.mp h)]
    congr 1; funext j
    have h1 : (sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j) =
        ⟨i, (h j) ▸ ((sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j)).2⟩ :=
      (sigma_mk_cast_snd _ (h j)).symm
    have h2 : (sumSiteEquiv Ts j).symm (eSite j (idx j)) =
        ⟨e i, (h j) ▸ ((sumSiteEquiv (fun i => Ts (e i)) j).symm (idx j)).2⟩ :=
      (heSite j).trans (congrArg (Equiv.sigmaCongrLeft (β := fun i => Fin ((Ts i).dims j)) e) h1)
    exact (sigma_cast_snd h2 (hiff.mp h j)).symm
  · rw [dif_neg h, dif_neg (fun h' => h (hiff.mpr h'))]

/-- Distributivity of `tensorProdIdx` over `directSumIdx`:
`⨂_{t : Fin n} (⨁_{i : ι} Ts i) ≈ₜ ⨁_{f : Fin n → ι} (⨂_{t : Fin n} Ts (f t))`! -/
theorem tensorProdIdx_directSumIdx_equiv [Nonempty J] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ts : ι → SiteTensor k J) :
    tensorProdIdx (fun _ : Fin n => directSumIdx Ts) ≈ₜ
      directSumIdx (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) := by
  classical
  -- Exact sitewise bijection via `Equiv.piSigmaEquiv`!
  let eRaw (j : J) :
      (Fin n → Σ i : ι, Fin ((Ts i).dims j)) ≃
      (Σ f : Fin n → ι, ∀ t : Fin n, Fin ((Ts (f t)).dims j)) :=
    { toFun := fun g => ⟨fun t => (g t).1, fun t => (g t).2⟩
      invFun := fun p t => ⟨p.1 t, p.2 t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eSite (j : J) :
      Fin ((tensorProdIdx (fun _ : Fin n => directSumIdx Ts)).dims j) ≃
      Fin ((directSumIdx (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t)))).dims j) :=
    (prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm.trans
      ((Equiv.piCongrRight (fun _ => (sumSiteEquiv Ts j).symm)).trans
        ((eRaw j).trans
          ((Equiv.sigmaCongrRight (fun (f : Fin n → ι) => prodSiteEquiv (fun t => Ts (f t)) j)).trans
            (sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j))))
  refine equiv_of_siteBijection eSite fun idx => ?_
  have heSite : ∀ j : J,
      (sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm (eSite j (idx j)) =
      Equiv.sigmaCongrRight (fun (f : Fin n → ι) => prodSiteEquiv (fun t => Ts (f t)) j)
        (eRaw j (Equiv.piCongrRight (fun _ => (sumSiteEquiv Ts j).symm)
          ((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)))) := fun j => by
    dsimp only [eSite, Equiv.trans_apply]
    exact (sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm_apply_apply _
  change (∏ t : Fin n, ∑ i : ι,
      if ht : ∀ j : J, ((sumSiteEquiv Ts j).symm (((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)) t)).1 = i then
        (Ts i).coeff (fun j => (ht j) ▸ ((sumSiteEquiv Ts j).symm (((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)) t)).2)
      else 0) =
    ∑ f : Fin n → ι,
      if hf : ∀ j : J, ((sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm (eSite j (idx j))).1 = f then
        ∏ t : Fin n, (Ts (f t)).coeff (fun j =>
          ((prodSiteEquiv (fun t => Ts (f t)) j).symm
            ((hf j) ▸ ((sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm (eSite j (idx j))).2)) t)
      else 0
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hiff :
      (∀ t : Fin n, ∀ j : J, ((sumSiteEquiv Ts j).symm (((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)) t)).1 = f t) ↔
      (∀ j : J, ((sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm (eSite j (idx j))).1 = f) := by
    constructor
    · intro h j; rw [heSite j]; funext t; exact h t j
    · intro h t j; have hj := h j; rw [heSite j] at hj; exact congrFun hj t
  by_cases hall : ∀ j : J, ((sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm (eSite j (idx j))).1 = f
  · rw [dif_pos hall]
    have ht : ∀ t : Fin n, ∀ j : J,
        ((sumSiteEquiv Ts j).symm (((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)) t)).1 = f t := hiff.mpr hall
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [dif_pos (ht t)]
    congr 1; funext j
    have h2 : (sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm (eSite j (idx j)) =
        ⟨f, prodSiteEquiv (fun t => Ts (f t)) j
          (fun t' => (ht t' j) ▸ ((sumSiteEquiv Ts j).symm (((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)) t')).2)⟩ := by
      rw [heSite j]
      refine Sigma.ext (funext fun t' => ht t' j) ?_
      have hvec : ∀ (g : Fin n → Σ i : ι, Fin ((Ts i).dims j)) (h : ∀ t', (g t').1 = f t'),
          HEq (prodSiteEquiv (fun t' => Ts (g t').1) j (fun t' => (g t').2))
              (prodSiteEquiv (fun t' => Ts (f t')) j (fun t' => (h t') ▸ (g t').2)) := by
        intro g h
        have hfg : (fun t' => (g t').1) = f := funext h
        cases hfg
        exact HEq.rfl
      exact hvec _ (fun t' => ht t' j)
    have h3 := sigma_cast_snd h2 (hall j)
    have h4 : (prodSiteEquiv (fun t => Ts (f t)) j).symm
        ((hall j) ▸ ((sumSiteEquiv (fun f : Fin n → ι => tensorProdIdx (fun t => Ts (f t))) j).symm (eSite j (idx j))).2) =
        (fun t' => (ht t' j) ▸ ((sumSiteEquiv Ts j).symm (((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)) t')).2) :=
      (congrArg (prodSiteEquiv (fun t => Ts (f t)) j).symm h3).trans
        ((prodSiteEquiv (fun t => Ts (f t)) j).symm_apply_apply _)
    exact (congrFun h4 t).symm
  · rw [dif_neg hall]
    have hnt : ¬ ∀ t : Fin n, ∀ j : J,
        ((sumSiteEquiv Ts j).symm (((prodSiteEquiv (fun _ : Fin n => directSumIdx Ts) j).symm (idx j)) t)).1 = f t :=
      fun h => hall (hiff.mp h)
    push_neg at hnt
    rcases hnt with ⟨t₀, j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    rw [dif_neg (fun h => hj₀ (h j₀))]

/-- Nested direct sum flattening:
`directSumIdx (fun a => directSumIdx (Ts a)) ≈ₜ directSumIdx (fun s : Σ a, β a => Ts s.1 s.2)`. -/
theorem directSumIdx_sigma_equiv {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    (Ts : (a : α) → β a → SiteTensor k J) :
    directSumIdx (fun a => directSumIdx (Ts a)) ≈ₜ
      directSumIdx (fun s : Σ a : α, β a => Ts s.1 s.2) := by
  let eRaw (j : J) :
      (Σ a : α, Σ b : β a, Fin ((Ts a b).dims j)) ≃
      (Σ s : Σ a : α, β a, Fin ((Ts s.1 s.2).dims j)) :=
    { toFun := fun ⟨a, b, v⟩ => ⟨⟨a, b⟩, v⟩
      invFun := fun ⟨⟨a, b⟩, v⟩ => ⟨a, b, v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eSite (j : J) :
      Fin ((directSumIdx (fun a => directSumIdx (Ts a))).dims j) ≃
      Fin ((directSumIdx (fun s : Σ a : α, β a => Ts s.1 s.2)).dims j) :=
    (sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm.trans
      ((Equiv.sigmaCongrRight (fun a => (sumSiteEquiv (Ts a) j).symm)).trans
        ((eRaw j).trans (sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j)))
  refine equiv_of_siteBijection eSite fun idx => ?_
  have heSite : ∀ j : J,
      (sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j).symm (eSite j (idx j)) =
      eRaw j (Equiv.sigmaCongrRight (fun a => (sumSiteEquiv (Ts a) j).symm)
        ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j))) := fun j => by
    dsimp only [eSite, Equiv.trans_apply]
    exact (sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j).symm_apply_apply _
  change (∑ a : α,
      if ha : ∀ j : J, ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).1 = a then
        (directSumIdx (Ts a)).coeff (fun j => (ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2)
      else 0) =
    ∑ s : Σ a : α, β a,
      if hs : ∀ j : J, ((sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j).symm (eSite j (idx j))).1 = s then
        (Ts s.1 s.2).coeff (fun j => (hs j) ▸ ((sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j).symm (eSite j (idx j))).2)
      else 0
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ∀ j : J, ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).1 = a
  · rw [dif_pos ha]
    change (∑ b : β a,
        if hb : ∀ j : J, ((sumSiteEquiv (Ts a) j).symm ((ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2)).1 = b then
          (Ts a b).coeff (fun j => (hb j) ▸ ((sumSiteEquiv (Ts a) j).symm ((ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2)).2)
        else 0) = _
    refine Finset.sum_congr rfl fun b _ => ?_
    have hiff :
        (∀ j : J, ((sumSiteEquiv (Ts a) j).symm ((ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2)).1 = b) ↔
        (∀ j : J, ((sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j).symm (eSite j (idx j))).1 = ⟨a, b⟩) := by
      constructor
      · intro hb j
        have h1a : (sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j) =
            ⟨a, (ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2⟩ :=
          (sigma_mk_cast_snd _ (ha j)).symm
        rw [heSite j, h1a]
        exact Sigma.ext rfl (heq_of_eq (hb j))
      · intro hab j
        have h1 := hab j
        have h1a : (sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j) =
            ⟨a, (ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2⟩ :=
          (sigma_mk_cast_snd _ (ha j)).symm
        rw [heSite j, h1a] at h1
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    by_cases hb : ∀ j : J, ((sumSiteEquiv (Ts a) j).symm ((ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2)).1 = b
    · rw [dif_pos hb, dif_pos (hiff.mp hb)]
      congr 1; funext j
      have h1a : (sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j) =
          ⟨a, (ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2⟩ :=
        (sigma_mk_cast_snd _ (ha j)).symm
      have h1b : (sumSiteEquiv (Ts a) j).symm ((ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2) =
          ⟨b, (hb j) ▸ ((sumSiteEquiv (Ts a) j).symm ((ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2)).2⟩ :=
        (sigma_mk_cast_snd _ (hb j)).symm
      have heq : (sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j).symm (eSite j (idx j)) =
          ⟨⟨a, b⟩, (hb j) ▸ ((sumSiteEquiv (Ts a) j).symm ((ha j) ▸ ((sumSiteEquiv (fun a => directSumIdx (Ts a)) j).symm (idx j)).2)).2⟩ := by
        refine (heSite j).trans ?_
        have hs1 := congrArg (fun x => eRaw j (Equiv.sigmaCongrRight (fun a => (sumSiteEquiv (Ts a) j).symm) x)) h1a
        refine hs1.trans ?_
        exact congrArg (fun y : Σ b : β a, Fin ((Ts a b).dims j) =>
          (⟨⟨a, y.1⟩, y.2⟩ : Σ s : Σ a : α, β a, Fin ((Ts s.1 s.2).dims j))) h1b
      exact (sigma_cast_snd heq (hiff.mp hb j)).symm
    · rw [dif_neg hb, dif_neg (fun h => hb (hiff.mpr h))]
  · rw [dif_neg ha]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hnab : ¬ ∀ j : J, ((sumSiteEquiv (fun s : Σ a : α, β a => Ts s.1 s.2) j).symm (eSite j (idx j))).1 = ⟨a, b⟩ := by
      intro hab; apply ha; intro j
      have h1 := congrArg Sigma.fst (hab j)
      rw [heSite j] at h1
      exact h1
    rw [dif_neg hnab]

end IndexedOps

/-! ### 2. `MonomialSpec` and Exact Flattening Rank Upper Bound -/

section MonomialSpecs

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A valid shared-index monomial specification: `H` hyperedges `S α` of size `≥ 2`
with positive dimensions `q α > 0`. -/
structure MonomialSpec (J : Type*) [DecidableEq J] where
  H : ℕ
  S : Fin H → Finset J
  q : Fin H → ℕ
  hcard : ∀ α : Fin H, 2 ≤ (S α).card
  hq : ∀ α : Fin H, 0 < q α

namespace MonomialSpec

/-- Concrete `SiteTensor k J` associated with `M : MonomialSpec J`. -/
noncomputable def toTensor (k : Type*) [Field k] (M : MonomialSpec J) : SiteTensor k J :=
  monomialTensor k M.S M.q

/-- Exact crossing-product cut rank `r_A(M) = ∏_{α crossing A} q α`. -/
noncomputable def cutRank (M : MonomialSpec J) (A : Finset J) : ℕ :=
  HyperbolicTensorSpectrum.cutRank M.S M.q A

theorem cutRank_pos (M : MonomialSpec J) (A : Finset J) : 0 < M.cutRank A :=
  HyperbolicTensorSpectrum.cutRank_pos M.S M.q M.hq A

/-- Single GHZ hyperedge monomial `Δ_{S₀}(m)`. -/
def ghz (S₀ : Finset J) (hS₀ : 2 ≤ S₀.card) (m : ℕ) (hm : 0 < m) : MonomialSpec J where
  H := 1
  S _ := S₀
  q _ := m
  hcard _ := hS₀
  hq _ := hm

/-- Indexed product of monomial specifications `∏_{t : ι} Ms t`. -/
noncomputable def prodIdx {ι : Type*} [Fintype ι] (Ms : ι → MonomialSpec J) : MonomialSpec J where
  H := Fintype.card (Σ t : ι, Fin (Ms t).H)
  S α := let p := (Fintype.equivFin (Σ t : ι, Fin (Ms t).H)).symm α; (Ms p.1).S p.2
  q α := let p := (Fintype.equivFin (Σ t : ι, Fin (Ms t).H)).symm α; (Ms p.1).q p.2
  hcard α := (Ms _).hcard _
  hq α := (Ms _).hq _

/-- Binary product of two monomial specifications `M₁ · M₂`. -/
noncomputable def mul (M₁ M₂ : MonomialSpec J) : MonomialSpec J :=
  prodIdx (fun b : Bool => if b then M₁ else M₂)

open scoped Classical in
theorem cutRank_ghz (S₀ : Finset J) (hS₀ : 2 ≤ S₀.card) (m : ℕ) (hm : 0 < m) (A : Finset J) :
    (ghz S₀ hS₀ m hm).cutRank A = if Crosses A S₀ then m else 1 := by
  classical
  unfold cutRank HyperbolicTensorSpectrum.cutRank ghz
  by_cases hcr : Crosses A S₀
  · rw [if_pos hcr]
    have hf : (Finset.univ.filter fun _ : Fin 1 => Crosses A S₀) = Finset.univ := by
      ext x; simp [hcr]
    rw [hf, Fin.prod_univ_one]
  · rw [if_neg hcr]
    have hf : (Finset.univ.filter fun _ : Fin 1 => Crosses A S₀) = ∅ := by
      ext x; simp [hcr]
    rw [hf, Finset.prod_empty]

theorem cutRank_prodIdx {ι : Type*} [Fintype ι] (Ms : ι → MonomialSpec J) (A : Finset J) :
    (prodIdx Ms).cutRank A = ∏ t : ι, (Ms t).cutRank A := by
  classical
  unfold cutRank HyperbolicTensorSpectrum.cutRank prodIdx
  simp only [Finset.prod_filter]
  let eH := Fintype.equivFin (Σ t : ι, Fin (Ms t).H)
  have hstep :
      (∏ a : Fin (Fintype.card (Σ t : ι, Fin (Ms t).H)),
        if Crosses A ((Ms (eH.symm a).1).S (eH.symm a).2) then (Ms (eH.symm a).1).q (eH.symm a).2 else 1) =
      ∏ p : Σ t : ι, Fin (Ms t).H,
        if Crosses A ((Ms p.1).S p.2) then (Ms p.1).q p.2 else 1 :=
    Fintype.prod_equiv eH.symm _ _ (fun _ => rfl)
  exact hstep.trans (Fintype.prod_sigma _)

theorem cutRank_mul (M₁ M₂ : MonomialSpec J) (A : Finset J) :
    (M₁.mul M₂).cutRank A = M₁.cutRank A * M₂.cutRank A := by
  unfold mul
  rw [cutRank_prodIdx, Fintype.prod_bool]
  rfl

/-- `prodIdx Ms` realizes `tensorProdIdx (fun t => (Ms t).toTensor k)` up to `≈ₜ`! -/
theorem toTensor_prodIdx_equiv (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ms : ι → MonomialSpec J) :
    (prodIdx Ms).toTensor k ≈ₜ tensorProdIdx (fun t => (Ms t).toTensor k) := by
  classical
  let eH := Fintype.equivFin (Σ t : ι, Fin (Ms t).H)
  have hS_eq : ∀ (t : ι) (β : Fin (Ms t).H), (prodIdx Ms).S (eH ⟨t, β⟩) = (Ms t).S β := fun t β => by
    change (Ms (eH.symm (eH ⟨t, β⟩)).1).S (eH.symm (eH ⟨t, β⟩)).2 = (Ms t).S β
    rw [eH.symm_apply_apply]
  have hq_eq : ∀ (t : ι) (β : Fin (Ms t).H), (prodIdx Ms).q (eH ⟨t, β⟩) = (Ms t).q β := fun t β => by
    change (Ms (eH.symm (eH ⟨t, β⟩)).1).q (eH.symm (eH ⟨t, β⟩)).2 = (Ms t).q β
    rw [eH.symm_apply_apply]
  -- Sitewise bijection between `LeafIdx (prodIdx Ms) j` and `∀ t, LeafIdx (Ms t) j`!
  let eLeafProd (j : J) :
      LeafIdx (prodIdx Ms).S (prodIdx Ms).q j ≃
      (∀ t : ι, LeafIdx (Ms t).S (Ms t).q j) :=
    { toFun := fun x t α =>
        Fin.cast (hq_eq t α.val) (x ⟨eH ⟨t, α.val⟩, (hS_eq t α.val).symm ▸ α.property⟩)
      invFun := fun f α =>
        let p := eH.symm α.val
        f p.1 ⟨p.2, α.property⟩
      left_inv := fun x => by
        funext ⟨α, hα⟩
        have h1 : eH ⟨(eH.symm α).1, (eH.symm α).2⟩ = α := eH.apply_symm_apply α
        have hsub : (⟨eH ⟨(eH.symm α).1, (eH.symm α).2⟩, (hS_eq _ _).symm ▸ hα⟩ :
            {a : Fin (prodIdx Ms).H // j ∈ (prodIdx Ms).S a}) = ⟨α, hα⟩ := Subtype.ext h1
        apply Fin.ext
        change (x ⟨eH ⟨(eH.symm α).1, (eH.symm α).2⟩, _⟩).val = (x ⟨α, hα⟩).val
        exact congrArg (fun a => (x a).val) hsub
      right_inv := fun f => by
        funext t ⟨β, hβ⟩
        apply Fin.ext
        dsimp only [Fin.val_cast]
        have hsym : eH.symm (eH ⟨t, β⟩) = ⟨t, β⟩ := eH.symm_apply_apply ⟨t, β⟩
        change (f (eH.symm (eH ⟨t, β⟩)).1 ⟨(eH.symm (eH ⟨t, β⟩)).2, _⟩).val = (f t ⟨β, hβ⟩).val
        generalize_proofs hp
        revert hp
        rw [hsym]
        intro _; rfl }
  let eSite (j : J) :
      Fin (((prodIdx Ms).toTensor k).dims j) ≃
      Fin ((tensorProdIdx (fun t => (Ms t).toTensor k)).dims j) :=
    (leafEquiv (prodIdx Ms).S (prodIdx Ms).q j).symm.trans
      ((eLeafProd j).trans
        ((Equiv.piCongrRight (fun t => leafEquiv (Ms t).S (Ms t).q j)).trans
          (prodSiteEquiv (fun t => (Ms t).toTensor k) j)))
  refine equiv_of_siteBijection eSite fun idx => ?_
  simp only [toTensor, monomialTensor, tensorProdIdx]
  rw [Fintype.prod_sum]
  let eAssign : Assign (prodIdx Ms).q ≃ (∀ t : ι, Assign (Ms t).q) :=
    { toFun := fun z t β => Fin.cast (hq_eq t β) (z (eH ⟨t, β⟩))
      invFun := fun f α => f (eH.symm α).1 (eH.symm α).2
      left_inv := fun z => by
        funext α
        have h1 : eH ⟨(eH.symm α).1, (eH.symm α).2⟩ = α := eH.apply_symm_apply α
        apply Fin.ext
        change (z (eH ⟨(eH.symm α).1, (eH.symm α).2⟩)).val = (z α).val
        exact congrArg (fun a => (z a).val) h1
      right_inv := fun f => by
        funext t β
        apply Fin.ext
        dsimp only [Fin.val_cast]
        have hsym : eH.symm (eH ⟨t, β⟩) = ⟨t, β⟩ := eH.symm_apply_apply ⟨t, β⟩
        change (f (eH.symm (eH ⟨t, β⟩)).1 (eH.symm (eH ⟨t, β⟩)).2).val = (f t β).val
        rw [hsym] }
  have heSite : ∀ (j : J) (t : ι),
      ((prodSiteEquiv (fun t => (Ms t).toTensor k) j).symm (eSite j (idx j))) t =
      leafEquiv (Ms t).S (Ms t).q j (eLeafProd j ((leafEquiv (prodIdx Ms).S (prodIdx Ms).q j).symm (idx j)) t) := by
    intro j t
    have h1 : (prodSiteEquiv (fun t => (Ms t).toTensor k) j).symm (eSite j (idx j)) =
        fun t' => leafEquiv (Ms t').S (Ms t').q j
          (eLeafProd j ((leafEquiv (prodIdx Ms).S (prodIdx Ms).q j).symm (idx j)) t') :=
      (prodSiteEquiv (fun t => (Ms t).toTensor k) j).symm_apply_apply _
    exact congrFun h1 t
  refine Fintype.sum_equiv eAssign _ _ fun z => ?_
  have hiff :
      (∀ j : J, leafEquiv (prodIdx Ms).S (prodIdx Ms).q j (leafProj z j) = idx j) ↔
      (∀ t : ι, ∀ j : J, leafEquiv (Ms t).S (Ms t).q j (leafProj (eAssign z t) j) =
        ((prodSiteEquiv (fun t => (Ms t).toTensor k) j).symm (eSite j (idx j))) t) := by
    constructor
    · intro h t j
      rw [heSite j t, ← h j, (leafEquiv (prodIdx Ms).S (prodIdx Ms).q j).symm_apply_apply]
      rfl
    · intro h j
      apply (leafEquiv (prodIdx Ms).S (prodIdx Ms).q j).symm.injective
      apply (eLeafProd j).injective
      funext t
      apply (leafEquiv (Ms t).S (Ms t).q j).injective
      rw [← heSite j t, (leafEquiv (prodIdx Ms).S (prodIdx Ms).q j).symm_apply_apply]
      exact h t j
  by_cases h : ∀ j : J, leafEquiv (prodIdx Ms).S (prodIdx Ms).q j (leafProj z j) = idx j
  · rw [if_pos h]
    symm
    refine Finset.prod_eq_one fun t _ => ?_
    exact if_pos (hiff.mp h t)
  · rw [if_neg h]
    have hnt : ¬ ∀ t : ι, ∀ j : J, leafEquiv (Ms t).S (Ms t).q j (leafProj (eAssign z t) j) =
        ((prodSiteEquiv (fun t => (Ms t).toTensor k) j).symm (eSite j (idx j))) t := fun h' => h (hiff.mpr h')
    push_neg at hnt
    rcases hnt with ⟨t₀, j₀, hj₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    exact if_neg (fun ht => hj₀ (ht j₀))

/-- Direct sum of `m` copies of a monomial `M` equals `((ghz univ m).mul M).toTensor k` up to `≈ₜ`! -/
theorem directSumIdx_const_equiv_mul_ghz (k : Type*) [Field k]
    (hJ : 2 ≤ Fintype.card J) {m : ℕ} (hm : 0 < m) (M : MonomialSpec J) :
    directSumIdx (fun _ : Fin m => M.toTensor k) ≈ₜ
      ((ghz Finset.univ hJ m hm).mul M).toTensor k := by
  classical
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let G := ghz Finset.univ hJ m hm
  let GM := G.mul M
  -- First show `directSumIdx (fun _ : Fin m => M.toTensor k) ≈ₜ tensorProdIdx ![G.toTensor k, M.toTensor k]`!
  have h1 : directSumIdx (fun _ : Fin m => M.toTensor k) ≈ₜ
      tensorProdIdx (fun b : Bool => if b then G.toTensor k else M.toTensor k) := by
    let eGLeaf (j : J) : LeafIdx G.S G.q j ≃ Fin m :=
      { toFun := fun x => x ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ j⟩
        invFun := fun v _ => v
        left_inv := fun x => by funext ⟨α, _⟩; fin_cases α; rfl
        right_inv := fun _ => rfl }
    let eRaw (j : J) :
        (Σ _ : Fin m, Fin ((M.toTensor k).dims j)) ≃
        (∀ b : Bool, Fin ((if b then G.toTensor k else M.toTensor k).dims j)) :=
      { toFun := fun ⟨v, x⟩ b =>
          match b with
          | true => leafEquiv G.S G.q j ((eGLeaf j).symm v)
          | false => x
        invFun := fun f => ⟨eGLeaf j ((leafEquiv G.S G.q j).symm (f true)), f false⟩
        left_inv := fun ⟨v, x⟩ => by simp
        right_inv := fun f => by
          funext b; cases b
          · rfl
          · dsimp only
            rw [(eGLeaf j).symm_apply_apply]
            exact (leafEquiv G.S G.q j).apply_symm_apply (f true) }
    let eSite (j : J) :
        Fin ((directSumIdx (fun _ : Fin m => M.toTensor k)).dims j) ≃
        Fin ((tensorProdIdx (fun b : Bool => if b then G.toTensor k else M.toTensor k)).dims j) :=
      (sumSiteEquiv (fun _ : Fin m => M.toTensor k) j).symm.trans
        ((eRaw j).trans (prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j))
    refine equiv_of_siteBijection eSite fun idx => ?_
    have heSite : ∀ j : J,
        (prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j)) =
        eRaw j ((sumSiteEquiv (fun _ : Fin m => M.toTensor k) j).symm (idx j)) := fun j => by
      dsimp only [eSite, Equiv.trans_apply]
      exact (prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm_apply_apply _
    have hRHS :
        (tensorProdIdx (fun b : Bool => if b then G.toTensor k else M.toTensor k)).coeff
          (fun j => eSite j (idx j)) =
        (∑ z : Assign G.q,
          if ∀ j : J, leafEquiv G.S G.q j (leafProj z j) =
              ((prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j))) true then
            (1 : k)
          else 0) *
        (M.toTensor k).coeff (fun j =>
          ((prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j))) false) := by
      have hpb :
          (∏ b : Bool, (if b then G.toTensor k else M.toTensor k).coeff
            (fun j => ((prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j))) b)) =
          (G.toTensor k).coeff (fun j => ((prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j))) true) *
          (M.toTensor k).coeff (fun j => ((prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j))) false) :=
        Fintype.prod_bool _
      refine hpb.trans (congrArg (· * _) ?_)
      change (∑ z : Assign G.q, _) = _
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : ∀ j : J, leafEquiv G.S G.q j (leafProj z j) =
          ((prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j))) true
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    have hLHS :
        (directSumIdx (fun _ : Fin m => M.toTensor k)).coeff idx =
        ∑ v : Fin m,
          if _hv : ∀ j : J, ((sumSiteEquiv (fun _ : Fin m => M.toTensor k) j).symm (idx j)).1 = v then
            (M.toTensor k).coeff (fun j => ((sumSiteEquiv (fun _ : Fin m => M.toTensor k) j).symm (idx j)).2)
          else 0 := by
      change (∑ v : Fin m, _) = _
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : ∀ j : J, ((sumSiteEquiv (fun _ : Fin m => M.toTensor k) j).symm (idx j)).1 = v
      · rw [dif_pos hv, dif_pos hv]
        congr 1; funext j
        exact (fun {a b : Fin m} (h : a = b) (x : Fin (((fun _ : Fin m => M.toTensor k) a).dims j)) =>
          (by cases h; rfl : (h ▸ x : Fin (((fun _ : Fin m => M.toTensor k) b).dims j)) = x)) (hv j) _
      · rw [dif_neg hv, dif_neg hv]
    rw [hLHS, hRHS]
    rw [Finset.sum_mul]
    let eZ : Fin m ≃ Assign G.q :=
      { toFun := fun v _ => v
        invFun := fun z => z ⟨0, Nat.zero_lt_one⟩
        left_inv := fun _ => rfl
        right_inv := fun z => by funext α; fin_cases α; rfl }
    refine Fintype.sum_equiv eZ _ _ fun v => ?_
    have hiff :
        (∀ j : J, ((sumSiteEquiv (fun _ : Fin m => M.toTensor k) j).symm (idx j)).1 = v) ↔
        (∀ j : J, leafEquiv G.S G.q j (leafProj (eZ v) j) =
          ((prodSiteEquiv (fun b : Bool => if b then G.toTensor k else M.toTensor k) j).symm (eSite j (idx j))) true) := by
      constructor
      · intro h j
        rw [heSite j]
        dsimp only [eRaw, Equiv.coe_fn_mk]
        congr 1; funext ⟨α, _⟩; fin_cases α; exact (h j).symm
      · intro h j
        have hj := h j
        rw [heSite j] at hj
        have h2 := congrFun ((leafEquiv G.S G.q j).injective hj) ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ j⟩
        exact h2.symm
    by_cases hv : ∀ j : J, ((sumSiteEquiv (fun _ : Fin m => M.toTensor k) j).symm (idx j)).1 = v
    · rw [dif_pos hv, if_pos (hiff.mp hv), one_mul]
      congr 1; funext j
      rw [heSite j]; rfl
    · rw [dif_neg hv, if_neg (fun h => hv (hiff.mpr h)), zero_mul]
  have h2 : GM.toTensor k ≈ₜ
      tensorProdIdx (fun b : Bool => if b then G.toTensor k else M.toTensor k) := by
    have heq : (fun b : Bool => (if b then G else M).toTensor k) =
        (fun b : Bool => if b then G.toTensor k else M.toTensor k) := by
      funext b; cases b <;> rfl
    simpa only [GM, mul, heq] using toTensor_prodIdx_equiv k (fun b : Bool => if b then G else M)
  exact SiteTensor.equiv_trans h1 (SiteTensor.equiv_symm h2)

/-- Elementary rank upper bound from an explicit sum of `r` outer products (valid over ANY field `k`). -/
private theorem rank_le_of_outer_sum {k : Type*} [Field k] {R C : Type*} [Fintype R] [Fintype C]
    {r : ℕ} (M : Matrix R C k) (u : Fin r → R → k) (v : Fin r → C → k)
    (h : ∀ i j, M i j = ∑ s : Fin r, u s i * v s j) :
    M.rank ≤ r := by
  classical
  let A : Matrix R (Fin r) k := Matrix.of fun i s => u s i
  let B : Matrix (Fin r) C k := Matrix.of fun s j => v s j
  have hAB : M = A * B := by
    ext i j; simp [A, B, Matrix.mul_apply, h i j]
  rw [hAB]
  exact le_trans (Matrix.rank_mul_le_left A B) (by simpa using Matrix.rank_le_card_width A)

/-- **Exact Flattening-Rank Upper Bound for Shared-Index Monomials**:
For ANY subset `A : Finset J` and ANY `M : MonomialSpec J`:
`(flattenMatrix (fun j => decide (j ∈ A)) (M.toTensor k)).rank ≤ M.cutRank A`! -/
theorem toTensor_flatteningRank_le (k : Type*) [Field k] (M : MonomialSpec J) (A : Finset J) :
    (flattenMatrix (fun j => decide (j ∈ A)) (M.toTensor k)).rank ≤ M.cutRank A := by
  classical
  let cut : J → Bool := fun j => decide (j ∈ A)
  let crossSet : Finset (Fin M.H) := Finset.univ.filter fun α => Crosses A (M.S α)
  let inSet : Finset (Fin M.H) := Finset.univ.filter fun α => M.S α ⊆ A
  let outSet : Finset (Fin M.H) := Finset.univ.filter fun α => Disjoint A (M.S α)
  let BType := ∀ α : {α : Fin M.H // α ∈ crossSet}, Fin (M.q α.val)
  let InType := ∀ α : {α : Fin M.H // α ∈ inSet}, Fin (M.q α.val)
  let OutType := ∀ α : {α : Fin M.H // α ∈ outSet}, Fin (M.q α.val)
  have hcardB : Fintype.card BType = M.cutRank A := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort crossSet M.q
  -- Every hyperedge `α` (`2 ≤ |S α|`) lies in EXACTLY ONE of `crossSet`, `inSet`, `outSet`!
  have hpart : ∀ α : Fin M.H, (α ∈ crossSet) ∨ (α ∈ inSet) ∨ (α ∈ outSet) := by
    intro α
    by_cases h1 : (A ∩ M.S α).Nonempty
    · by_cases h2 : (M.S α \ A).Nonempty
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ α, h1, h2⟩)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h2
        exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ α, h2⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ α, Finset.disjoint_iff_inter_eq_empty.mpr h1⟩))
  have hdisj_ci : ∀ α, α ∈ crossSet → α ∉ inSet := by
    intro α hc hi
    rcases (Finset.mem_filter.mp hc).2.2 with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    exact hx.2 ((Finset.mem_filter.mp hi).2 hx.1)
  have hdisj_co : ∀ α, α ∈ crossSet → α ∉ outSet := by
    intro α hc ho
    rcases (Finset.mem_filter.mp hc).2.1 with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp ho).2 hx.1 hx.2
  have hdisj_io : ∀ α, α ∈ inSet → α ∉ outSet := by
    intro α hi ho
    have hne : (M.S α).Nonempty := Finset.card_pos.mp (by have := M.hcard α; omega)
    rcases hne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp ho).2 ((Finset.mem_filter.mp hi).2 hx) hx
  -- Bijection `Assign M.q ≃ BType × InType × OutType`!
  let combine : BType → InType → OutType → Assign M.q := fun b zI zO α =>
    if hc : α ∈ crossSet then b ⟨α, hc⟩
    else if hi : α ∈ inSet then zI ⟨α, hi⟩
    else zO ⟨α, ((hpart α).resolve_left hc).resolve_left hi⟩
  let eAssign : Assign M.q ≃ BType × InType × OutType :=
    { toFun := fun z => (fun α => z α.val, fun α => z α.val, fun α => z α.val)
      invFun := fun ⟨b, zI, zO⟩ => combine b zI zO
      left_inv := fun z => by
        funext α; dsimp only [combine]
        split_ifs <;> rfl
      right_inv := fun ⟨b, zI, zO⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨α, hc⟩; simp [combine, hc]
        · funext ⟨α, hi⟩
          have hnc : α ∉ crossSet := fun hc => hdisj_ci α hc hi
          simp [combine, hnc, hi]
        · funext ⟨α, ho⟩
          have hnc : α ∉ crossSet := fun hc => hdisj_co α hc ho
          have hni : α ∉ inSet := fun hi => hdisj_io α hi ho
          simp [combine, hnc, hni] }
  let z0In : InType := fun α => ⟨0, M.hq α.val⟩
  let z0Out : OutType := fun α => ⟨0, M.hq α.val⟩
  let uB : BType → LeftIdx (M.toTensor k) cut → k := fun b r =>
    ∑ zI : InType,
      if ∀ j : {j : J // cut j = true},
          leafEquiv M.S M.q j.val (leafProj (combine b zI z0Out) j.val) = r j then 1 else 0
  let vB : BType → RightIdx (M.toTensor k) cut → k := fun b c =>
    ∑ zO : OutType,
      if ∀ j : {j : J // cut j = false},
          leafEquiv M.S M.q j.val (leafProj (combine b z0In zO) j.val) = c j then 1 else 0
  let eFinB : BType ≃ Fin (M.cutRank A) := Fintype.equivFinOfCardEq hcardB
  refine rank_le_of_outer_sum (flattenMatrix cut (M.toTensor k))
    (fun s r => uB (eFinB.symm s) r) (fun s c => vB (eFinB.symm s) c) fun r c => ?_
  rw [Fintype.sum_equiv eFinB.symm _ (fun b => uB b r * vB b c) (fun _ => rfl)]
  have hLHS : flattenMatrix cut (M.toTensor k) r c =
      ∑ z : Assign M.q,
        if ∀ j : J, leafEquiv M.S M.q j (leafProj z j) =
            (splitIdxEquiv (M.toTensor k) cut).symm (r, c) j then (1 : k) else 0 := by
    change (∑ z : Assign M.q, _) = _
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : ∀ j : J, leafEquiv M.S M.q j (leafProj z j) =
        (splitIdxEquiv (M.toTensor k) cut).symm (r, c) j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  rw [hLHS]
  simp only [uB, vB]
  rw [Fintype.sum_equiv eAssign _
    (fun p : BType × InType × OutType =>
      if ∀ j : J, leafEquiv M.S M.q j (leafProj (combine p.1 p.2.1 p.2.2) j) =
          (splitIdxEquiv (M.toTensor k) cut).symm (r, c) j then (1 : k) else 0)
    (fun z => by
      have h1 : combine (eAssign z).1 (eAssign z).2.1 (eAssign z).2.2 = z := eAssign.left_inv z
      rw [h1])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun zI _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun zO _ => ?_
  dsimp only
  -- Key decoupling: on `cut j = true`, `combine b zI zO` agrees with `combine b zI z0Out`;
  -- on `cut j = false`, `combine b zI zO` agrees with `combine b z0In zO`!
  have hL : ∀ j : {j : J // cut j = true},
      leafProj (S := M.S) (combine b zI zO) j.val = leafProj (S := M.S) (combine b zI z0Out) j.val := by
    intro ⟨j, hj⟩; funext ⟨α, hα⟩
    have hjA : j ∈ A := of_decide_eq_true hj
    have hno : α ∉ outSet := fun ho => Finset.disjoint_left.mp (Finset.mem_filter.mp ho).2 hjA hα
    dsimp only [leafProj, combine]
    by_cases hc : α ∈ crossSet
    · simp [hc]
    · have hi : α ∈ inSet := ((hpart α).resolve_left hc).resolve_right hno
      simp [hc, hi]
  have hR : ∀ j : {j : J // cut j = false},
      leafProj (S := M.S) (combine b zI zO) j.val = leafProj (S := M.S) (combine b z0In zO) j.val := by
    intro ⟨j, hj⟩; funext ⟨α, hα⟩
    have hnjA : j ∉ A := of_decide_eq_false hj
    have hni : α ∉ inSet := fun hi => hnjA ((Finset.mem_filter.mp hi).2 hα)
    dsimp only [leafProj, combine]
    by_cases hc : α ∈ crossSet
    · simp [hc]
    · simp [hc, hni]
  have hiff :
      (∀ j : J, leafEquiv M.S M.q j (leafProj (combine b zI zO) j) =
          (splitIdxEquiv (M.toTensor k) cut).symm (r, c) j) ↔
      (∀ j : {j : J // cut j = true},
          leafEquiv M.S M.q j.val (leafProj (combine b zI z0Out) j.val) = r j) ∧
      (∀ j : {j : J // cut j = false},
          leafEquiv M.S M.q j.val (leafProj (combine b z0In zO) j.val) = c j) := by
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have h1 := h j.val
        rw [splitIdxEquiv_symm_of_true _ cut r c j.property, hL j] at h1
        exact h1
      · have h1 := h j.val
        rw [splitIdxEquiv_symm_of_false _ cut r c j.property, hR j] at h1
        exact h1
    · rintro ⟨h1, h2⟩ j
      cases hc : cut j
      · rw [splitIdxEquiv_symm_of_false _ cut r c hc, hR ⟨j, hc⟩]
        exact h2 ⟨j, hc⟩
      · rw [splitIdxEquiv_symm_of_true _ cut r c hc, hL ⟨j, hc⟩]
        exact h1 ⟨j, hc⟩
  by_cases h1 : ∀ j : {j : J // cut j = true},
      leafEquiv M.S M.q j.val (leafProj (combine b zI z0Out) j.val) = r j
  · by_cases h2 : ∀ j : {j : J // cut j = false},
        leafEquiv M.S M.q j.val (leafProj (combine b z0In zO) j.val) = c j
    · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]

end MonomialSpec

end MonomialSpecs

/-! ### 3. Multinomial Type Decomposition & Weighted Geometric Mean Pigeonhole -/

section MultinomialTypes

/-- Histogram (type vector) of a function `f : Fin n → Fin p`. -/
def histOf {p n : ℕ} (f : Fin n → Fin p) : Fin p → Fin (n + 1) :=
  fun i => ⟨(Finset.univ.filter fun t : Fin n => f t = i).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

/-- Set of realizable type vectors (image of `histOf` in `Fin p → Fin (n + 1)`). -/
def RealType (p n : ℕ) : Type :=
  {c : Fin p → Fin (n + 1) // ∃ f : Fin n → Fin p, histOf f = c}

instance (p n : ℕ) : Fintype (RealType p n) := by
  classical unfold RealType; infer_instance

instance (p n : ℕ) : DecidableEq (RealType p n) := by
  classical unfold RealType; infer_instance

theorem card_realType_le (p n : ℕ) : Fintype.card (RealType p n) ≤ (n + 1) ^ p := by
  calc
    Fintype.card (RealType p n)
      ≤ Fintype.card (Fin p → Fin (n + 1)) := Fintype.card_subtype_le _
    _ = (n + 1) ^ p := by simp

/-- Fiber of functions `f : Fin n → Fin p` with type `c : RealType p n`. -/
def TypeFiber {p n : ℕ} (c : RealType p n) : Type :=
  {f : Fin n → Fin p // histOf f = c.1}

instance {p n : ℕ} (c : RealType p n) : Fintype (TypeFiber c) := by
  classical unfold TypeFiber; infer_instance

instance {p n : ℕ} (c : RealType p n) : DecidableEq (TypeFiber c) := by
  classical unfold TypeFiber; infer_instance

/-- Cardinality of the fiber `TypeFiber c` (always positive!). -/
def multCard {p n : ℕ} (c : RealType p n) : ℕ :=
  Fintype.card (TypeFiber c)

theorem multCard_pos {p n : ℕ} (c : RealType p n) : 0 < multCard c := by
  rcases c.2 with ⟨f, hf⟩
  haveI : Nonempty (TypeFiber c) := ⟨⟨f, hf⟩⟩
  exact Fintype.card_pos

/-- Canonical chosen representative function in `TypeFiber c`. -/
noncomputable def typeRep {p n : ℕ} (c : RealType p n) : Fin n → Fin p :=
  c.2.choose

theorem histOf_typeRep {p n : ℕ} (c : RealType p n) : histOf (typeRep c) = c.1 :=
  c.2.choose_spec

/-- Two functions `f, g : Fin n → Fin p` with the same histogram differ by a permutation `σ : Fin n ≃ Fin n`! -/
theorem exists_perm_of_histOf_eq {p n : ℕ} {f g : Fin n → Fin p} (h : histOf f = histOf g) :
    ∃ σ : Fin n ≃ Fin n, ∀ t : Fin n, f (σ t) = g t := by
  classical
  have hcard : ∀ i : Fin p,
      Fintype.card {t : Fin n // f t = i} = Fintype.card {t : Fin n // g t = i} := by
    intro i
    have h1 := congrArg Fin.val (congrFun h i)
    simp only [histOf] at h1
    simpa only [Fintype.card_subtype] using h1
  let eFib : ∀ i : Fin p, {t : Fin n // g t = i} ≃ {t : Fin n // f t = i} :=
    fun i => (Fintype.equivOfCardEq (hcard i)).symm
  let eG : Fin n ≃ Σ i : Fin p, {t : Fin n // g t = i} :=
    { toFun := fun t => ⟨g t, ⟨t, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, ⟨t, ht⟩⟩ => by subst ht; rfl }
  let eF : Fin n ≃ Σ i : Fin p, {t : Fin n // f t = i} :=
    { toFun := fun t => ⟨f t, ⟨t, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, ⟨t, ht⟩⟩ => by subst ht; rfl }
  let σ : Fin n ≃ Fin n := eG.trans ((Equiv.sigmaCongrRight eFib).trans eF.symm)
  refine ⟨σ, fun t => ?_⟩
  exact (eFib (g t) ⟨t, rfl⟩).property

/-- Multinomial sum identity:
`∑ c : RealType p n, (multCard c : ℝ) * ∏ t : Fin n, a (typeRep c t) = (∑ i : Fin p, a i) ^ n`! -/
theorem sum_realType_eq_pow {p n : ℕ} (a : Fin p → ℝ) :
    ∑ c : RealType p n, (multCard c : ℝ) * ∏ t : Fin n, a (typeRep c t) =
      (∑ i : Fin p, a i) ^ n := by
  classical
  have hpow : (∑ i : Fin p, a i) ^ n = ∑ f : Fin n → Fin p, ∏ t : Fin n, a (f t) := by
    simpa using (Fintype.sum_pow (fun i : Fin p => a i) n)
  rw [hpow]
  let eTot : (Σ c : RealType p n, TypeFiber c) ≃ (Fin n → Fin p) :=
    { toFun := fun s => s.2.1
      invFun := fun f => ⟨⟨histOf f, ⟨f, rfl⟩⟩, ⟨f, rfl⟩⟩
      left_inv := fun ⟨⟨c, hc⟩, ⟨f, hf⟩⟩ => by
        change (⟨⟨histOf f, ⟨f, rfl⟩⟩, ⟨f, rfl⟩⟩ : Σ c : RealType p n, TypeFiber c) = ⟨⟨c, hc⟩, ⟨f, hf⟩⟩
        have hcf : histOf f = c := hf
        subst hcf; rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv eTot (fun s => ∏ t : Fin n, a (s.2.1 t)) _ (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∀ f : TypeFiber c, ∏ t : Fin n, a (f.1 t) = ∏ t : Fin n, a (typeRep c t) := by
    intro f
    have heq : histOf f.1 = histOf (typeRep c) := f.2.trans (histOf_typeRep c).symm
    rcases exists_perm_of_histOf_eq heq with ⟨σ, hσ⟩
    exact (Fintype.prod_equiv σ (fun t => a (typeRep c t)) (fun t => a (f.1 t))
      (fun t => (congrArg a (hσ t)).symm)).symm
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

/-- Elementary weighted geometric-mean pigeonhole:
if `w : Fin L → ℝ` are nonnegative with `∑ l, w l = 1` and `x : Fin L → ℝ` are positive with
`∏ l, (x l) ^ (w l) ≤ B`, then `∃ l : Fin L, x l ≤ B`! -/
theorem exists_le_of_prod_rpow_le {L : ℕ} {w x : Fin L → ℝ} {B : ℝ}
    (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l : Fin L, w l = 1)
    (hx : ∀ l, 0 < x l) (hprod : ∏ l : Fin L, (x l) ^ (w l) ≤ B) :
    ∃ l : Fin L, x l ≤ B := by
  by_contra hnot
  push_neg at hnot
  have hB_pos : 0 < B := lt_of_lt_of_le (Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (hx l) _) hprod
  -- Since `∀ l, B < x l`, pick `l₀` with `0 < w l₀` (exists since `∑ w l = 1`)!
  have hex_w : ∃ l₀ : Fin L, 0 < w l₀ := by
    by_contra hall; push_neg at hall
    have h0 : ∑ l : Fin L, w l = 0 := Finset.sum_eq_zero fun l _ => le_antisymm (hall l) (hw l)
    linarith
  rcases hex_w with ⟨l₀, hl₀⟩
  have hle_all : ∀ l : Fin L, B ^ (w l) ≤ (x l) ^ (w l) := fun l =>
    Real.rpow_le_rpow (le_of_lt hB_pos) (le_of_lt (hnot l)) (hw l)
  have hlt_l0 : B ^ (w l₀) < (x l₀) ^ (w l₀) :=
    Real.rpow_lt_rpow (le_of_lt hB_pos) (hnot l₀) hl₀
  have hstrict : ∏ l : Fin L, B ^ (w l) < ∏ l : Fin L, (x l) ^ (w l) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    have hrest_le :
        ∏ l ∈ Finset.univ.erase l₀, B ^ (w l) ≤ ∏ l ∈ Finset.univ.erase l₀, (x l) ^ (w l) := by
      have hgen : ∀ s : Finset (Fin L), ∏ l ∈ s, B ^ (w l) ≤ ∏ l ∈ s, (x l) ^ (w l) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hle_all a) ih
            (Finset.prod_nonneg fun l _ => le_of_lt (Real.rpow_pos_of_pos hB_pos _))
            (le_of_lt (Real.rpow_pos_of_pos (hx a) _))
      exact hgen (Finset.univ.erase l₀)
    have hrest_pos : 0 < ∏ l ∈ Finset.univ.erase l₀, B ^ (w l) :=
      Finset.prod_pos fun l _ => Real.rpow_pos_of_pos hB_pos _
    have h0 : 0 < (x l₀) ^ (w l₀) := Real.rpow_pos_of_pos (hx l₀) _
    nlinarith
  have hB_eq : ∏ l : Fin L, B ^ (w l) = B := by
    rw [← Real.rpow_sum_of_pos hB_pos, hsum, Real.rpow_one]
  linarith

/-- Elementary polynomial-vs-exponential domination:
for any `K : ℕ` and `0 ≤ α < 1`, there exists `n ≥ 1` with `((n + 1 : ℕ) : ℝ) ^ K * α ^ n < 1`! -/
theorem exists_poly_mul_pow_lt_one (K : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ((n + 1 : ℕ) : ℝ) ^ K * α ^ n < 1 := by
  by_cases h0 : α = 0
  · refine ⟨1, le_rfl, ?_⟩
    subst h0; simp
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
    -- Let `δ = 1/α - 1 > 0`, so `(1 + δ)^n = α^{-n}`.
    -- Compare `(n + 1)^K` with `((1 + δ)^n)` using `n = (K + 1) * m`:
    -- `(1 + δ)^((K+1)*m) = ((1 + δ)^m)^(K+1) ≥ (1 + m*δ)^(K+1) ≥ (m*δ)^(K+1)`!
    let δ : ℝ := 1 / α - 1
    have hδ_pos : 0 < δ := by
      have h1 : 1 < 1 / α := (one_lt_div hα_pos).mpr hα1
      linarith
    have h1δ : 1 + δ = 1 / α := by simp [δ]
    -- Pick `m ≥ 1` large enough that `(((K + 1) * m + 1 : ℝ) ^ K) < (m * δ) ^ (K + 1)`!
    -- Since `(K + 1) * m + 1 ≤ (K + 2) * m`, it suffices that `(K + 2)^K * m^K < δ^(K+1) * m^(K+1)`,
    -- i.e. `(K + 2)^K / δ^(K + 1) < m`!
    obtain ⟨m, hm⟩ := exists_nat_gt (((K + 2 : ℝ) ^ K) / (δ ^ (K + 1)) + 1)
    have hm1 : 1 ≤ m := by
      have hpos : (0 : ℝ) < ((K + 2 : ℝ) ^ K) / (δ ^ (K + 1)) := by positivity
      have hm_gt : (1 : ℝ) < m := by linarith
      exact_mod_cast le_of_lt hm_gt
    let n : ℕ := (K + 1) * m
    have hn1 : 1 ≤ n := by
      have : 1 * 1 ≤ (K + 1) * m := Nat.mul_le_mul (Nat.succ_pos K) hm1
      simpa [n] using this
    refine ⟨n, hn1, ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hbern : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
    have hmd_le : (m : ℝ) * δ ≤ (1 + δ) ^ m := by linarith
    have hpow_ge : ((m : ℝ) * δ) ^ (K + 1) ≤ (1 + δ) ^ n := by
      calc
        ((m : ℝ) * δ) ^ (K + 1)
          ≤ ((1 + δ) ^ m) ^ (K + 1) := pow_le_pow_left₀ (by positivity) hmd_le (K + 1)
        _ = (1 + δ) ^ (m * (K + 1)) := (pow_mul (1 + δ) m (K + 1)).symm
        _ = (1 + δ) ^ n := by rw [Nat.mul_comm]
    have hnum_le : ((n + 1 : ℕ) : ℝ) ^ K ≤ ((K + 2 : ℝ) * (m : ℝ)) ^ K := by
      refine pow_le_pow_left₀ (by positivity) ?_ K
      have hnat : n + 1 ≤ (K + 2) * m := by
        dsimp only [n]
        have : (K + 2) * m = (K + 1) * m + m := by ring
        omega
      exact_mod_cast hnat
    have hlt : ((K + 2 : ℝ) * (m : ℝ)) ^ K < ((m : ℝ) * δ) ^ (K + 1) := by
      rw [mul_pow, mul_pow, pow_succ (m : ℝ) K]
      have h1 : (K + 2 : ℝ) ^ K < (m : ℝ) * δ ^ (K + 1) := by
        have hδp : 0 < δ ^ (K + 1) := pow_pos hδ_pos (K + 1)
        have hdiv : ((K + 2 : ℝ) ^ K) / (δ ^ (K + 1)) < (m : ℝ) := by linarith
        exact (div_lt_iff₀ hδp).mp hdiv
      have hmk : 0 < (m : ℝ) ^ K := pow_pos hm_pos K
      nlinarith
    have hlt2 : ((n + 1 : ℕ) : ℝ) ^ K < (1 / α) ^ n := by
      rw [← h1δ]; linarith
    have hαn : 0 < α ^ n := pow_pos hα_pos n
    have hmul : ((n + 1 : ℕ) : ℝ) ^ K * α ^ n < (1 / α) ^ n * α ^ n :=
      mul_lt_mul_of_pos_right hlt2 hαn
    have hinv : (1 / α) ^ n * α ^ n = 1 := by
      rw [← mul_pow, one_div_mul_cancel (ne_of_gt hα_pos), one_pow]
    linarith

end MultinomialTypes

/-! ### 4. Weighted Laminar Functional & Headline Monotonicity Theorem -/

section LaminarMonotonicityTheorem

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]

/-- Weighted laminar split functional on shared-index monomials:
`laminarVal paths w M = ∏ ℓ : Fin L, (M.cutRank (paths ℓ).target.leaves : ℝ) ^ (w ℓ)`. -/
noncomputable def laminarVal {T : LamTree J} {L : ℕ}
    (paths : Fin L → SubtreePath T) (w : Fin L → ℝ) (M : MonomialSpec J) : ℝ :=
  ∏ l : Fin L, ((M.cutRank (paths l).target.leaves : ℝ) ^ (w l))

theorem laminarVal_pos {T : LamTree J} {L : ℕ}
    (paths : Fin L → SubtreePath T) (w : Fin L → ℝ) (M : MonomialSpec J) :
    0 < laminarVal paths w M :=
  Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (by exact_mod_cast M.cutRank_pos _) _

theorem laminarVal_prodIdx {T : LamTree J} {L : ℕ}
    (paths : Fin L → SubtreePath T) (w : Fin L → ℝ)
    {ι : Type*} [Fintype ι] (Ms : ι → MonomialSpec J) :
    laminarVal paths w (MonomialSpec.prodIdx Ms) = ∏ t : ι, laminarVal paths w (Ms t) := by
  classical
  unfold laminarVal
  simp_rw [MonomialSpec.cutRank_prodIdx, Nat.cast_prod]
  have hstep : ∀ l : Fin L,
      (∏ t : ι, ((Ms t).cutRank (paths l).target.leaves : ℝ)) ^ (w l) =
      ∏ t : ι, ((Ms t).cutRank (paths l).target.leaves : ℝ) ^ (w l) := by
    intro l
    have hgen : ∀ s : Finset ι,
        (∏ t ∈ s, ((Ms t).cutRank (paths l).target.leaves : ℝ)) ^ (w l) =
        ∏ t ∈ s, ((Ms t).cutRank (paths l).target.leaves : ℝ) ^ (w l) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
    exact hgen Finset.univ
  simp_rw [hstep]
  exact Finset.prod_comm

theorem laminarVal_mul {T : LamTree J} {L : ℕ}
    (paths : Fin L → SubtreePath T) (w : Fin L → ℝ) (M₁ M₂ : MonomialSpec J) :
    laminarVal paths w (M₁.mul M₂) = laminarVal paths w M₁ * laminarVal paths w M₂ := by
  unfold MonomialSpec.mul
  rw [laminarVal_prodIdx, Fintype.prod_bool]
  rfl

theorem laminarVal_fullDiag {T : LamTree J} {L : ℕ}
    (paths : Fin L → SubtreePath T) (w : Fin L → ℝ)
    (hproper : ∀ l : Fin L, Crosses (paths l).target.leaves Finset.univ)
    (hsum : ∑ l : Fin L, w l = 1)
    (hJ : 2 ≤ Fintype.card J) {m : ℕ} (hm : 0 < m) :
    laminarVal paths w (MonomialSpec.ghz Finset.univ hJ m hm) = (m : ℝ) := by
  unfold laminarVal
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hterm : ∀ l : Fin L,
      (((MonomialSpec.ghz Finset.univ hJ m hm).cutRank (paths l).target.leaves : ℝ) ^ (w l)) =
      (m : ℝ) ^ (w l) := by
    intro l
    have hcr := MonomialSpec.cutRank_ghz (Finset.univ : Finset J) hJ m hm (paths l).target.leaves
    rw [hcr, if_pos (hproper l)]
  simp_rw [hterm]
  rw [← Real.rpow_sum_of_pos hm_pos, hsum, Real.rpow_one]

/-- Type-grouped monomial `M(c) = Δ_J(multCard c) · ∏_{t : Fin n} M_{rep c t}`. -/
noncomputable def typeMonomial {p n : ℕ} (hJ : 2 ≤ Fintype.card J)
    (Ms : Fin p → MonomialSpec J) (c : RealType p n) : MonomialSpec J :=
  (MonomialSpec.ghz Finset.univ hJ (multCard c) (multCard_pos c)).mul
    (MonomialSpec.prodIdx (fun t : Fin n => Ms (typeRep c t)))

/-- Grouping `n`-th tensor power of a direct sum of monomials by `RealType`:
`tensorProdIdx (fun _ : Fin n => directSumIdx (Ms.toTensor)) ≈ₜ directSumIdx (typeMonomial Ms).toTensor`! -/
theorem tensorPow_directSum_equiv_typeMonomials (k : Type*) [Field k]
    (hJ : 2 ≤ Fintype.card J) {p n : ℕ} (Ms : Fin p → MonomialSpec J) :
    tensorProdIdx (fun _ : Fin n => directSumIdx (fun i => (Ms i).toTensor k)) ≈ₜ
      directSumIdx (fun c : RealType p n => (typeMonomial hJ Ms c).toTensor k) := by
  classical
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  -- Step 1: Distribute `tensorProdIdx` over `directSumIdx`!
  have h1 := tensorProdIdx_directSumIdx_equiv (n := n) (fun i => (Ms i).toTensor k)
  -- Step 2: Reindex `Fin n → Fin p` as `Σ c : RealType p n, TypeFiber c`!
  let eTot : (Σ c : RealType p n, TypeFiber c) ≃ (Fin n → Fin p) :=
    { toFun := fun s => s.2.1
      invFun := fun f => ⟨⟨histOf f, ⟨f, rfl⟩⟩, ⟨f, rfl⟩⟩
      left_inv := fun ⟨⟨c, hc⟩, ⟨f, hf⟩⟩ => by
        change (⟨⟨histOf f, ⟨f, rfl⟩⟩, ⟨f, rfl⟩⟩ : Σ c : RealType p n, TypeFiber c) = ⟨⟨c, hc⟩, ⟨f, hf⟩⟩
        have hcf : histOf f = c := hf
        subst hcf; rfl
      right_inv := fun _ => rfl }
  have h2 := SiteTensor.equiv_symm
    (directSumIdx_reindex_equiv eTot (fun f : Fin n → Fin p => tensorProdIdx (fun t => (Ms (f t)).toTensor k)))
  -- Step 3: Unflatten `directSumIdx` over `Σ c, TypeFiber c`!
  have h3 := SiteTensor.equiv_symm
    (directSumIdx_sigma_equiv
      (fun (c : RealType p n) (f : TypeFiber c) => tensorProdIdx (fun t : Fin n => (Ms (f.1 t)).toTensor k)))
  -- Step 4: On each fiber `c`, every `f : TypeFiber c` is equivalent to `prodIdx (Ms ∘ typeRep c)`,
  -- and reindexing `TypeFiber c ≃ Fin (multCard c)` turns the fiber sum into `(typeMonomial hJ Ms c).toTensor`!
  have h4 : directSumIdx (fun c : RealType p n =>
        directSumIdx (fun f : TypeFiber c => tensorProdIdx (fun t => (Ms (f.1 t)).toTensor k))) ≈ₜ
      directSumIdx (fun c : RealType p n => (typeMonomial hJ Ms c).toTensor k) := by
    have hfib : ∀ c : RealType p n,
        directSumIdx (fun f : TypeFiber c => tensorProdIdx (fun t => (Ms (f.1 t)).toTensor k)) ≈ₜ
        (typeMonomial hJ Ms c).toTensor k := by
      intro c
      let Mrep := MonomialSpec.prodIdx (fun t : Fin n => Ms (typeRep c t))
      have heach : ∀ f : TypeFiber c,
          tensorProdIdx (fun t => (Ms (f.1 t)).toTensor k) ≈ₜ Mrep.toTensor k := by
        intro f
        rcases exists_perm_of_histOf_eq (f.2.trans (histOf_typeRep c).symm) with ⟨σ, hσ⟩
        have ha : tensorProdIdx (fun t => (Ms (f.1 t)).toTensor k) ≈ₜ
            tensorProdIdx (fun t => (Ms (f.1 (σ t))).toTensor k) :=
          SiteTensor.equiv_symm (tensorProdIdx_reindex_equiv σ (fun t => (Ms (f.1 t)).toTensor k))
        have hb : tensorProdIdx (fun t => (Ms (f.1 (σ t))).toTensor k) =
            tensorProdIdx (fun t => (Ms (typeRep c t)).toTensor k) := by
          congr 1; funext t; rw [hσ t]
        rw [hb] at ha
        exact SiteTensor.equiv_trans ha (SiteTensor.equiv_symm (MonomialSpec.toTensor_prodIdx_equiv k _))
      have hsum_eq : directSumIdx (fun f : TypeFiber c => tensorProdIdx (fun t => (Ms (f.1 t)).toTensor k)) ≈ₜ
          directSumIdx (fun _ : TypeFiber c => Mrep.toTensor k) :=
        ⟨directSumIdx_restrict_mono (fun f => (heach f).1),
         directSumIdx_restrict_mono (fun f => (heach f).2)⟩
      let eFib : Fin (multCard c) ≃ TypeFiber c := (Fintype.equivFin (TypeFiber c)).symm
      have hreidx : directSumIdx (fun _ : TypeFiber c => Mrep.toTensor k) ≈ₜ
          directSumIdx (fun _ : Fin (multCard c) => Mrep.toTensor k) :=
        SiteTensor.equiv_symm (directSumIdx_reindex_equiv eFib (fun _ : TypeFiber c => Mrep.toTensor k))
      have hghz := MonomialSpec.directSumIdx_const_equiv_mul_ghz k hJ (multCard_pos c) Mrep
      exact SiteTensor.equiv_trans hsum_eq (SiteTensor.equiv_trans hreidx hghz)
    exact ⟨directSumIdx_restrict_mono (fun c => (hfib c).1),
           directSumIdx_restrict_mono (fun c => (hfib c).2)⟩
  exact SiteTensor.equiv_trans h1 (SiteTensor.equiv_trans h2 (SiteTensor.equiv_trans h3 h4))

/-- **HEADLINE THEOREM (Weighted Laminar Monotonicity over EVERY Field `k`)**:
Let `T : LamTree J` be a valid covering binary laminar tree on `J` (`2 ≤ |J|`),
`paths : Fin L → SubtreePath T` proper subtree paths (`Crosses (paths ℓ).target.leaves univ`),
and `w : Fin L → ℝ` nonnegative weights summing to `1`.
If two finite direct sums of shared-index monomials satisfy
$$\bigoplus_{i : \mathrm{Fin}\ p} M_i \;\le_t\; \bigoplus_{j : \mathrm{Fin}\ s} N_j,$$
then
$$\sum_{i : \mathrm{Fin}\ p} f(M_i) \;\le\; \sum_{j : \mathrm{Fin}\ s} f(N_j)!$$ -/
theorem laminar_monomial_sum_mono
    {T : LamTree J} (hval : T.IsValid) (hcover : T.leaves = Finset.univ)
    (hJ : 2 ≤ Fintype.card J)
    {L : ℕ} (paths : Fin L → SubtreePath T)
    (hproper : ∀ l : Fin L, Crosses (paths l).target.leaves Finset.univ)
    (w : Fin L → ℝ) (hw : ∀ l : Fin L, 0 ≤ w l) (hw_sum : ∑ l : Fin L, w l = 1)
    {p s : ℕ} (Ms : Fin p → MonomialSpec J) (Ns : Fin s → MonomialSpec J)
    (hres : directSumIdx (fun i => (Ms i).toTensor k) ≤ₜ
            directSumIdx (fun j => (Ns j).toTensor k)) :
    ∑ i : Fin p, laminarVal paths w (Ms i) ≤
    ∑ j : Fin s, laminarVal paths w (Ns j) := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  by_contra hlt
  push_neg at hlt
  set S_M : ℝ := ∑ i : Fin p, laminarVal paths w (Ms i)
  set S_N : ℝ := ∑ j : Fin s, laminarVal paths w (Ns j)
  have hSN_nn : 0 ≤ S_N := Finset.sum_nonneg fun j _ => le_of_lt (laminarVal_pos paths w (Ns j))
  have hSM_pos : 0 < S_M := lt_of_le_of_lt hSN_nn hlt
  set α : ℝ := S_N / S_M
  have hα0 : 0 ≤ α := div_nonneg hSN_nn (le_of_lt hSM_pos)
  have hα1 : α < 1 := (div_lt_one hSM_pos).mpr hlt
  -- Choose `n ≥ 1` so that `(n + 1)^(p + s) * α^n < 1`!
  obtain ⟨n, hn1, hdom⟩ := exists_poly_mul_pow_lt_one (p + s) hα0 hα1
  -- Step 1: Take `n`-th tensor powers and group BOTH sides by `RealType`!
  have hpow_res :
      directSumIdx (fun c : RealType p n => (typeMonomial hJ Ms c).toTensor k) ≤ₜ
      directSumIdx (fun d : RealType s n => (typeMonomial hJ Ns d).toTensor k) := by
    have hL := (tensorPow_directSum_equiv_typeMonomials k hJ (n := n) Ms).2
    have hM := tensorProdIdx_restrict_mono (fun _ : Fin n => hres)
    have hR := (tensorPow_directSum_equiv_typeMonomials k hJ (n := n) Ns).1
    exact SiteTensor.restrict_trans hL (SiteTensor.restrict_trans hM hR)
  -- Step 2: Evaluate `laminarVal` on type monomials!
  have hval_M : ∀ c : RealType p n,
      laminarVal paths w (typeMonomial hJ Ms c) =
      (multCard c : ℝ) * ∏ t : Fin n, laminarVal paths w (Ms (typeRep c t)) := by
    intro c
    unfold typeMonomial
    rw [laminarVal_mul, laminarVal_fullDiag paths w hproper hw_sum hJ (multCard_pos c),
        laminarVal_prodIdx]
  have hval_N : ∀ d : RealType s n,
      laminarVal paths w (typeMonomial hJ Ns d) =
      (multCard d : ℝ) * ∏ t : Fin n, laminarVal paths w (Ns (typeRep d t)) := by
    intro d
    unfold typeMonomial
    rw [laminarVal_mul, laminarVal_fullDiag paths w hproper hw_sum hJ (multCard_pos d),
        laminarVal_prodIdx]
  -- Step 3: Pigeonhole on LHS types: pick `c* : RealType p n` with
  -- `laminarVal (typeMonomial Ms c*) ≥ S_M^n / (n + 1)^p`!
  have hsum_M : ∑ c : RealType p n, laminarVal paths w (typeMonomial hJ Ms c) = S_M ^ n := by
    simp_rw [hval_M]
    exact sum_realType_eq_pow (fun i => laminarVal paths w (Ms i))
  have hsum_N : ∑ d : RealType s n, laminarVal paths w (typeMonomial hJ Ns d) = S_N ^ n := by
    simp_rw [hval_N]
    exact sum_realType_eq_pow (fun j => laminarVal paths w (Ns j))
  have hne_c : (Finset.univ : Finset (RealType p n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_M
    exact ne_of_gt (pow_pos hSM_pos n) hsum_M.symm
  obtain ⟨cStar, _, hcStar_max⟩ :=
    Finset.exists_max_image Finset.univ (fun c : RealType p n => laminarVal paths w (typeMonomial hJ Ms c)) hne_c
  have hcStar_lb : S_M ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ p * laminarVal paths w (typeMonomial hJ Ms cStar) := by
    have h1 : S_M ^ n ≤ (Fintype.card (RealType p n) : ℝ) * laminarVal paths w (typeMonomial hJ Ms cStar) := by
      rw [← hsum_M]
      calc
        ∑ c : RealType p n, laminarVal paths w (typeMonomial hJ Ms c)
          ≤ ∑ _c : RealType p n, laminarVal paths w (typeMonomial hJ Ms cStar) :=
            Finset.sum_le_sum fun c _ => hcStar_max c (Finset.mem_univ c)
        _ = (Fintype.card (RealType p n) : ℝ) * laminarVal paths w (typeMonomial hJ Ms cStar) := by simp
    have hcard_le : (Fintype.card (RealType p n) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ p := by
      exact_mod_cast card_realType_le p n
    have hv_nn : 0 ≤ laminarVal paths w (typeMonomial hJ Ms cStar) := le_of_lt (laminarVal_pos _ _ _)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_le hv_nn)
  -- Step 4: Project LHS to single monomial `M* = typeMonomial hJ Ms cStar` and split RHS restriction!
  let Mstar := typeMonomial hJ Ms cStar
  have hMstar_res : Mstar.toTensor k ≤ₜ
      directSumIdx (fun d : RealType s n => (typeMonomial hJ Ns d).toTensor k) :=
    SiteTensor.restrict_trans
      (restrict_directSumIdx_single (fun c : RealType p n => (typeMonomial hJ Ms c).toTensor k) cStar)
      hpow_res
  obtain ⟨D, hD_dims, hD_res, hD_sum⟩ := restrict_directSumIdx_decomp hMstar_res
  -- Step 5: For EVERY RHS type `d : RealType s n`, find a path `l(d) : Fin L` where
  -- `rank_{l(d)}(D d) / cutRank_{l(d)}(M*) ≤ (n + 1)^p * α^n`!
  have hbound_d : ∀ d : RealType s n,
      ∃ l : Fin L,
        ((flattenMatrix (paths l).cut (D d)).rank : ℝ) /
          (Mstar.cutRank (paths l).target.leaves : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ p * α ^ n := by
    intro d
    let Nd := typeMonomial hJ Ns d
    have hNd_le : laminarVal paths w Nd ≤ S_N ^ n := by
      rw [← hsum_N]
      exact Finset.single_le_sum (f := fun d' : RealType s n => laminarVal paths w (typeMonomial hJ Ns d'))
        (fun d' _ => le_of_lt (laminarVal_pos paths w _)) (Finset.mem_univ d)
    have hMstar_pos : 0 < laminarVal paths w Mstar := laminarVal_pos paths w Mstar
    have hratio : laminarVal paths w Nd / laminarVal paths w Mstar ≤ ((n + 1 : ℕ) : ℝ) ^ p * α ^ n := by
      rw [div_le_iff₀ hMstar_pos]
      have hSMn_pos : 0 < S_M ^ n := pow_pos hSM_pos n
      have hα_eq : α ^ n * S_M ^ n = S_N ^ n := by
        dsimp only [α]; rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hSMn_pos)]
      have hnp_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ p := by positivity
      calc
        laminarVal paths w Nd ≤ S_N ^ n := hNd_le
        _ = α ^ n * S_M ^ n := hα_eq.symm
        _ ≤ α ^ n * (((n + 1 : ℕ) : ℝ) ^ p * laminarVal paths w Mstar) :=
            mul_le_mul_of_nonneg_left hcStar_lb (pow_nonneg hα0 n)
        _ = ((n + 1 : ℕ) : ℝ) ^ p * α ^ n * laminarVal paths w Mstar := by ring
    -- Express `laminarVal Nd / laminarVal Mstar` as `∏ l, (cutRank_l Nd / cutRank_l Mstar)^(w l)`!
    have hprod_eq :
        ∏ l : Fin L, ((Nd.cutRank (paths l).target.leaves : ℝ) /
                      (Mstar.cutRank (paths l).target.leaves : ℝ)) ^ (w l) =
        laminarVal paths w Nd / laminarVal paths w Mstar := by
      unfold laminarVal
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) (w l)
    rw [← hprod_eq] at hratio
    obtain ⟨l, hl⟩ := exists_le_of_prod_rpow_le hw hw_sum
      (fun l => div_pos (by exact_mod_cast Nd.cutRank_pos _) (by exact_mod_cast Mstar.cutRank_pos _))
      hratio
    refine ⟨l, le_trans ?_ hl⟩
    have hrank_le : (flattenMatrix (paths l).cut (D d)).rank ≤ Nd.cutRank (paths l).target.leaves :=
      le_trans (flattenMatrix_restrict_mono (paths l).cut (hD_res d))
        (MonomialSpec.toTensor_flatteningRank_le k Nd (paths l).target.leaves)
    have hcr_pos : (0 : ℝ) < (Mstar.cutRank (paths l).target.leaves : ℝ) := by
      exact_mod_cast Mstar.cutRank_pos _
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrank_le) (le_of_lt hcr_pos)
  choose lOf hlOf using hbound_d
  -- Step 6: Apply our Concrete Laminar Small-Rank Obstruction Theorem (`LaminarDecomposition.lean`)!
  have hobs :
      1 ≤ ∑ d : RealType s n,
        ((flattenMatrix (paths (lOf d)).cut (D d)).rank : ℝ) /
          (Mstar.cutRank (paths (lOf d)).target.leaves : ℝ) :=
    laminar_siteTensor_decomposition_obstruction k Mstar.S Mstar.q Mstar.hcard Mstar.hq
      hval hcover D hD_dims hD_sum (fun d => paths (lOf d))
  -- Step 7: Sum the per-type upper bounds over all `≤ (n + 1)^s` types `d` → `< 1`, contradiction!
  have hsum_le :
      ∑ d : RealType s n,
        ((flattenMatrix (paths (lOf d)).cut (D d)).rank : ℝ) /
          (Mstar.cutRank (paths (lOf d)).target.leaves : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (p + s) * α ^ n := by
    calc
      ∑ d : RealType s n,
          ((flattenMatrix (paths (lOf d)).cut (D d)).rank : ℝ) /
            (Mstar.cutRank (paths (lOf d)).target.leaves : ℝ)
        ≤ ∑ _d : RealType s n, ((n + 1 : ℕ) : ℝ) ^ p * α ^ n :=
          Finset.sum_le_sum fun d _ => hlOf d
      _ = (Fintype.card (RealType s n) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ p * α ^ n) := by simp
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ s * (((n + 1 : ℕ) : ℝ) ^ p * α ^ n) := by
          have hcard : (Fintype.card (RealType s n) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ s := by
            exact_mod_cast card_realType_le s n
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ (p + s) * α ^ n := by
          rw [pow_add]; ring
  linarith

end LaminarMonotonicityTheorem

end LaminarMonotonicity

end HyperbolicTensorSpectrum
