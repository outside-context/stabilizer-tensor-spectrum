import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Rat.Floor
import HyperbolicTensorSpectrum.SiteTensor
import HyperbolicTensorSpectrum.FlatteningRank
import HyperbolicTensorSpectrum.LaminarMonotonicity

/-!
# Zero-Axiom Strassen Strict Comparison & Monomial Extension (ETG Lemma 2.2 & Theorem 3.1)

This module proves Strassen's strict spectral comparison lemma and monomial extension theorem
completely from first principles in Lean `v4.36.0` (ZERO custom axioms, 0 `sorry`, strictly within
`[propext, Classical.choice, Quot.sound]`):

1. **Tensor Quotient Semiring (`TQ k J`)**:
   The quotient of `SiteTensor k J` modulo mutual restriction `≈ₜ` is a partially ordered
   `CommSemiring` with `0 = ⟦zero⟧`, `1 = ⟦one⟧`, `+ = ⊕ₛ`, `* = ⊗ₛ`, where every tensor `x`
   admits an integer upper bound `x ≤ (N : TQ k J)` (via `X ≤ₜ Δ_univ(∏ j, X.dims j)`) and
   every nonzero tensor satisfies `1 ≤ x`.
2. **Localized Rational Algebra (`LocAlg k J`) & Positive Cone (`inP`)**:
   Equivalence classes of triples `(a, b, s)` (`s ≠ 0`) representing `(a - b) / s`, forming a
   `CommRing` and `ℚ`-algebra with positive cone `inP ⟦(a, b, s)⟧ ↔ ∃ t ≠ 0, ∃ w, t*b + w ≤ t*a + w`.
   Evaluating at our concrete `flatteningSpectralPoint` proves `¬ inP (-1)` (for `2 ≤ |J|`).
3. **Positive Cone Separation & Extreme State Multiplicativity**:
   - Zorn's lemma (`zorn_le_nonempty`) extends `ℚ · 1` to a `ℚ`-linear functional positive on
     `P' = P - ℚ≥0 · z₀` (for `z₀ ∉ P`), giving a state with `ℓ z₀ ≤ 0`.
   - Tychonoff compactness (`isCompact_univ_pi`) of `StateSet` plus Zorn's lemma on nonempty
     closed faces (`zorn_superset_nonempty` + Cantor intersection) yields an extreme state `ℓ`
     with `ℓ z₀ ≤ 0`.
   - The `u = s/(1+s), v = 1/(1+s)` decomposition proves `ℓ` is multiplicative on `TQ k J`,
     giving a genuine `SpectralPoint k J` with `ℓ z₀ ≤ 0`.
4. **Strict Spectral Comparison (`strict_spectral_comparison`, ETG Lemma 2.2)**:
   For nonzero `X, Y : SiteTensor k J`, if `F X < F Y` for every `F : SpectralPoint k J`,
   then there exists `K ≥ 1` such that `X^m ≤ₜ K • Y^m` for every `m ≥ 1`.
5. **Monomial Extension (`strassen_monomial_extension`, ETG Thm. 3.1 lines 1184–1205)**:
   Any positive multiplicative functional `val : MonomialSpec J → ℝ` satisfying `val(Δ_univ(m)) = m`
   and finite direct-sum monotonicity on shared-index monomials extends to a full
   `SpectralPoint k J` attaining `F (M.toTensor k) = val M` for EVERY `M : MonomialSpec J`!
-/

open scoped BigOperators
open HyperbolicTensorSpectrum.SiteTensor
open HyperbolicTensorSpectrum.LaminarDecomposition
open HyperbolicTensorSpectrum.LaminarMonotonicity

namespace HyperbolicTensorSpectrum

namespace StrassenExtension

section SemiringLaws

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

private theorem directSum_coeff_eq_zero {X Y : SiteTensor k J}
    {idx : ∀ j : J, Fin ((X ⊕ₛ Y).dims j)}
    (hL : ¬ ∀ j : J, (finSumFinEquiv.symm (idx j)).isLeft)
    (hR : ¬ ∀ j : J, (finSumFinEquiv.symm (idx j)).isRight) :
    (X ⊕ₛ Y).coeff idx = 0 := by
  change (if h : ∀ j : J, (finSumFinEquiv.symm (idx j)).isLeft then _ else
          if h : ∀ j : J, (finSumFinEquiv.symm (idx j)).isRight then _ else 0) = 0
  rw [dif_neg hL, dif_neg hR]

theorem directSum_restrict_mono {X₁ X₂ Y₁ Y₂ : SiteTensor k J}
    (hX : X₁ ≤ₜ X₂) (hY : Y₁ ≤ₜ Y₂) :
    (X₁ ⊕ₛ Y₁) ≤ₜ (X₂ ⊕ₛ Y₂) := by
  rcases hX with ⟨A₁, hA₁⟩
  rcases hY with ⟨A₂, hA₂⟩
  refine ⟨fun j r c =>
    match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | .inl r₁, .inl c₁ => A₁ j r₁ c₁
    | .inr r₂, .inr c₂ => A₂ j r₂ c₂
    | _, _ => 0, fun idx => ?_⟩
  by_cases hL : ∀ j : J, (finSumFinEquiv.symm (idx j)).isLeft
  · let a : ∀ j : J, Fin (X₁.dims j) := fun j =>
      match h : finSumFinEquiv.symm (idx j) with
      | .inl x => x
      | .inr _ => False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
    have hidx : idx = inlIdx a := by
      funext j; apply finSumFinEquiv.symm.injective
      cases h : finSumFinEquiv.symm (idx j) with
      | inl x => simp only [inlIdx, Equiv.symm_apply_apply, a]; split <;> simp_all
      | inr _ => exact False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
    rw [hidx, directSum_coeff_inl, hA₁ a]
    symm
    have hinj : Function.Injective (inlIdx (X := X₂) (Y := Y₂)) := by
      intro u₁ u₂ heq; funext j
      have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
      simpa [inlIdx] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (inlIdx (X := X₂) (Y := Y₂))))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [directSum_coeff_inl]
      congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      simp [inlIdx]
    · intro i' _ hnot
      by_cases hL' : ∀ j : J, (finSumFinEquiv.symm (i' j)).isLeft
      · exfalso; apply hnot; rw [Finset.mem_image]
        let u : ∀ j : J, Fin (X₂.dims j) := fun j =>
          match h : finSumFinEquiv.symm (i' j) with
          | .inl x => x
          | .inr _ => False.elim (by have := hL' j; rw [h] at this; exact Bool.noConfusion this)
        refine ⟨u, Finset.mem_univ _, ?_⟩
        funext j; apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (i' j) with
        | inl x => simp only [inlIdx, Equiv.symm_apply_apply, u]; split <;> simp_all
        | inr _ => exact False.elim (by have := hL' j; rw [h] at this; exact Bool.noConfusion this)
      · push Not at hL'; rcases hL' with ⟨j₀, hj₀⟩
        have h0 : (∏ j : J, match finSumFinEquiv.symm (inlIdx a j), finSumFinEquiv.symm (i' j) with
            | .inl r₁, .inl c₁ => A₁ j r₁ c₁ | .inr r₂, .inr c₂ => A₂ j r₂ c₂ | _, _ => 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          simp only [inlIdx, Equiv.symm_apply_apply]
          cases h : finSumFinEquiv.symm (i' j₀) with
          | inl _ => exfalso; rw [h] at hj₀; exact hj₀ rfl
          | inr _ => rfl
        rw [h0, zero_mul]
  · by_cases hR : ∀ j : J, (finSumFinEquiv.symm (idx j)).isRight
    · let b : ∀ j : J, Fin (Y₁.dims j) := fun j =>
        match h : finSumFinEquiv.symm (idx j) with
        | .inr y => y
        | .inl _ => False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      have hidx : idx = inrIdx b := by
        funext j; apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (idx j) with
        | inr y => simp only [inrIdx, Equiv.symm_apply_apply, b]; split <;> simp_all
        | inl _ => exact False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      rw [hidx, directSum_coeff_inr, hA₂ b]
      symm
      have hinj : Function.Injective (inrIdx (X := X₂) (Y := Y₂)) := by
        intro u₁ u₂ heq; funext j
        have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
        simpa [inrIdx] using this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (inrIdx (X := X₂) (Y := Y₂))))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [directSum_coeff_inr]
        congr 1; refine Finset.prod_congr rfl fun j _ => ?_
        simp [inrIdx]
      · intro i' _ hnot
        by_cases hR' : ∀ j : J, (finSumFinEquiv.symm (i' j)).isRight
        · exfalso; apply hnot; rw [Finset.mem_image]
          let u : ∀ j : J, Fin (Y₂.dims j) := fun j =>
            match h : finSumFinEquiv.symm (i' j) with
            | .inr y => y
            | .inl _ => False.elim (by have := hR' j; rw [h] at this; exact Bool.noConfusion this)
          refine ⟨u, Finset.mem_univ _, ?_⟩
          funext j; apply finSumFinEquiv.symm.injective
          cases h : finSumFinEquiv.symm (i' j) with
          | inr y => simp only [inrIdx, Equiv.symm_apply_apply, u]; split <;> simp_all
          | inl _ => exact False.elim (by have := hR' j; rw [h] at this; exact Bool.noConfusion this)
        · push Not at hR'; rcases hR' with ⟨j₀, hj₀⟩
          have h0 : (∏ j : J, match finSumFinEquiv.symm (inrIdx b j), finSumFinEquiv.symm (i' j) with
              | .inl r₁, .inl c₁ => A₁ j r₁ c₁ | .inr r₂, .inr c₂ => A₂ j r₂ c₂ | _, _ => 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            simp only [inrIdx, Equiv.symm_apply_apply]
            cases h : finSumFinEquiv.symm (i' j₀) with
            | inr _ => exfalso; rw [h] at hj₀; exact hj₀ rfl
            | inl _ => rfl
          rw [h0, zero_mul]
    · have hLHS : (X₁ ⊕ₛ Y₁).coeff idx = 0 := by simp [directSum, hL, hR]
      rw [hLHS]; symm
      refine Finset.sum_eq_zero fun i' _ => ?_
      by_cases hL' : ∀ j : J, (finSumFinEquiv.symm (i' j)).isLeft
      · push Not at hL; rcases hL with ⟨j₀, hj₀⟩
        have h0 : (∏ j : J, match finSumFinEquiv.symm (idx j), finSumFinEquiv.symm (i' j) with
            | .inl r₁, .inl c₁ => A₁ j r₁ c₁ | .inr r₂, .inr c₂ => A₂ j r₂ c₂ | _, _ => 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          cases h1 : finSumFinEquiv.symm (idx j₀) with
          | inl _ => exfalso; rw [h1] at hj₀; exact hj₀ rfl
          | inr _ =>
            cases h2 : finSumFinEquiv.symm (i' j₀) with
            | inl _ => rfl
            | inr _ => exfalso; have := hL' j₀; rw [h2] at this; exact Bool.noConfusion this
        rw [h0, zero_mul]
      · by_cases hR' : ∀ j : J, (finSumFinEquiv.symm (i' j)).isRight
        · push Not at hR; rcases hR with ⟨j₀, hj₀⟩
          have h0 : (∏ j : J, match finSumFinEquiv.symm (idx j), finSumFinEquiv.symm (i' j) with
              | .inl r₁, .inl c₁ => A₁ j r₁ c₁ | .inr r₂, .inr c₂ => A₂ j r₂ c₂ | _, _ => 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            cases h1 : finSumFinEquiv.symm (idx j₀) with
            | inr _ => exfalso; rw [h1] at hj₀; exact hj₀ rfl
            | inl _ =>
              cases h2 : finSumFinEquiv.symm (i' j₀) with
              | inr _ => rfl
              | inl _ => exfalso; have := hR' j₀; rw [h2] at this; exact Bool.noConfusion this
          rw [h0, zero_mul]
        · have h0 : (X₂ ⊕ₛ Y₂).coeff i' = 0 := by simp [directSum, hL', hR']
          rw [h0, mul_zero]

theorem directSum_comm (X Y : SiteTensor k J) : (X ⊕ₛ Y) ≈ₜ (Y ⊕ₛ X) := by
  let e (j : J) : Fin ((X ⊕ₛ Y).dims j) ≃ Fin ((Y ⊕ₛ X).dims j) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have he_symm : ∀ (j : J) (x : Fin ((X ⊕ₛ Y).dims j)),
      finSumFinEquiv.symm (e j x) = (Equiv.sumComm _ _) (finSumFinEquiv.symm x) := fun j x => by
    dsimp only [e, Equiv.trans_apply]; exact finSumFinEquiv.symm_apply_apply _
  refine equiv_of_siteBijection e fun idx => ?_
  by_cases hL : ∀ j : J, (finSumFinEquiv.symm (idx j)).isLeft
  · let a : ∀ j : J, Fin (X.dims j) := fun j =>
      match h : finSumFinEquiv.symm (idx j) with
      | .inl x => x
      | .inr _ => False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
    have hidx : idx = inlIdx a := by
      funext j; apply finSumFinEquiv.symm.injective
      cases h : finSumFinEquiv.symm (idx j) with
      | inl x => simp only [inlIdx, Equiv.symm_apply_apply, a]; split <;> simp_all
      | inr _ => exact False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
    have he : (fun j => e j (idx j)) = inrIdx a := by
      funext j; apply finSumFinEquiv.symm.injective
      rw [he_symm, hidx]; dsimp only [inlIdx, inrIdx]; rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]; rfl
    rw [he, hidx, directSum_coeff_inl, directSum_coeff_inr]
  · by_cases hR : ∀ j : J, (finSumFinEquiv.symm (idx j)).isRight
    · let b : ∀ j : J, Fin (Y.dims j) := fun j =>
        match h : finSumFinEquiv.symm (idx j) with
        | .inr y => y
        | .inl _ => False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      have hidx : idx = inrIdx b := by
        funext j; apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (idx j) with
        | inr y => simp only [inrIdx, Equiv.symm_apply_apply, b]; split <;> simp_all
        | inl _ => exact False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      have he : (fun j => e j (idx j)) = inlIdx b := by
        funext j; apply finSumFinEquiv.symm.injective
        rw [he_symm, hidx]; dsimp only [inlIdx, inrIdx]; rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]; rfl
      rw [he, hidx, directSum_coeff_inr, directSum_coeff_inl]
    · have h1 : (X ⊕ₛ Y).coeff idx = 0 := by simp [directSum, hL, hR]
      have hL' : ¬ ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isLeft := by
        intro h; apply hR; intro j; have hj := h j
        rw [he_symm] at hj
        cases hx : finSumFinEquiv.symm (idx j) with
        | inl _ => rw [hx] at hj; exact Bool.noConfusion hj
        | inr _ => rfl
      have hR' : ¬ ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isRight := by
        intro h; apply hL; intro j; have hj := h j
        rw [he_symm] at hj
        cases hx : finSumFinEquiv.symm (idx j) with
        | inl _ => rfl
        | inr _ => rw [hx] at hj; exact Bool.noConfusion hj
      have h2 : (Y ⊕ₛ X).coeff (fun j => e j (idx j)) = 0 := directSum_coeff_eq_zero hL' hR'
      rw [h1, h2]

theorem directSum_assoc (X Y Z : SiteTensor k J) :
    ((X ⊕ₛ Y) ⊕ₛ Z) ≈ₜ (X ⊕ₛ (Y ⊕ₛ Z)) := by
  let e (j : J) : Fin (((X ⊕ₛ Y) ⊕ₛ Z).dims j) ≃ Fin ((X ⊕ₛ (Y ⊕ₛ Z)).dims j) :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans
          ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)))
  refine equiv_of_siteBijection e fun idx => ?_
  let u (j : J) : Fin (X.dims j + Y.dims j) ⊕ Fin (Z.dims j) := finSumFinEquiv.symm (idx j)
  let tag (j : J) : (Fin (X.dims j) ⊕ Fin (Y.dims j)) ⊕ Fin (Z.dims j) :=
    (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)) (u j)
  have he_symm : ∀ j : J,
      finSumFinEquiv.symm (e j (idx j)) =
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv) ((Equiv.sumAssoc _ _ _) (tag j)) := fun j => by
    dsimp only [e, tag, u, Equiv.trans_apply]; exact finSumFinEquiv.symm_apply_apply _
  by_cases hX : ∀ j : J, ∃ x, tag j = Sum.inl (Sum.inl x)
  · choose a ha using hX
    have hidx : idx = inlIdx (inlIdx a) := by
      funext j
      have h1 : (Equiv.sumCongr (finSumFinEquiv (m := X.dims j) (n := Y.dims j)).symm
          (Equiv.refl (Fin (Z.dims j)))).symm (tag j) =
          Sum.inl (finSumFinEquiv (Sum.inl (a j))) := by
        rw [ha j]; rfl
      have hu : u j = Sum.inl (inlIdx a j) := by
        dsimp only [tag] at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      apply finSumFinEquiv.symm.injective
      exact hu.trans (finSumFinEquiv.symm_apply_apply _).symm
    have he : (fun j => e j (idx j)) = inlIdx a := by
      funext j; apply finSumFinEquiv.symm.injective
      rw [he_symm, ha j]; dsimp only [inlIdx]; rw [finSumFinEquiv.symm_apply_apply]; rfl
    rw [he, hidx, directSum_coeff_inl, directSum_coeff_inl, directSum_coeff_inl]
  · by_cases hY : ∀ j : J, ∃ y, tag j = Sum.inl (Sum.inr y)
    · choose b hb using hY
      have hidx : idx = inlIdx (inrIdx b) := by
        funext j
        have h1 : (Equiv.sumCongr (finSumFinEquiv (m := X.dims j) (n := Y.dims j)).symm
            (Equiv.refl (Fin (Z.dims j)))).symm (tag j) =
            Sum.inl (finSumFinEquiv (Sum.inr (b j))) := by
          rw [hb j]; rfl
        have hu : u j = Sum.inl (inrIdx b j) := by
          dsimp only [tag] at h1
          rw [Equiv.symm_apply_apply] at h1
          exact h1
        apply finSumFinEquiv.symm.injective
        exact hu.trans (finSumFinEquiv.symm_apply_apply _).symm
      have he : (fun j => e j (idx j)) = inrIdx (inlIdx b) := by
        funext j; apply finSumFinEquiv.symm.injective
        rw [he_symm, hb j]; dsimp only [inlIdx, inrIdx]; rw [finSumFinEquiv.symm_apply_apply]; rfl
      rw [he, hidx, directSum_coeff_inl, directSum_coeff_inr, directSum_coeff_inr, directSum_coeff_inl]
    · by_cases hZ : ∀ j : J, ∃ z, tag j = Sum.inr z
      · choose c hc using hZ
        have hidx : idx = inrIdx c := by
          funext j
          have h1 : (Equiv.sumCongr (finSumFinEquiv (m := X.dims j) (n := Y.dims j)).symm
              (Equiv.refl (Fin (Z.dims j)))).symm (tag j) =
              Sum.inr (c j) := by
            rw [hc j]; rfl
          have hu : u j = Sum.inr (c j) := by
            dsimp only [tag] at h1
            rw [Equiv.symm_apply_apply] at h1
            exact h1
          apply finSumFinEquiv.symm.injective
          exact hu.trans (finSumFinEquiv.symm_apply_apply _).symm
        have he : (fun j => e j (idx j)) = inrIdx (inrIdx c) := by
          funext j; apply finSumFinEquiv.symm.injective
          rw [he_symm, hc j]; dsimp only [inrIdx]; rw [finSumFinEquiv.symm_apply_apply]; rfl
        rw [he, hidx, directSum_coeff_inr, directSum_coeff_inr, directSum_coeff_inr]
      · -- Both sides vanish!
        have hLHS : ((X ⊕ₛ Y) ⊕ₛ Z).coeff idx = 0 := by
          by_cases hL : ∀ j : J, (finSumFinEquiv.symm (idx j)).isLeft
          · let ab : ∀ j : J, Fin ((X ⊕ₛ Y).dims j) := fun j =>
              match h : finSumFinEquiv.symm (idx j) with
              | .inl v => v
              | .inr _ => False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
            have hidx : idx = inlIdx ab := by
              funext j; apply finSumFinEquiv.symm.injective
              cases h : finSumFinEquiv.symm (idx j) with
              | inl v => simp only [inlIdx, Equiv.symm_apply_apply, ab]; split <;> simp_all
              | inr _ => exact False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
            have htag_ab : ∀ j : J, tag j = Sum.inl (finSumFinEquiv.symm (ab j)) := fun j => by
              have hu : u j = Sum.inl (ab j) := by
                dsimp only [u]; rw [hidx]; dsimp only [inlIdx]; exact finSumFinEquiv.symm_apply_apply _
              dsimp only [tag]; rw [hu]; rfl
            rw [hidx, directSum_coeff_inl]
            have hL2 : ¬ ∀ j : J, (finSumFinEquiv.symm (ab j)).isLeft := by
              intro h; apply hX; intro j
              cases hu : finSumFinEquiv.symm (ab j) with
              | inl x => exact ⟨x, by rw [htag_ab j, hu]⟩
              | inr _ => have := h j; rw [hu] at this; exact Bool.noConfusion this
            have hR2 : ¬ ∀ j : J, (finSumFinEquiv.symm (ab j)).isRight := by
              intro h; apply hY; intro j
              cases hu : finSumFinEquiv.symm (ab j) with
              | inr y => exact ⟨y, by rw [htag_ab j, hu]⟩
              | inl _ => have := h j; rw [hu] at this; exact Bool.noConfusion this
            exact directSum_coeff_eq_zero hL2 hR2
          · have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (idx j)).isRight := by
              intro h; apply hZ; intro j
              cases hu : u j with
              | inr z => exact ⟨z, by dsimp only [tag]; rw [hu]; rfl⟩
              | inl _ => have := h j; change (u j).isRight = true at this; rw [hu] at this; exact Bool.noConfusion this
            exact directSum_coeff_eq_zero hL hR
        have hRHS : (X ⊕ₛ (Y ⊕ₛ Z)).coeff (fun j => e j (idx j)) = 0 := by
          have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isLeft := by
            intro h; apply hX; intro j; have hj := h j
            rw [he_symm] at hj
            cases ht : tag j with
            | inl ab =>
              cases ab with
              | inl x => exact ⟨x, rfl⟩
              | inr y => rw [ht] at hj; exact Bool.noConfusion hj
            | inr z => rw [ht] at hj; exact Bool.noConfusion hj
          by_cases hR : ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isRight
          · let bc : ∀ j : J, Fin ((Y ⊕ₛ Z).dims j) := fun j =>
              match h : finSumFinEquiv.symm (e j (idx j)) with
              | .inr v => v
              | .inl _ => False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
            have he : (fun j => e j (idx j)) = inrIdx bc := by
              funext j; apply finSumFinEquiv.symm.injective
              cases h : finSumFinEquiv.symm (e j (idx j)) with
              | inr v => simp only [inrIdx, Equiv.symm_apply_apply, bc]; split <;> simp_all
              | inl _ => exact False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
            rw [he, directSum_coeff_inr]
            have hbc_eq : ∀ j : J, finSumFinEquiv.symm (e j (idx j)) = Sum.inr (bc j) := fun j => by
              have := congrArg (fun f => finSumFinEquiv.symm (f j)) he
              simpa [inrIdx] using this
            have hL2 : ¬ ∀ j : J, (finSumFinEquiv.symm (bc j)).isLeft := by
              intro h; apply hY; intro j; have hj := h j
              have hbc := hbc_eq j; rw [he_symm] at hbc
              cases ht : tag j with
              | inl ab =>
                cases ab with
                | inl x =>
                  rw [ht] at hbc
                  simp only [Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl] at hbc
                  cases hbc
                | inr y => exact ⟨y, rfl⟩
              | inr z =>
                rw [ht] at hbc
                dsimp only [Equiv.sumAssoc_apply_inr, Equiv.sumCongr_apply, Sum.map_inr] at hbc
                have h1 : finSumFinEquiv (Sum.inr z : Fin (Y.dims j) ⊕ Fin (Z.dims j)) = bc j := Sum.inr.inj hbc
                rw [← h1, finSumFinEquiv.symm_apply_apply] at hj; exact Bool.noConfusion hj
            have hR2 : ¬ ∀ j : J, (finSumFinEquiv.symm (bc j)).isRight := by
              intro h; apply hZ; intro j; have hj := h j
              have hbc := hbc_eq j; rw [he_symm] at hbc
              cases ht : tag j with
              | inl ab =>
                cases ab with
                | inl x =>
                  rw [ht] at hbc
                  simp only [Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl] at hbc
                  cases hbc
                | inr y =>
                  rw [ht] at hbc
                  dsimp only [Equiv.sumAssoc_apply_inl_inr, Equiv.sumCongr_apply, Sum.map_inr] at hbc
                  have h1 : finSumFinEquiv (Sum.inl y : Fin (Y.dims j) ⊕ Fin (Z.dims j)) = bc j := Sum.inr.inj hbc
                  rw [← h1, finSumFinEquiv.symm_apply_apply] at hj; exact Bool.noConfusion hj
              | inr z => exact ⟨z, rfl⟩
            exact directSum_coeff_eq_zero hL2 hR2
          · exact directSum_coeff_eq_zero hL hR
        rw [hLHS, hRHS]

theorem zero_directSum_equiv [Nonempty J] (X : SiteTensor k J) :
    (zero ⊕ₛ X) ≈ₜ X := by
  constructor
  · refine ⟨fun j r c =>
      match finSumFinEquiv.symm r with
      | .inl _ => 0
      | .inr r₂ => if r₂ = c then 1 else 0, fun idx => ?_⟩
    by_cases hR : ∀ j : J, (finSumFinEquiv.symm (idx j)).isRight
    · let b : ∀ j : J, Fin (X.dims j) := fun j =>
        match h : finSumFinEquiv.symm (idx j) with
        | .inr y => y
        | .inl _ => False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      have hidx : idx = inrIdx b := by
        funext j; apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (idx j) with
        | inr y => simp only [inrIdx, Equiv.symm_apply_apply, b]; split <;> simp_all
        | inl _ => exact False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      rw [hidx, directSum_coeff_inr]
      symm; rw [Finset.sum_eq_single b]
      · simp [inrIdx]
      · intro i' _ hne
        have hex : ∃ j₀, b j₀ ≠ i' j₀ := by
          by_contra hall; push Not at hall; exact hne (funext fun j => (hall j).symm)
        rcases hex with ⟨j₀, hj₀⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [inrIdx, hj₀]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ b) h
    · have hLHS : (zero ⊕ₛ X).coeff idx = 0 := by
        by_cases hL : ∀ j : J, (finSumFinEquiv.symm (idx j)).isLeft
        · let a : ∀ j : J, Fin ((zero : SiteTensor k J).dims j) := fun j =>
            match h : finSumFinEquiv.symm (idx j) with
            | .inl x => x
            | .inr _ => False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
          have hidx : idx = inlIdx a := by
            funext j; apply finSumFinEquiv.symm.injective
            cases h : finSumFinEquiv.symm (idx j) with
            | inl x => simp only [inlIdx, Equiv.symm_apply_apply, a]; split <;> simp_all
            | inr _ => exact False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
          rw [hidx, directSum_coeff_inl]; rfl
        · simp [directSum, hL, hR]
      rw [hLHS]; symm
      push Not at hR; rcases hR with ⟨j₀, hj₀⟩
      refine Finset.sum_eq_zero fun i' _ => ?_
      have h0 : (∏ j : J, match finSumFinEquiv.symm (idx j) with
          | .inl _ => (0 : k) | .inr r₂ => if r₂ = i' j then 1 else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        cases h : finSumFinEquiv.symm (idx j₀) with
        | inl _ => rfl
        | inr _ => exfalso; rw [h] at hj₀; exact hj₀ rfl
      rw [h0, zero_mul]
  · refine ⟨fun j r c =>
      match finSumFinEquiv.symm c with
      | .inl _ => 0
      | .inr c₂ => if r = c₂ then 1 else 0, fun idx => ?_⟩
    symm; rw [Finset.sum_eq_single (inrIdx idx)]
    · rw [directSum_coeff_inr]; simp [inrIdx]
    · intro i' _ hne
      by_cases hR : ∀ j : J, (finSumFinEquiv.symm (i' j)).isRight
      · have hex : ∃ j₀, finSumFinEquiv.symm (i' j₀) ≠ Sum.inr (idx j₀) := by
          by_contra hall; push Not at hall
          apply hne; funext j; apply finSumFinEquiv.symm.injective
          simpa [inrIdx] using hall j
        rcases hex with ⟨j₀, hj₀⟩
        have h0 : (∏ j : J, match finSumFinEquiv.symm (i' j) with
            | .inl _ => (0 : k) | .inr c₂ => if idx j = c₂ then 1 else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          cases h : finSumFinEquiv.symm (i' j₀) with
          | inl _ => rfl
          | inr c₂ =>
            have hneq : idx j₀ ≠ c₂ := fun he => hj₀ (by rw [h, he])
            simp [hneq]
        rw [h0, zero_mul]
      · push Not at hR; rcases hR with ⟨j₀, hj₀⟩
        have h0 : (∏ j : J, match finSumFinEquiv.symm (i' j) with
            | .inl _ => (0 : k) | .inr c₂ => if idx j = c₂ then 1 else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          cases h : finSumFinEquiv.symm (i' j₀) with
          | inl _ => rfl
          | inr _ => exfalso; rw [h] at hj₀; exact hj₀ rfl
        rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem tensorProd_assoc (X Y Z : SiteTensor k J) :
    ((X ⊗ₛ Y) ⊗ₛ Z) ≈ₜ (X ⊗ₛ (Y ⊗ₛ Z)) := by
  let e (j : J) : Fin (((X ⊗ₛ Y) ⊗ₛ Z).dims j) ≃ Fin ((X ⊗ₛ (Y ⊗ₛ Z)).dims j) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)))
  refine equiv_of_siteBijection e fun idx => ?_
  have he_symm : ∀ j : J,
      finProdFinEquiv.symm (e j (idx j)) =
      ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx j)).1).1,
       finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx j)).1).2, (finProdFinEquiv.symm (idx j)).2)) := fun j => by
    dsimp only [e, Equiv.trans_apply]
    exact finProdFinEquiv.symm_apply_apply _
  change (X.coeff _ * Y.coeff _) * Z.coeff _ = X.coeff _ * (Y.coeff _ * Z.coeff _)
  rw [mul_assoc]
  have h2_eq : ∀ j : J,
      finProdFinEquiv.symm (finProdFinEquiv.symm (e j (idx j))).2 =
      ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx j)).1).2, (finProdFinEquiv.symm (idx j)).2) := fun j => by
    have h1 := congrArg Prod.snd (he_symm j)
    exact (congrArg finProdFinEquiv.symm h1).trans (finProdFinEquiv.symm_apply_apply _)
  refine congrArg₂ (· * ·) (congrArg X.coeff (funext fun j => (congrArg Prod.fst (he_symm j)).symm)) ?_
  refine congrArg₂ (· * ·)
    (congrArg Y.coeff (funext fun j => (congrArg Prod.fst (h2_eq j)).symm))
    (congrArg Z.coeff (funext fun j => (congrArg Prod.snd (h2_eq j)).symm))

theorem zero_tensorProd_equiv (X : SiteTensor k J) :
    (zero ⊗ₛ X) ≈ₜ zero := by
  have hz : (zero ⊗ₛ X).IsZero := fun idx => by simp [tensorProd, zero]
  exact ⟨zero_restrict hz, zero_restrict isZero_zero⟩

theorem tensorProd_directSum_distrib (X Y Z : SiteTensor k J) :
    (X ⊗ₛ (Y ⊕ₛ Z)) ≈ₜ ((X ⊗ₛ Y) ⊕ₛ (X ⊗ₛ Z)) := by
  let e (j : J) : Fin ((X ⊗ₛ (Y ⊕ₛ Z)).dims j) ≃ Fin (((X ⊗ₛ Y) ⊕ₛ (X ⊗ₛ Z)).dims j) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans
        ((Equiv.prodSumDistrib _ _ _).trans
          ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)))
  refine equiv_of_siteBijection e fun idx => ?_
  let a (j : J) : Fin (X.dims j) := (finProdFinEquiv.symm (idx j)).1
  let bc (j : J) : Fin ((Y ⊕ₛ Z).dims j) := (finProdFinEquiv.symm (idx j)).2
  let u (j : J) : Fin (Y.dims j) ⊕ Fin (Z.dims j) := finSumFinEquiv.symm (bc j)
  have he_symm : ∀ j : J,
      finSumFinEquiv.symm (e j (idx j)) =
      (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)
        ((Equiv.prodSumDistrib _ _ _) (a j, u j)) := fun j => by
    dsimp only [e, a, bc, u, Equiv.trans_apply]
    exact finSumFinEquiv.symm_apply_apply _
  by_cases hL : ∀ j : J, (u j).isLeft
  · let b : ∀ j : J, Fin (Y.dims j) := fun j =>
      match h : u j with
      | .inl y => y
      | .inr _ => False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
    have hu : ∀ j : J, u j = Sum.inl (b j) := fun j => by
      cases h : u j with
      | inl y => simp only [b]; split <;> simp_all
      | inr _ => exact False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
    have hbc : bc = inlIdx b := by
      funext j; apply finSumFinEquiv.symm.injective
      change u j = finSumFinEquiv.symm (inlIdx b j)
      rw [hu j]; dsimp only [inlIdx]; exact (finSumFinEquiv.symm_apply_apply _).symm
    let ab : ∀ j : J, Fin ((X ⊗ₛ Y).dims j) := fun j => finProdFinEquiv (a j, b j)
    have he : (fun j => e j (idx j)) = inlIdx ab := by
      funext j; apply finSumFinEquiv.symm.injective
      rw [he_symm j, hu j]; dsimp only [inlIdx, ab]; rw [finSumFinEquiv.symm_apply_apply]; rfl
    rw [he, directSum_coeff_inl]
    change X.coeff a * (Y ⊕ₛ Z).coeff bc = (X ⊗ₛ Y).coeff ab
    rw [hbc, directSum_coeff_inl]
    exact (tensorProd_coeff_mk X Y a b).symm
  · by_cases hR : ∀ j : J, (u j).isRight
    · let c : ∀ j : J, Fin (Z.dims j) := fun j =>
        match h : u j with
        | .inr z => z
        | .inl _ => False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      have hu : ∀ j : J, u j = Sum.inr (c j) := fun j => by
        cases h : u j with
        | inr z => simp only [c]; split <;> simp_all
        | inl _ => exact False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
      have hbc : bc = inrIdx c := by
        funext j; apply finSumFinEquiv.symm.injective
        change u j = finSumFinEquiv.symm (inrIdx c j)
        rw [hu j]; dsimp only [inrIdx]; exact (finSumFinEquiv.symm_apply_apply _).symm
      let ac : ∀ j : J, Fin ((X ⊗ₛ Z).dims j) := fun j => finProdFinEquiv (a j, c j)
      have he : (fun j => e j (idx j)) = inrIdx ac := by
        funext j; apply finSumFinEquiv.symm.injective
        rw [he_symm j, hu j]; dsimp only [inrIdx, ac]; rw [finSumFinEquiv.symm_apply_apply]; rfl
      rw [he, directSum_coeff_inr]
      change X.coeff a * (Y ⊕ₛ Z).coeff bc = (X ⊗ₛ Z).coeff ac
      rw [hbc, directSum_coeff_inr]
      exact (tensorProd_coeff_mk X Z a c).symm
    · have hLHS : (X ⊗ₛ (Y ⊕ₛ Z)).coeff idx = 0 := by
        change X.coeff a * (Y ⊕ₛ Z).coeff bc = 0
        rw [directSum_coeff_eq_zero hL hR, mul_zero]
      have hL' : ¬ ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isLeft := by
        intro h; apply hL; intro j; have hj := h j
        rw [he_symm j] at hj
        cases hbcj : u j with
        | inl _ => rfl
        | inr _ => rw [hbcj] at hj; exact Bool.noConfusion hj
      have hR' : ¬ ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isRight := by
        intro h; apply hR; intro j; have hj := h j
        rw [he_symm j] at hj
        cases hbcj : u j with
        | inr _ => rfl
        | inl _ => rw [hbcj] at hj; exact Bool.noConfusion hj
      have hRHS : ((X ⊗ₛ Y) ⊕ₛ (X ⊗ₛ Z)).coeff (fun j => e j (idx j)) = 0 :=
        directSum_coeff_eq_zero hL' hR'
      rw [hLHS, hRHS]

theorem tensorProd_not_isZero {X Y : SiteTensor k J} (hX : ¬ X.IsZero) (hY : ¬ Y.IsZero) :
    ¬ (X ⊗ₛ Y).IsZero := by
  intro hXY
  have hx : ∃ i, X.coeff i ≠ 0 := by by_contra hall; push Not at hall; exact hX hall
  have hy : ∃ j, Y.coeff j ≠ 0 := by by_contra hall; push Not at hall; exact hY hall
  rcases hx with ⟨i, hi⟩
  rcases hy with ⟨j, hj⟩
  have h0 := hXY (fun s => finProdFinEquiv (i s, j s))
  rw [tensorProd_coeff_mk] at h0
  exact mul_ne_zero hi hj h0

theorem directSum_not_isZero_left {X Y : SiteTensor k J} (hX : ¬ X.IsZero) :
    ¬ (X ⊕ₛ Y).IsZero := by
  intro hXY; apply hX; intro i
  have h0 := hXY (inlIdx i)
  rwa [directSum_coeff_inl] at h0

theorem ghzTensor_univ_succ_equiv (m : ℕ) :
    ghzTensor k (Finset.univ : Finset J) (m + 1) ≈ₜ
      (ghzTensor k (Finset.univ : Finset J) m ⊕ₛ (one : SiteTensor k J)) := by
  have hdimEq : ∀ j : J,
      (ghzTensor k (Finset.univ : Finset J) (m + 1)).dims j =
      (ghzTensor k (Finset.univ : Finset J) m ⊕ₛ (one : SiteTensor k J)).dims j := fun j => by
    simp [ghzTensor, directSum, one]
  let e (j : J) :
      Fin ((ghzTensor k (Finset.univ : Finset J) (m + 1)).dims j) ≃
      Fin ((ghzTensor k (Finset.univ : Finset J) m ⊕ₛ (one : SiteTensor k J)).dims j) :=
    { toFun := Fin.cast (hdimEq j)
      invFun := Fin.cast (hdimEq j).symm
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  refine equiv_of_siteBijection e fun idx => ?_
  have hdim_m : ∀ j : J, (ghzTensor k (Finset.univ : Finset J) m).dims j = m := fun j => by
    simp [ghzTensor]
  by_cases hlt : ∀ j : J, (idx j).val < m
  · let a : ∀ j : J, Fin ((ghzTensor k (Finset.univ : Finset J) m).dims j) := fun j =>
      Fin.cast (hdim_m j).symm ⟨(idx j).val, hlt j⟩
    have he : (fun j => e j (idx j)) = inlIdx a := by
      funext j; apply Fin.ext
      change (idx j).val = (finSumFinEquiv (Sum.inl (a j))).val
      simp [finSumFinEquiv_apply_left, a]
    rw [he, directSum_coeff_inl]
    simp only [ghzTensor]
    have hiff :
        (∃ r : Fin (m + 1), ∀ j ∈ (Finset.univ : Finset J), (idx j).val = r.val) ↔
        (∃ r : Fin m, ∀ j ∈ (Finset.univ : Finset J), (a j).val = r.val) := by
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨j₀⟩ := ‹Nonempty J›
        have hrm : r.val < m := by rw [← hr j₀ (Finset.mem_univ j₀)]; exact hlt j₀
        refine ⟨⟨r.val, hrm⟩, fun j _ => ?_⟩
        exact hr j (Finset.mem_univ j)
      · rintro ⟨r, hr⟩
        refine ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, fun j _ => ?_⟩
        exact hr j (Finset.mem_univ j)
    by_cases h1 : ∃ r : Fin (m + 1), ∀ j ∈ (Finset.univ : Finset J), (idx j).val = r.val
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
  · by_cases heq : ∀ j : J, (idx j).val = m
    · let b : ∀ j : J, Fin ((one : SiteTensor k J).dims j) := fun _ => ⟨0, Nat.one_pos⟩
      have he : (fun j => e j (idx j)) = inrIdx b := by
        funext j; apply Fin.ext
        change (idx j).val = (finSumFinEquiv (Sum.inr (b j))).val
        simp [finSumFinEquiv_apply_right, b, hdim_m j, heq j]
      rw [he, directSum_coeff_inr]
      simp only [ghzTensor, one]
      rw [if_pos]
      exact ⟨⟨m, Nat.lt_succ_self m⟩, fun j _ => heq j⟩
    · have hLHS : (ghzTensor k (Finset.univ : Finset J) (m + 1)).coeff idx = 0 := by
        simp only [ghzTensor]
        rw [if_neg]; rintro ⟨r, hr⟩
        by_cases hrm : r.val < m
        · exact hlt fun j => by rw [hr j (Finset.mem_univ j)]; exact hrm
        · have hreq : r.val = m := by omega
          exact heq fun j => by rw [hr j (Finset.mem_univ j), hreq]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isLeft := by
        intro h; apply hlt; intro j
        have hj := h j
        cases hs : finSumFinEquiv.symm (e j (idx j)) with
        | inl u =>
          have h1 : e j (idx j) = finSumFinEquiv (Sum.inl u :
              Fin ((ghzTensor k Finset.univ m).dims j) ⊕ Fin ((one : SiteTensor k J).dims j)) :=
            (finSumFinEquiv.apply_symm_apply _).symm.trans (congrArg finSumFinEquiv hs)
          have hval : (idx j).val = u.val := by
            have := congrArg Fin.val h1
            rwa [finSumFinEquiv_apply_left, Fin.val_castAdd] at this
          have hu : u.val < (ghzTensor k Finset.univ m).dims j := u.isLt
          have hm := hdim_m j
          omega
        | inr _ => rw [hs] at hj; exact Bool.noConfusion hj
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (e j (idx j))).isRight := by
        intro h; apply heq; intro j
        have hj := h j
        cases hs : finSumFinEquiv.symm (e j (idx j)) with
        | inr v =>
          have h1 : e j (idx j) = finSumFinEquiv (Sum.inr v :
              Fin ((ghzTensor k Finset.univ m).dims j) ⊕ Fin ((one : SiteTensor k J).dims j)) :=
            (finSumFinEquiv.apply_symm_apply _).symm.trans (congrArg finSumFinEquiv hs)
          have hval : (idx j).val = m + v.val := by
            have := congrArg Fin.val h1
            rwa [finSumFinEquiv_apply_right, Fin.val_natAdd, hdim_m j] at this
          have hv : v.val = 0 := by have := v.isLt; dsimp [one] at this; omega
          omega
        | inl _ => rw [hs] at hj; exact Bool.noConfusion hj
      have hRHS : (ghzTensor k (Finset.univ : Finset J) m ⊕ₛ (one : SiteTensor k J)).coeff
          (fun j => e j (idx j)) = 0 := directSum_coeff_eq_zero hL hR
      rw [hLHS, hRHS]

/-- Every concrete tensor `X : SiteTensor k J` is a restriction of the full diagonal tensor
`Δ_univ(∏ j, X.dims j)` (elementary rank upper bound!). -/
theorem restrict_ghzUniv_prod_dims (X : SiteTensor k J) :
    X ≤ₜ ghzTensor k (Finset.univ : Finset J) (∏ j : J, X.dims j) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let N : ℕ := ∏ j : J, X.dims j
  have hcard : Fintype.card (∀ j : J, Fin (X.dims j)) = N := by
    rw [Fintype.card_pi]; simp [N]
  let e : (∀ j : J, Fin (X.dims j)) ≃ Fin N := Fintype.equivFinOfCardEq hcard
  have hdim : ∀ j : J, (ghzTensor k (Finset.univ : Finset J) N).dims j = N := by
    intro j; simp [ghzTensor]
  let toFinN (j : J) (c : Fin ((ghzTensor k (Finset.univ : Finset J) N).dims j)) : Fin N :=
    Fin.cast (hdim j) c
  refine ⟨fun j r c =>
    if r = (e.symm (toFinN j c)) j then
      (if j = j₀ then X.coeff (e.symm (toFinN j c)) else 1)
    else 0, fun idx => ?_⟩
  let idxG : ∀ j : J, Fin ((ghzTensor k (Finset.univ : Finset J) N).dims j) :=
    fun j => Fin.cast (hdim j).symm (e idx)
  have htoFinN_idxG : ∀ j : J, toFinN j (idxG j) = e idx := fun j => Fin.ext rfl
  symm
  rw [Finset.sum_eq_single idxG]
  · have hcoeff1 : (ghzTensor k (Finset.univ : Finset J) N).coeff idxG = 1 := by
      simp only [ghzTensor]
      rw [if_pos]
      exact ⟨e idx, fun j _ => rfl⟩
    rw [hcoeff1, mul_one]
    rw [Finset.prod_eq_single j₀]
    · simp [htoFinN_idxG]
    · intro j _ hj; simp [hj, htoFinN_idxG]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i' _ hne
    by_cases hz : (ghzTensor k (Finset.univ : Finset J) N).coeff i' = 0
    · rw [hz, mul_zero]
    · rcases ghzTensor_coeff_ne_zero hz with ⟨r, hr⟩
      have hto_eq : ∀ j : J, toFinN j (i' j) = r := fun j => Fin.ext (hr j (Finset.mem_univ j))
      have hr_ne : r ≠ e idx := by
        intro hreq; apply hne; funext j; apply Fin.ext
        exact (hr j (Finset.mem_univ j)).trans (congrArg Fin.val hreq)
      have hex : ∃ j₁ : J, idx j₁ ≠ (e.symm r) j₁ := by
        by_contra hall; push Not at hall
        exact hr_ne (e.symm.injective (by rw [Equiv.symm_apply_apply]; exact funext fun j => (hall j).symm))
      rcases hex with ⟨j₁, hj₁⟩
      have h0 : (∏ j : J,
          if idx j = (e.symm (toFinN j (i' j))) j then
            (if j = j₀ then X.coeff (e.symm (toFinN j (i' j))) else 1)
          else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
        rw [hto_eq j₁, if_neg hj₁]
      rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ idxG) h

end SemiringLaws

/-! ### 1. Tensor Quotient Semiring `TQ k J` -/

section TensorQuotient

variable (k : Type*) [Field k] (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J]

def tensorEquivSetoid : Setoid (SiteTensor k J) where
  r := (· ≈ₜ ·)
  iseqv := ⟨equiv_refl, fun h => equiv_symm h, fun h1 h2 => equiv_trans h1 h2⟩

/-- Quotient of `SiteTensor k J` by mutual restriction equivalence `≈ₜ`. -/
def TQ : Type _ := Quotient (tensorEquivSetoid k J)

variable {k J}

def toTQ (X : SiteTensor k J) : TQ k J := Quotient.mk (tensorEquivSetoid k J) X

instance : LE (TQ k J) where
  le := Quotient.lift₂ (· ≤ₜ ·) fun _ _ _ _ h1 h2 =>
    propext ⟨fun h => restrict_trans h1.2 (restrict_trans h h2.1),
             fun h => restrict_trans h1.1 (restrict_trans h h2.2)⟩

instance : PartialOrder (TQ k J) where
  le_refl := Quotient.ind fun X => restrict_refl X
  le_trans := Quotient.ind fun _ => Quotient.ind fun _ => Quotient.ind fun _ h1 h2 =>
    restrict_trans h1 h2
  le_antisymm := Quotient.ind fun _ => Quotient.ind fun _ h1 h2 =>
    Quotient.sound ⟨h1, h2⟩

theorem toTQ_le_iff {X Y : SiteTensor k J} : toTQ X ≤ toTQ Y ↔ X ≤ₜ Y := Iff.rfl

theorem toTQ_eq_iff {X Y : SiteTensor k J} : toTQ X = toTQ Y ↔ X ≈ₜ Y := Quotient.eq

instance : Zero (TQ k J) := ⟨toTQ zero⟩
instance : One (TQ k J) := ⟨toTQ one⟩

instance : Add (TQ k J) where
  add := Quotient.lift₂ (fun X Y => toTQ (X ⊕ₛ Y)) fun _ _ _ _ h1 h2 =>
    Quotient.sound ⟨directSum_restrict_mono h1.1 h2.1, directSum_restrict_mono h1.2 h2.2⟩

instance : Mul (TQ k J) where
  mul := Quotient.lift₂ (fun X Y => toTQ (X ⊗ₛ Y)) fun _ _ _ _ h1 h2 =>
    Quotient.sound ⟨tensorProd_restrict_mono h1.1 h2.1, tensorProd_restrict_mono h1.2 h2.2⟩

theorem toTQ_zero : toTQ (zero : SiteTensor k J) = 0 := rfl
theorem toTQ_one : toTQ (one : SiteTensor k J) = 1 := rfl
theorem toTQ_add (X Y : SiteTensor k J) : toTQ (X ⊕ₛ Y) = toTQ X + toTQ Y := rfl
theorem toTQ_mul (X Y : SiteTensor k J) : toTQ (X ⊗ₛ Y) = toTQ X * toTQ Y := rfl

instance : CommSemiring (TQ k J) where
  add_assoc := Quotient.ind fun X => Quotient.ind fun Y => Quotient.ind fun Z =>
    Quotient.sound (directSum_assoc X Y Z)
  zero_add := Quotient.ind fun X => Quotient.sound (zero_directSum_equiv X)
  add_zero := Quotient.ind fun X =>
    Quotient.sound (equiv_trans (directSum_comm X zero) (zero_directSum_equiv X))
  nsmul := nsmulRec
  add_comm := Quotient.ind fun X => Quotient.ind fun Y => Quotient.sound (directSum_comm X Y)
  left_distrib := Quotient.ind fun X => Quotient.ind fun Y => Quotient.ind fun Z =>
    Quotient.sound (tensorProd_directSum_distrib X Y Z)
  right_distrib := Quotient.ind fun X => Quotient.ind fun Y => Quotient.ind fun Z =>
    Quotient.sound (equiv_trans (tensorProd_comm (X ⊕ₛ Y) Z)
      (equiv_trans (tensorProd_directSum_distrib Z X Y)
        ⟨directSum_restrict_mono (tensorProd_comm Z X).1 (tensorProd_comm Z Y).1,
         directSum_restrict_mono (tensorProd_comm Z X).2 (tensorProd_comm Z Y).2⟩))
  zero_mul := Quotient.ind fun X => Quotient.sound (zero_tensorProd_equiv X)
  mul_zero := Quotient.ind fun X =>
    Quotient.sound (equiv_trans (tensorProd_comm X zero) (zero_tensorProd_equiv X))
  mul_assoc := Quotient.ind fun X => Quotient.ind fun Y => Quotient.ind fun Z =>
    Quotient.sound (tensorProd_assoc X Y Z)
  one_mul := Quotient.ind fun X => Quotient.sound (one_tensorProd_equiv X)
  mul_one := Quotient.ind fun X =>
    Quotient.sound (equiv_trans (tensorProd_comm X one) (one_tensorProd_equiv X))
  mul_comm := Quotient.ind fun X => Quotient.ind fun Y => Quotient.sound (tensorProd_comm X Y)

theorem tq_add_le_add {a b c d : TQ k J} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction a using Quotient.ind; induction b using Quotient.ind
  induction c using Quotient.ind; induction d using Quotient.ind
  exact directSum_restrict_mono h1 h2

theorem tq_mul_le_mul {a b c d : TQ k J} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  induction a using Quotient.ind; induction b using Quotient.ind
  induction c using Quotient.ind; induction d using Quotient.ind
  exact tensorProd_restrict_mono h1 h2

theorem tq_zero_le (a : TQ k J) : (0 : TQ k J) ≤ a := by
  induction a using Quotient.ind
  exact zero_restrict isZero_zero

theorem tq_le_add_right (a b : TQ k J) : a ≤ a + b := by
  simpa using tq_add_le_add (le_refl a) (tq_zero_le b)

theorem toTQ_eq_zero_iff {X : SiteTensor k J} : toTQ X = 0 ↔ X.IsZero := by
  rw [← toTQ_zero, toTQ_eq_iff]
  constructor
  · intro h; exact isZero_of_restrict_zero h.1 isZero_zero
  · intro hX; exact ⟨zero_restrict hX, zero_restrict isZero_zero⟩

theorem tq_one_le_of_ne_zero {a : TQ k J} (ha : a ≠ 0) : (1 : TQ k J) ≤ a := by
  induction a using Quotient.ind with
  | _ X =>
    have hX : ¬ X.IsZero := fun hz => ha (toTQ_eq_zero_iff.mpr hz)
    exact one_restrict_of_not_isZero hX

theorem tq_mul_ne_zero {a b : TQ k J} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  induction a using Quotient.ind with
  | _ X =>
    induction b using Quotient.ind with
    | _ Y =>
      have hX : ¬ X.IsZero := fun hz => ha (toTQ_eq_zero_iff.mpr hz)
      have hY : ¬ Y.IsZero := fun hz => hb (toTQ_eq_zero_iff.mpr hz)
      intro h0
      exact tensorProd_not_isZero hX hY (toTQ_eq_zero_iff.mp h0)

theorem tq_add_ne_zero_left {a b : TQ k J} (ha : a ≠ 0) : a + b ≠ 0 := by
  induction a using Quotient.ind with
  | _ X =>
    induction b using Quotient.ind with
    | _ Y =>
      have hX : ¬ X.IsZero := fun hz => ha (toTQ_eq_zero_iff.mpr hz)
      intro h0
      exact directSum_not_isZero_left hX (toTQ_eq_zero_iff.mp h0)

theorem tq_one_ne_zero : (1 : TQ k J) ≠ 0 := by
  intro h
  have hz : (one : SiteTensor k J).IsZero := toTQ_eq_zero_iff.mp h
  have h1 := hz (fun _ => ⟨0, Nat.one_pos⟩)
  exact one_ne_zero h1

theorem toTQ_ghzUniv (m : ℕ) :
    toTQ (ghzTensor k (Finset.univ : Finset J) m) = (m : TQ k J) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero]
    rw [toTQ_eq_zero_iff]
    intro idx
    obtain ⟨j₀⟩ := ‹Nonempty J›
    have hlt : (idx j₀).val < 0 := by simpa [ghzTensor] using (idx j₀).isLt
    omega
  | succ m ih =>
    rw [Nat.cast_succ, ← ih, ← toTQ_one, ← toTQ_add, toTQ_eq_iff]
    exact ghzTensor_univ_succ_equiv m

theorem tq_natCast_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : TQ k J) ≠ 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
  rw [Nat.cast_succ, add_comm]
  exact tq_add_ne_zero_left tq_one_ne_zero

theorem tq_natCast_le_natCast {m n : ℕ} (h : m ≤ n) : (m : TQ k J) ≤ (n : TQ k J) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact tq_le_add_right (m : TQ k J) (r : TQ k J)

theorem tq_exists_nat_ge (a : TQ k J) : ∃ n : ℕ, a ≤ (n : TQ k J) := by
  induction a using Quotient.ind with
  | _ X =>
    refine ⟨∏ j : J, X.dims j, ?_⟩
    rw [← toTQ_ghzUniv]
    exact restrict_ghzUniv_prod_dims X

theorem toTQ_directSumIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → SiteTensor k J) :
    toTQ (directSumIdx f) = ∑ i : ι, toTQ (f i) := by
  have hfin : ∀ (n : ℕ) (g : Fin n → SiteTensor k J),
      toTQ (directSumIdx g) = ∑ i : Fin n, toTQ (g i) := by
    intro n
    induction n with
    | zero =>
      intro g; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [toTQ_eq_zero_iff]
      intro idx; obtain ⟨j₀⟩ := ‹Nonempty J›
      have hlt : (idx j₀).val < 0 := by simpa [directSumIdx] using (idx j₀).isLt
      omega
    | succ n ih =>
      intro g
      rw [Fin.sum_univ_castSucc, ← ih (fun i : Fin n => g i.castSucc), ← toTQ_add, toTQ_eq_iff]
      let eSplit (j : J) :
          (Σ i : Fin (n + 1), Fin ((g i).dims j)) ≃
          (Σ i : Fin n, Fin ((g i.castSucc).dims j)) ⊕ Fin ((g (Fin.last n)).dims j) :=
        { toFun := fun ⟨i, x⟩ =>
            Fin.lastCases
              (motive := fun i => Fin ((g i).dims j) →
                (Σ i' : Fin n, Fin ((g i'.castSucc).dims j)) ⊕ Fin ((g (Fin.last n)).dims j))
              (fun x => Sum.inr x) (fun i' x' => Sum.inl ⟨i', x'⟩) i x
          invFun := fun s => match s with
            | .inl ⟨i', x'⟩ => ⟨i'.castSucc, x'⟩
            | .inr x => ⟨Fin.last n, x⟩
          left_inv := fun ⟨i, x⟩ => by
            revert x
            refine Fin.lastCases (fun x => by simp) (fun i' x => by simp) i
          right_inv := fun s => by cases s with | inl p => cases p; simp | inr x => simp }
      let eSite (j : J) :
          Fin ((directSumIdx g).dims j) ≃
          Fin ((directSumIdx (fun i : Fin n => g i.castSucc) ⊕ₛ g (Fin.last n)).dims j) :=
        (sumSiteEquiv g j).symm.trans
          ((eSplit j).trans
            ((Equiv.sumCongr (sumSiteEquiv (fun i : Fin n => g i.castSucc) j) (Equiv.refl _)).trans
              finSumFinEquiv))
      refine equiv_of_siteBijection eSite fun idx => ?_
      have heSite : ∀ j : J,
          finSumFinEquiv.symm (eSite j (idx j)) =
          (Equiv.sumCongr (sumSiteEquiv (fun i : Fin n => g i.castSucc) j) (Equiv.refl _))
            (eSplit j ((sumSiteEquiv g j).symm (idx j))) := fun j => by
        dsimp only [eSite, Equiv.trans_apply]; exact finSumFinEquiv.symm_apply_apply _
      have hsigma_mk : ∀ {α : Type} {β : α → Type} (p : Σ x, β x) {x : α} (h : p.1 = x),
          p = ⟨x, h ▸ p.2⟩ := fun {_ _} p {_} h => by rcases p with ⟨x', v'⟩; dsimp only at h; subst h; rfl
      have hcast_sigma : ∀ {α : Type} {β : α → Type} {p : Σ x, β x} {x : α} {v : β x}
          (hp : p = ⟨x, v⟩) (h1 : p.1 = x), h1 ▸ p.2 = v := fun {_ _ _ _ _} hp _ => by subst hp; rfl
      by_cases hall : ∃ i₀ : Fin (n + 1), ∀ j : J, ((sumSiteEquiv g j).symm (idx j)).1 = i₀
      · rcases hall with ⟨i₀, hi₀⟩
        revert hi₀
        refine Fin.lastCases (fun hi₀ => ?_) (fun i' hi₀ => ?_) i₀
        · -- Last branch `i₀ = Fin.last n`: maps to `inrIdx`!
          let b : ∀ j : J, Fin ((g (Fin.last n)).dims j) := fun j =>
            (hi₀ j) ▸ ((sumSiteEquiv g j).symm (idx j)).2
          have he : (fun j => eSite j (idx j)) = inrIdx b := by
            funext j; apply finSumFinEquiv.symm.injective
            rw [heSite j]
            have hmk : (sumSiteEquiv g j).symm (idx j) = ⟨Fin.last n, b j⟩ :=
              hsigma_mk _ (hi₀ j)
            rw [hmk]; dsimp only [eSplit, Equiv.coe_fn_mk]
            rw [Fin.lastCases_last]
            dsimp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, inrIdx]
            exact (finSumFinEquiv.symm_apply_apply _).symm
          rw [he, directSum_coeff_inr]
          change (∑ i : Fin (n + 1),
              if h : ∀ j : J, ((sumSiteEquiv g j).symm (idx j)).1 = i then
                (g i).coeff (fun j => (h j) ▸ ((sumSiteEquiv g j).symm (idx j)).2)
              else 0) = _
          rw [Finset.sum_eq_single (Fin.last n)]
          · rw [dif_pos hi₀]
          · intro i _ hne
            rw [dif_neg]; intro h; obtain ⟨j₀⟩ := ‹Nonempty J›
            exact hne ((h j₀).symm.trans (hi₀ j₀))
          · intro h; exact absurd (Finset.mem_univ _) h
        · -- CastSucc branch `i₀ = i'.castSucc`: maps to `inlIdx`!
          let a : ∀ j : J, Fin ((directSumIdx (fun i : Fin n => g i.castSucc)).dims j) := fun j =>
            sumSiteEquiv (fun i : Fin n => g i.castSucc) j ⟨i', (hi₀ j) ▸ ((sumSiteEquiv g j).symm (idx j)).2⟩
          have he : (fun j => eSite j (idx j)) = inlIdx a := by
            funext j; apply finSumFinEquiv.symm.injective
            rw [heSite j]
            have hmk : (sumSiteEquiv g j).symm (idx j) =
                ⟨i'.castSucc, (hi₀ j) ▸ ((sumSiteEquiv g j).symm (idx j)).2⟩ :=
              hsigma_mk _ (hi₀ j)
            rw [hmk]; dsimp only [eSplit, Equiv.coe_fn_mk]
            rw [Fin.lastCases_castSucc]
            dsimp only [Equiv.sumCongr_apply, Sum.map_inl, inlIdx, a]
            exact (finSumFinEquiv.symm_apply_apply _).symm
          rw [he, directSum_coeff_inl]
          change (∑ i : Fin (n + 1),
              if h : ∀ j : J, ((sumSiteEquiv g j).symm (idx j)).1 = i then
                (g i).coeff (fun j => (h j) ▸ ((sumSiteEquiv g j).symm (idx j)).2)
              else 0) =
            ∑ i : Fin n,
              if h : ∀ j : J, ((sumSiteEquiv (fun i : Fin n => g i.castSucc) j).symm (a j)).1 = i then
                (g i.castSucc).coeff (fun j => (h j) ▸ ((sumSiteEquiv (fun i : Fin n => g i.castSucc) j).symm (a j)).2)
              else 0
          rw [Finset.sum_eq_single i'.castSucc, Finset.sum_eq_single i']
          · have ha' : ∀ j : J, (sumSiteEquiv (fun i : Fin n => g i.castSucc) j).symm (a j) =
                ⟨i', (hi₀ j) ▸ ((sumSiteEquiv g j).symm (idx j)).2⟩ := fun j =>
              (sumSiteEquiv (fun i : Fin n => g i.castSucc) j).symm_apply_apply _
            have hhi' : ∀ j : J, ((sumSiteEquiv (fun i : Fin n => g i.castSucc) j).symm (a j)).1 = i' :=
              fun j => congrArg Sigma.fst (ha' j)
            rw [dif_pos hi₀, dif_pos hhi']
            congr 1; funext j
            exact (hcast_sigma (ha' j) (hhi' j)).symm
          · intro i _ hne; rw [dif_neg]; intro h; obtain ⟨j₀⟩ := ‹Nonempty J›
            have ha' : (sumSiteEquiv (fun i : Fin n => g i.castSucc) j₀).symm (a j₀) =
                ⟨i', (hi₀ j₀) ▸ ((sumSiteEquiv g j₀).symm (idx j₀)).2⟩ :=
              (sumSiteEquiv (fun i : Fin n => g i.castSucc) j₀).symm_apply_apply _
            exact hne ((h j₀).symm.trans (congrArg Sigma.fst ha'))
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hne; rw [dif_neg]; intro h; obtain ⟨j₀⟩ := ‹Nonempty J›
            exact hne ((h j₀).symm.trans (hi₀ j₀))
          · intro h; exact absurd (Finset.mem_univ _) h
      · -- Mixed indices: both sides vanish!
        have hnot : ∀ i : Fin (n + 1), ¬ ∀ j : J, ((sumSiteEquiv g j).symm (idx j)).1 = i :=
          fun i h => hall ⟨i, h⟩
        have hex : ∀ i : Fin (n + 1), ∃ j : J, ((sumSiteEquiv g j).symm (idx j)).1 ≠ i := by
          intro i; by_contra h; push Not at h; exact hnot i h
        have hLHS : (directSumIdx g).coeff idx = 0 := by
          change (∑ i : Fin (n + 1), _) = 0
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [dif_neg (hnot i)]
        have hRHS : (directSumIdx (fun i : Fin n => g i.castSucc) ⊕ₛ g (Fin.last n)).coeff
            (fun j => eSite j (idx j)) = 0 := by
          have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (eSite j (idx j))).isRight := by
            intro h; rcases hex (Fin.last n) with ⟨j₀, hj₀⟩; have hj := h j₀
            rw [heSite j₀] at hj
            rcases hs : (sumSiteEquiv g j₀).symm (idx j₀) with ⟨i, x⟩
            rw [hs] at hj₀ hj; dsimp only at hj₀
            have hcontra : ∀ (i : Fin (n + 1)) (x : Fin ((g i).dims j₀)),
                i ≠ Fin.last n →
                ((Equiv.sumCongr (sumSiteEquiv (fun i : Fin n => g i.castSucc) j₀) (Equiv.refl _))
                  (eSplit j₀ ⟨i, x⟩)).isRight = true → False := by
              intro i
              refine Fin.lastCases ?_ ?_ i
              · intro _ hne _; exact hne rfl
              · intro i' x _ h1
                dsimp only [eSplit, Equiv.coe_fn_mk] at h1
                rw [Fin.lastCases_castSucc] at h1
                simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.isRight_inl] at h1
                exact Bool.noConfusion h1
            exact hcontra i x hj₀ hj
          by_cases hL : ∀ j : J, (finSumFinEquiv.symm (eSite j (idx j))).isLeft
          · let a : ∀ j : J, Fin ((directSumIdx (fun i : Fin n => g i.castSucc)).dims j) := fun j =>
              match h : finSumFinEquiv.symm (eSite j (idx j)) with
              | .inl u => u
              | .inr _ => False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
            have he : (fun j => eSite j (idx j)) = inlIdx a := by
              funext j; apply finSumFinEquiv.symm.injective
              dsimp only [inlIdx]; rw [finSumFinEquiv.symm_apply_apply]
              cases h : finSumFinEquiv.symm (eSite j (idx j)) with
              | inl u =>
                congr 1; dsimp only [a]
                split
                · rename_i v hv; exact Sum.inl.inj (h.symm.trans hv)
                · rename_i v hv; cases h.symm.trans hv
              | inr _ => exact False.elim (by have := hL j; rw [h] at this; exact Bool.noConfusion this)
            rw [he, directSum_coeff_inl]
            change (∑ i' : Fin n, _) = 0
            refine Finset.sum_eq_zero fun i' _ => ?_
            rw [dif_neg]; intro h
            rcases hex i'.castSucc with ⟨j₀, hj₀⟩
            have hj := h j₀
            have ha0 : finSumFinEquiv.symm (eSite j₀ (idx j₀)) = Sum.inl (a j₀) := by
              have := congrArg (fun f => finSumFinEquiv.symm (f j₀)) he; simpa [inlIdx] using this
            rw [heSite j₀] at ha0
            rcases hs : (sumSiteEquiv g j₀).symm (idx j₀) with ⟨i, x⟩
            rw [hs] at hj₀ ha0; dsimp only at hj₀
            have hcontra : ∀ (i : Fin (n + 1)) (x : Fin ((g i).dims j₀)),
                i ≠ i'.castSucc →
                (Equiv.sumCongr (sumSiteEquiv (fun i : Fin n => g i.castSucc) j₀) (Equiv.refl _))
                  (eSplit j₀ ⟨i, x⟩) = Sum.inl (a j₀) → False := by
              intro i
              refine Fin.lastCases ?_ ?_ i
              · intro x _ h1
                dsimp only [eSplit, Equiv.coe_fn_mk] at h1
                rw [Fin.lastCases_last] at h1
                simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr] at h1
                cases h1
              · intro i1 x hne h1
                dsimp only [eSplit, Equiv.coe_fn_mk] at h1
                rw [Fin.lastCases_castSucc] at h1
                simp only [Equiv.sumCongr_apply, Sum.map_inl] at h1
                have ha1 : sumSiteEquiv (fun i : Fin n => g i.castSucc) j₀ ⟨i1, x⟩ = a j₀ := Sum.inl.inj h1
                rw [← ha1, (sumSiteEquiv (fun i : Fin n => g i.castSucc) j₀).symm_apply_apply] at hj
                exact hne (congrArg Fin.castSucc hj)
            exact hcontra i x hj₀ ha0
          · exact directSum_coeff_eq_zero hL hR
        rw [hLHS, hRHS]
  let e := (Fintype.equivFin ι).symm
  have hre : toTQ (directSumIdx f) = toTQ (directSumIdx (f ∘ e)) :=
    Quotient.sound (equiv_symm (directSumIdx_reindex_equiv e f))
  rw [hre, hfin (Fintype.card ι) (f ∘ e)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem toTQ_tensorProdIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → SiteTensor k J) :
    toTQ (tensorProdIdx f) = ∏ i : ι, toTQ (f i) := by
  have hfin : ∀ (n : ℕ) (g : Fin n → SiteTensor k J),
      toTQ (tensorProdIdx g) = ∏ i : Fin n, toTQ (g i) := by
    intro n
    induction n with
    | zero =>
      intro g; simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [← toTQ_one, toTQ_eq_iff]
      let e (j : J) : Fin ((tensorProdIdx g).dims j) ≃ Fin ((one : SiteTensor k J).dims j) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_fin]; simp [tensorProdIdx, one])
      exact equiv_of_siteBijection e fun idx => by simp [tensorProdIdx, one]
    | succ n ih =>
      intro g
      rw [Fin.prod_univ_castSucc, ← ih (fun i : Fin n => g i.castSucc), ← toTQ_mul, toTQ_eq_iff]
      let eSplit (j : J) :
          (∀ i : Fin (n + 1), Fin ((g i).dims j)) ≃
          (∀ i : Fin n, Fin ((g i.castSucc).dims j)) × Fin ((g (Fin.last n)).dims j) :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last n))
          invFun := fun p i => Fin.lastCases p.2 p.1 i
          left_inv := fun f => by funext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
          right_inv := fun ⟨p1, p2⟩ => by ext <;> simp }
      let eSite (j : J) :
          Fin ((tensorProdIdx g).dims j) ≃
          Fin ((tensorProdIdx (fun i : Fin n => g i.castSucc) ⊗ₛ g (Fin.last n)).dims j) :=
        (prodSiteEquiv g j).symm.trans
          ((eSplit j).trans
            ((Equiv.prodCongr (prodSiteEquiv (fun i : Fin n => g i.castSucc) j) (Equiv.refl _)).trans
              finProdFinEquiv))
      refine equiv_of_siteBijection eSite fun idx => ?_
      have heSite : ∀ j : J,
          finProdFinEquiv.symm (eSite j (idx j)) =
          (prodSiteEquiv (fun i : Fin n => g i.castSucc) j (fun i => (prodSiteEquiv g j).symm (idx j) i.castSucc),
           (prodSiteEquiv g j).symm (idx j) (Fin.last n)) := fun j => by
        dsimp only [eSite, Equiv.trans_apply]; exact finProdFinEquiv.symm_apply_apply _
      change (∏ i : Fin (n + 1), _) = (∏ i : Fin n, _) * _
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; funext j
        have h1 := congrArg (prodSiteEquiv (fun i : Fin n => g i.castSucc) j).symm (congrArg Prod.fst (heSite j))
        rw [(prodSiteEquiv (fun i : Fin n => g i.castSucc) j).symm_apply_apply] at h1
        exact (congrFun h1 i).symm
      · congr 1; funext j; exact (congrArg Prod.snd (heSite j)).symm
  let e := (Fintype.equivFin ι).symm
  have hre : toTQ (tensorProdIdx f) = toTQ (tensorProdIdx (f ∘ e)) :=
    Quotient.sound (equiv_symm (tensorProdIdx_reindex_equiv e f))
  rw [hre, hfin (Fintype.card ι) (f ∘ e)]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- Evaluate a `SpectralPoint k J` on `TQ k J`. -/
def _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ (F : SpectralPoint k J) : TQ k J → ℝ :=
  Quotient.lift F.toFun fun _ _ h => F.map_equiv h

theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ_mk (F : SpectralPoint k J) (X : SiteTensor k J) :
    F.onTQ (toTQ X) = F X := rfl

theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ_zero (F : SpectralPoint k J) : F.onTQ 0 = 0 := F.map_zero
theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ_one (F : SpectralPoint k J) : F.onTQ 1 = 1 := F.map_one
theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ_add (F : SpectralPoint k J) (a b : TQ k J) :
    F.onTQ (a + b) = F.onTQ a + F.onTQ b := by
  induction a using Quotient.ind; induction b using Quotient.ind; exact F.map_add _ _
theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ_mul (F : SpectralPoint k J) (a b : TQ k J) :
    F.onTQ (a * b) = F.onTQ a * F.onTQ b := by
  induction a using Quotient.ind; induction b using Quotient.ind; exact F.map_mul _ _
theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ_mono (F : SpectralPoint k J) {a b : TQ k J} (h : a ≤ b) :
    F.onTQ a ≤ F.onTQ b := by
  induction a using Quotient.ind; induction b using Quotient.ind; exact F.mono h
theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.onTQ_one_le (F : SpectralPoint k J) {a : TQ k J} (ha : a ≠ 0) :
    1 ≤ F.onTQ a := by
  rw [← F.onTQ_one]; exact F.onTQ_mono (tq_one_le_of_ne_zero ha)

end TensorQuotient

/-! ### 2. Localized Rational Algebra `LocAlg k J` and Positive Cone `inP` -/

section LocalizedAlgebra

variable (k : Type*) [Field k] (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J]

/-- Raw triple `(a, b, s)` representing `(a - b) / s` with `s ≠ 0`. -/
structure LocRep (k : Type*) [Field k] (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J] where
  a : TQ k J
  b : TQ k J
  s : TQ k J
  hs : s ≠ 0

variable {k J}

def LocRep.Rel (x y : LocRep k J) : Prop :=
  ∃ t : TQ k J, t ≠ 0 ∧ ∃ w : TQ k J,
    t * (y.s * x.a + x.s * y.b) + w = t * (y.s * x.b + x.s * y.a) + w

theorem LocRep.rel_refl (x : LocRep k J) : x.Rel x :=
  ⟨1, tq_one_ne_zero, 0, by ring⟩

theorem LocRep.rel_symm {x y : LocRep k J} (h : x.Rel y) : y.Rel x := by
  rcases h with ⟨t, ht, w, heq⟩
  refine ⟨t, ht, w, ?_⟩
  have : t * (x.s * y.a + y.s * x.b) + w = t * (y.s * x.b + x.s * y.a) + w := by ring
  rw [this, ← heq]; ring

theorem LocRep.rel_trans {x y z : LocRep k J} (h1 : x.Rel y) (h2 : y.Rel z) : x.Rel z := by
  rcases h1 with ⟨t1, ht1, w1, heq1⟩
  rcases h2 with ⟨t2, ht2, w2, heq2⟩
  refine ⟨t1 * t2 * y.s, tq_mul_ne_zero (tq_mul_ne_zero ht1 ht2) y.hs,
    t1 * t2 * x.s * z.s * (y.a + y.b) + t2 * z.s * w1 + t1 * x.s * w2, ?_⟩
  have e1 := congrArg (fun u => t2 * z.s * u) heq1
  have e2 := congrArg (fun u => t1 * x.s * u) heq2
  calc
    t1 * t2 * y.s * (z.s * x.a + x.s * z.b) +
        (t1 * t2 * x.s * z.s * (y.a + y.b) + t2 * z.s * w1 + t1 * x.s * w2)
      = t2 * z.s * (t1 * (y.s * x.a + x.s * y.b) + w1) +
        t1 * x.s * (t2 * (z.s * y.a + y.s * z.b) + w2) := by ring
    _ = t2 * z.s * (t1 * (y.s * x.b + x.s * y.a) + w1) +
        t1 * x.s * (t2 * (z.s * y.b + y.s * z.a) + w2) := by rw [e1, e2]
    _ = t1 * t2 * y.s * (z.s * x.b + x.s * z.a) +
        (t1 * t2 * x.s * z.s * (y.a + y.b) + t2 * z.s * w1 + t1 * x.s * w2) := by ring

def locSetoid (k : Type*) [Field k] (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J] :
    Setoid (LocRep k J) where
  r := LocRep.Rel
  iseqv := ⟨LocRep.rel_refl, fun h => LocRep.rel_symm h, fun h1 h2 => LocRep.rel_trans h1 h2⟩

/-- The localized commutative `ℚ`-algebra `A = S_J^{-1} K(T_J)`. -/
def LocAlg (k : Type*) [Field k] (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J] : Type _ :=
  Quotient (locSetoid k J)

def mkLoc (a b s : TQ k J) (hs : s ≠ 0) : LocAlg k J :=
  Quotient.mk (locSetoid k J) ⟨a, b, s, hs⟩

def ofTQ (x : TQ k J) : LocAlg k J := mkLoc x 0 1 tq_one_ne_zero

def invTQ (s : TQ k J) (hs : s ≠ 0) : LocAlg k J := mkLoc 1 0 s hs

instance : Zero (LocAlg k J) := ⟨mkLoc 0 0 1 tq_one_ne_zero⟩
instance : One (LocAlg k J) := ⟨mkLoc 1 0 1 tq_one_ne_zero⟩

instance : Add (LocAlg k J) where
  add := Quotient.lift₂
    (fun x y => mkLoc (y.s * x.a + x.s * y.a) (y.s * x.b + x.s * y.b) (x.s * y.s) (tq_mul_ne_zero x.hs y.hs))
    fun x₁ y₁ x₂ y₂ hx hy => by
      apply Quotient.sound
      rcases hx with ⟨tx, htx, wx, heqx⟩
      rcases hy with ⟨ty, hty, wy, heqy⟩
      refine ⟨tx * ty, tq_mul_ne_zero htx hty,
        ty * y₁.s * y₂.s * wx + tx * x₁.s * x₂.s * wy, ?_⟩
      have ex := congrArg (fun u => ty * y₁.s * y₂.s * u) heqx
      have ey := congrArg (fun u => tx * x₁.s * x₂.s * u) heqy
      calc
        tx * ty * (x₂.s * y₂.s * (y₁.s * x₁.a + x₁.s * y₁.a) + x₁.s * y₁.s * (y₂.s * x₂.b + x₂.s * y₂.b)) +
            (ty * y₁.s * y₂.s * wx + tx * x₁.s * x₂.s * wy)
          = ty * y₁.s * y₂.s * (tx * (x₂.s * x₁.a + x₁.s * x₂.b) + wx) +
            tx * x₁.s * x₂.s * (ty * (y₂.s * y₁.a + y₁.s * y₂.b) + wy) := by ring
        _ = ty * y₁.s * y₂.s * (tx * (x₂.s * x₁.b + x₁.s * x₂.a) + wx) +
            tx * x₁.s * x₂.s * (ty * (y₂.s * y₁.b + y₁.s * y₂.a) + wy) := by rw [ex, ey]
        _ = tx * ty * (x₂.s * y₂.s * (y₁.s * x₁.b + x₁.s * y₁.b) + x₁.s * y₁.s * (y₂.s * x₂.a + x₂.s * y₂.a)) +
            (ty * y₁.s * y₂.s * wx + tx * x₁.s * x₂.s * wy) := by ring

instance : Neg (LocAlg k J) where
  neg := Quotient.lift (fun x => mkLoc x.b x.a x.s x.hs) fun x y h => by
    apply Quotient.sound
    rcases h with ⟨t, ht, w, heq⟩
    refine ⟨t, ht, w, ?_⟩
    calc
      t * (y.s * x.b + x.s * y.a) + w = t * (y.s * x.a + x.s * y.b) + w := heq.symm

instance : Mul (LocAlg k J) where
  mul := Quotient.lift₂
    (fun x y => mkLoc (x.a * y.a + x.b * y.b) (x.a * y.b + x.b * y.a) (x.s * y.s) (tq_mul_ne_zero x.hs y.hs))
    fun x₁ y₁ x₂ y₂ hx hy => by
      apply Quotient.sound
      rcases hx with ⟨tx, htx, wx, heqx⟩
      rcases hy with ⟨ty, hty, wy, heqy⟩
      refine ⟨tx * ty, tq_mul_ne_zero htx hty,
        ty * y₂.s * y₁.a * wx + ty * y₂.s * y₁.b * wx +
        tx * x₁.s * x₂.a * wy + tx * x₁.s * x₂.b * wy +
        tx * ty * x₁.s * y₂.s * (x₂.a * y₁.a + x₂.b * y₁.b + x₂.a * y₁.b + x₂.b * y₁.a), ?_⟩
      -- Wait: step via `x₁ * y₁ ~ x₂ * y₁ ~ x₂ * y₂`? Even cleaner: direct calculation!
      have ex1 := congrArg (fun u => ty * y₂.s * y₁.a * u) heqx
      have ex2 := congrArg (fun u => ty * y₂.s * y₁.b * u) heqx.symm
      have ey1 := congrArg (fun u => tx * x₁.s * x₂.a * u) heqy
      have ey2 := congrArg (fun u => tx * x₁.s * x₂.b * u) heqy.symm
      calc
        tx * ty * (x₂.s * y₂.s * (x₁.a * y₁.a + x₁.b * y₁.b) + x₁.s * y₁.s * (x₂.a * y₂.b + x₂.b * y₂.a)) +
            (ty * y₂.s * y₁.a * wx + ty * y₂.s * y₁.b * wx +
             tx * x₁.s * x₂.a * wy + tx * x₁.s * x₂.b * wy +
             tx * ty * x₁.s * y₂.s * (x₂.a * y₁.a + x₂.b * y₁.b + x₂.a * y₁.b + x₂.b * y₁.a))
          = ty * y₂.s * y₁.a * (tx * (x₂.s * x₁.a + x₁.s * x₂.b) + wx) +
            ty * y₂.s * y₁.b * (tx * (x₂.s * x₁.b + x₁.s * x₂.a) + wx) +
            tx * x₁.s * x₂.a * (ty * (y₂.s * y₁.a + y₁.s * y₂.b) + wy) +
            tx * x₁.s * x₂.b * (ty * (y₂.s * y₁.b + y₁.s * y₂.a) + wy) := by ring
        _ = ty * y₂.s * y₁.a * (tx * (x₂.s * x₁.b + x₁.s * x₂.a) + wx) +
            ty * y₂.s * y₁.b * (tx * (x₂.s * x₁.a + x₁.s * x₂.b) + wx) +
            tx * x₁.s * x₂.a * (ty * (y₂.s * y₁.b + y₁.s * y₂.a) + wy) +
            tx * x₁.s * x₂.b * (ty * (y₂.s * y₁.a + y₁.s * y₂.b) + wy) := by rw [ex1, ex2, ey1, ey2]
        _ = tx * ty * (x₂.s * y₂.s * (x₁.a * y₁.b + x₁.b * y₁.a) + x₁.s * y₁.s * (x₂.a * y₂.a + x₂.b * y₂.b)) +
            (ty * y₂.s * y₁.a * wx + ty * y₂.s * y₁.b * wx +
             tx * x₁.s * x₂.a * wy + tx * x₁.s * x₂.b * wy +
             tx * ty * x₁.s * y₂.s * (x₂.a * y₁.a + x₂.b * y₁.b + x₂.a * y₁.b + x₂.b * y₁.a)) := by ring

instance : CommRing (LocAlg k J) where
  add_assoc := Quotient.ind fun x => Quotient.ind fun y => Quotient.ind fun z =>
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  zero_add := Quotient.ind fun x => Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  add_zero := Quotient.ind fun x => Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := Quotient.ind fun x => Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  add_comm := Quotient.ind fun x => Quotient.ind fun y =>
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  left_distrib := Quotient.ind fun x => Quotient.ind fun y => Quotient.ind fun z =>
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  right_distrib := Quotient.ind fun x => Quotient.ind fun y => Quotient.ind fun z =>
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  zero_mul := Quotient.ind fun x => Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  mul_zero := Quotient.ind fun x => Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  mul_assoc := Quotient.ind fun x => Quotient.ind fun y => Quotient.ind fun z =>
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  one_mul := Quotient.ind fun x => Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  mul_one := Quotient.ind fun x => Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  mul_comm := Quotient.ind fun x => Quotient.ind fun y =>
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩

theorem ofTQ_zero : ofTQ (0 : TQ k J) = 0 := rfl
theorem ofTQ_one : ofTQ (1 : TQ k J) = 1 := rfl
theorem ofTQ_add (a b : TQ k J) : ofTQ (a + b) = ofTQ a + ofTQ b :=
  Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
theorem ofTQ_mul (a b : TQ k J) : ofTQ (a * b) = ofTQ a * ofTQ b :=
  Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
theorem ofTQ_natCast (n : ℕ) : ofTQ (n : TQ k J) = (n : LocAlg k J) := by
  induction n with
  | zero => exact ofTQ_zero
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ofTQ_add, ih, ofTQ_one]

theorem ofTQ_mul_invTQ (s : TQ k J) (hs : s ≠ 0) : ofTQ s * invTQ s hs = 1 :=
  Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩

theorem mkLoc_eq (a b s : TQ k J) (hs : s ≠ 0) :
    mkLoc a b s hs = (ofTQ a - ofTQ b) * invTQ s hs :=
  Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩

/-- Ring homomorphism `ℚ →+* LocAlg k J`, giving `LocAlg k J` its canonical `ℚ`-algebra structure. -/
def ratToLoc : ℚ →+* LocAlg k J where
  toFun q := (q.num : LocAlg k J) * invTQ (q.den : TQ k J) (tq_natCast_ne_zero q.den_nz)
  map_one' := by
    change ((1 : ℤ) : LocAlg k J) * invTQ ((1 : ℕ) : TQ k J) _ = 1
    simp only [Int.cast_one, Nat.cast_one, one_mul]
    exact Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  map_zero' := by
    change ((0 : ℤ) : LocAlg k J) * invTQ ((1 : ℕ) : TQ k J) _ = 0
    simp
  map_mul' q₁ q₂ := by
    have hinv : ∀ (n : ℕ) (hn : n ≠ 0), (n : LocAlg k J) * invTQ (n : TQ k J) (tq_natCast_ne_zero hn) = 1 :=
      fun n hn => by rw [← ofTQ_natCast]; exact ofTQ_mul_invTQ _ _
    have hmul : ∀ (q : ℚ), ((q.den : ℕ) : LocAlg k J) *
        ((q.num : LocAlg k J) * invTQ (q.den : TQ k J) (tq_natCast_ne_zero q.den_nz)) = (q.num : LocAlg k J) := by
      intro q
      calc
        ((q.den : ℕ) : LocAlg k J) * ((q.num : LocAlg k J) * invTQ (q.den : TQ k J) _)
          = (q.num : LocAlg k J) * (((q.den : ℕ) : LocAlg k J) * invTQ (q.den : TQ k J) _) := by ring
        _ = (q.num : LocAlg k J) * 1 := by rw [hinv q.den q.den_nz]
        _ = (q.num : LocAlg k J) := mul_one _
    -- Multiply both sides by `(q₁ * q₂).den * q₁.den * q₂.den` and cancel via its inverse!
    have hden_eq : ((q₁ * q₂).num : ℤ) * (q₁.den * q₂.den : ℤ) =
        (q₁.num * q₂.num : ℤ) * ((q₁ * q₂).den : ℤ) := by
      have hq : ((q₁ * q₂ : ℚ)) = (q₁.num * q₂.num : ℚ) / (q₁.den * q₂.den : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
        ring
      have h1 : ((q₁ * q₂).num : ℚ) / ((q₁ * q₂).den : ℚ) =
          (q₁.num * q₂.num : ℚ) / (q₁.den * q₂.den : ℚ) := by
        rw [Rat.num_div_den (q₁ * q₂), hq]
      have hd1 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).den_nz
      have hd2 : ((q₁.den : ℚ) * (q₂.den : ℚ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr q₁.den_nz) (Nat.cast_ne_zero.mpr q₂.den_nz)
      have hcross : ((q₁ * q₂).num : ℚ) * (q₁.den * q₂.den : ℚ) =
          (q₁.num * q₂.num : ℚ) * ((q₁ * q₂).den : ℚ) := by
        field_simp [hd1, hd2] at h1; linarith
      exact_mod_cast hcross
    have hcast : (((q₁ * q₂).num : LocAlg k J) * ((q₁.den : LocAlg k J) * (q₂.den : LocAlg k J))) =
        ((q₁.num : LocAlg k J) * (q₂.num : LocAlg k J)) * ((q₁ * q₂).den : LocAlg k J) := by
      simpa using congrArg (Int.cast : ℤ → LocAlg k J) hden_eq
    let D : ℕ := (q₁ * q₂).den * q₁.den * q₂.den
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (q₁ * q₂).den_nz q₁.den_nz) q₂.den_nz
    have hDmul : (D : LocAlg k J) *
          (((q₁ * q₂).num : LocAlg k J) * invTQ ((q₁ * q₂).den : TQ k J) (tq_natCast_ne_zero (q₁ * q₂).den_nz)) =
        (D : LocAlg k J) *
          (((q₁.num : LocAlg k J) * invTQ (q₁.den : TQ k J) (tq_natCast_ne_zero q₁.den_nz)) *
           ((q₂.num : LocAlg k J) * invTQ (q₂.den : TQ k J) (tq_natCast_ne_zero q₂.den_nz))) := by
      have hDc : (D : LocAlg k J) = ((q₁ * q₂).den : LocAlg k J) * (q₁.den : LocAlg k J) * (q₂.den : LocAlg k J) := by
        simp [D]
      rw [hDc]
      calc
        ((q₁ * q₂).den : LocAlg k J) * (q₁.den : LocAlg k J) * (q₂.den : LocAlg k J) *
            (((q₁ * q₂).num : LocAlg k J) * invTQ ((q₁ * q₂).den : TQ k J) _)
          = (((q₁ * q₂).den : LocAlg k J) * (((q₁ * q₂).num : LocAlg k J) * invTQ ((q₁ * q₂).den : TQ k J) _)) *
            ((q₁.den : LocAlg k J) * (q₂.den : LocAlg k J)) := by ring
        _ = ((q₁ * q₂).num : LocAlg k J) * ((q₁.den : LocAlg k J) * (q₂.den : LocAlg k J)) := by rw [hmul]
        _ = ((q₁.num : LocAlg k J) * (q₂.num : LocAlg k J)) * ((q₁ * q₂).den : LocAlg k J) := hcast
        _ = (((q₁.den : LocAlg k J) * ((q₁.num : LocAlg k J) * invTQ (q₁.den : TQ k J) _)) *
             ((q₂.den : LocAlg k J) * ((q₂.num : LocAlg k J) * invTQ (q₂.den : TQ k J) _))) *
            ((q₁ * q₂).den : LocAlg k J) := by rw [hmul, hmul]
        _ = ((q₁ * q₂).den : LocAlg k J) * (q₁.den : LocAlg k J) * (q₂.den : LocAlg k J) *
            (((q₁.num : LocAlg k J) * invTQ (q₁.den : TQ k J) _) *
             ((q₂.num : LocAlg k J) * invTQ (q₂.den : TQ k J) _)) := by ring
    have hcan := congrArg (fun u => invTQ (D : TQ k J) (tq_natCast_ne_zero hD) * u) hDmul
    have h1 : invTQ (D : TQ k J) (tq_natCast_ne_zero hD) * (D : LocAlg k J) = 1 := by
      rw [mul_comm]; exact hinv D hD
    simpa [← mul_assoc, h1] using hcan
  map_add' q₁ q₂ := by
    have hinv : ∀ (n : ℕ) (hn : n ≠ 0), (n : LocAlg k J) * invTQ (n : TQ k J) (tq_natCast_ne_zero hn) = 1 :=
      fun n hn => by rw [← ofTQ_natCast]; exact ofTQ_mul_invTQ _ _
    have hmul : ∀ (q : ℚ), ((q.den : ℕ) : LocAlg k J) *
        ((q.num : LocAlg k J) * invTQ (q.den : TQ k J) (tq_natCast_ne_zero q.den_nz)) = (q.num : LocAlg k J) := by
      intro q
      calc
        ((q.den : ℕ) : LocAlg k J) * ((q.num : LocAlg k J) * invTQ (q.den : TQ k J) _)
          = (q.num : LocAlg k J) * (((q.den : ℕ) : LocAlg k J) * invTQ (q.den : TQ k J) _) := by ring
        _ = (q.num : LocAlg k J) * 1 := by rw [hinv q.den q.den_nz]
        _ = (q.num : LocAlg k J) := mul_one _
    have hden_eq : ((q₁ + q₂).num : ℤ) * (q₁.den * q₂.den : ℤ) =
        (q₁.num * q₂.den + q₂.num * q₁.den : ℤ) * ((q₁ + q₂).den : ℤ) := by
      have h1 : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
          (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
        rw [Rat.num_div_den (q₁ + q₂), Rat.num_div_den q₁, Rat.num_div_den q₂]
      have hd0 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
      have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
      have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
      have hcross : ((q₁ + q₂).num : ℚ) * (q₁.den * q₂.den : ℚ) =
          (q₁.num * q₂.den + q₂.num * q₁.den : ℚ) * ((q₁ + q₂).den : ℚ) := by
        field_simp [hd0, hd1, hd2] at h1; linarith
      exact_mod_cast hcross
    have hcast : (((q₁ + q₂).num : LocAlg k J) * ((q₁.den : LocAlg k J) * (q₂.den : LocAlg k J))) =
        ((q₁.num : LocAlg k J) * (q₂.den : LocAlg k J) + (q₂.num : LocAlg k J) * (q₁.den : LocAlg k J)) *
          ((q₁ + q₂).den : LocAlg k J) := by
      simpa using congrArg (Int.cast : ℤ → LocAlg k J) hden_eq
    let D : ℕ := (q₁ + q₂).den * q₁.den * q₂.den
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (q₁ + q₂).den_nz q₁.den_nz) q₂.den_nz
    have hDmul : (D : LocAlg k J) *
          (((q₁ + q₂).num : LocAlg k J) * invTQ ((q₁ + q₂).den : TQ k J) (tq_natCast_ne_zero (q₁ + q₂).den_nz)) =
        (D : LocAlg k J) *
          (((q₁.num : LocAlg k J) * invTQ (q₁.den : TQ k J) (tq_natCast_ne_zero q₁.den_nz)) +
           ((q₂.num : LocAlg k J) * invTQ (q₂.den : TQ k J) (tq_natCast_ne_zero q₂.den_nz))) := by
      have hDc : (D : LocAlg k J) = ((q₁ + q₂).den : LocAlg k J) * (q₁.den : LocAlg k J) * (q₂.den : LocAlg k J) := by
        simp [D]
      rw [hDc]
      calc
        ((q₁ + q₂).den : LocAlg k J) * (q₁.den : LocAlg k J) * (q₂.den : LocAlg k J) *
            (((q₁ + q₂).num : LocAlg k J) * invTQ ((q₁ + q₂).den : TQ k J) _)
          = (((q₁ + q₂).den : LocAlg k J) * (((q₁ + q₂).num : LocAlg k J) * invTQ ((q₁ + q₂).den : TQ k J) _)) *
            ((q₁.den : LocAlg k J) * (q₂.den : LocAlg k J)) := by ring
        _ = ((q₁ + q₂).num : LocAlg k J) * ((q₁.den : LocAlg k J) * (q₂.den : LocAlg k J)) := by rw [hmul]
        _ = ((q₁.num : LocAlg k J) * (q₂.den : LocAlg k J) + (q₂.num : LocAlg k J) * (q₁.den : LocAlg k J)) *
              ((q₁ + q₂).den : LocAlg k J) := hcast
        _ = (((q₁.den : LocAlg k J) * ((q₁.num : LocAlg k J) * invTQ (q₁.den : TQ k J) _)) * (q₂.den : LocAlg k J) +
             ((q₂.den : LocAlg k J) * ((q₂.num : LocAlg k J) * invTQ (q₂.den : TQ k J) _)) * (q₁.den : LocAlg k J)) *
              ((q₁ + q₂).den : LocAlg k J) := by rw [hmul, hmul]
        _ = ((q₁ + q₂).den : LocAlg k J) * (q₁.den : LocAlg k J) * (q₂.den : LocAlg k J) *
            (((q₁.num : LocAlg k J) * invTQ (q₁.den : TQ k J) _) +
             ((q₂.num : LocAlg k J) * invTQ (q₂.den : TQ k J) _)) := by ring
    have hcan := congrArg (fun u => invTQ (D : TQ k J) (tq_natCast_ne_zero hD) * u) hDmul
    have h1 : invTQ (D : TQ k J) (tq_natCast_ne_zero hD) * (D : LocAlg k J) = 1 := by
      rw [mul_comm]; exact hinv D hD
    simpa [← mul_assoc, h1] using hcan

instance : Algebra ℚ (LocAlg k J) := RingHom.toAlgebra ratToLoc

theorem rat_smul_def (q : ℚ) (x : LocAlg k J) : q • x = ratToLoc q * x := rfl

theorem natCast_smul_one (n : ℕ) : (n : ℚ) • (1 : LocAlg k J) = (n : LocAlg k J) := by
  rw [rat_smul_def, mul_one, map_natCast]

/-- The positive cone `P ⊆ LocAlg k J`: elements `(a - b) / s` admitting `t ≠ 0, w` with
`t * b + w ≤ t * a + w`. -/
def inP : LocAlg k J → Prop :=
  Quotient.lift (fun x => ∃ t : TQ k J, t ≠ 0 ∧ ∃ w : TQ k J, t * x.b + w ≤ t * x.a + w)
    fun x y h => by
      have imp : ∀ u v : LocRep k J, u.Rel v →
          (∃ t : TQ k J, t ≠ 0 ∧ ∃ w : TQ k J, t * u.b + w ≤ t * u.a + w) →
          (∃ t : TQ k J, t ≠ 0 ∧ ∃ w : TQ k J, t * v.b + w ≤ t * v.a + w) := by
        intro u v huv ⟨t1, ht1, w1, hle⟩
        rcases huv with ⟨t0, ht0, w0, heq⟩
        refine ⟨t0 * t1 * u.s, tq_mul_ne_zero (tq_mul_ne_zero ht0 ht1) u.hs,
          t0 * t1 * v.s * u.b + t1 * w0 + t0 * v.s * w1, ?_⟩
        have hstep : t0 * v.s * (t1 * u.b + w1) ≤ t0 * v.s * (t1 * u.a + w1) :=
          tq_mul_le_mul (le_refl _) hle
        have hadd := tq_add_le_add (le_refl (t0 * t1 * u.s * v.b + t1 * w0)) hstep
        have heq' := congrArg (fun z => t1 * z) heq
        calc
          t0 * t1 * u.s * v.b + (t0 * t1 * v.s * u.b + t1 * w0 + t0 * v.s * w1)
            = (t0 * t1 * u.s * v.b + t1 * w0) + t0 * v.s * (t1 * u.b + w1) := by ring
          _ ≤ (t0 * t1 * u.s * v.b + t1 * w0) + t0 * v.s * (t1 * u.a + w1) := hadd
          _ = t1 * (t0 * (v.s * u.a + u.s * v.b) + w0) + t0 * v.s * w1 := by ring
          _ = t1 * (t0 * (v.s * u.b + u.s * v.a) + w0) + t0 * v.s * w1 := by rw [heq']
          _ = t0 * t1 * u.s * v.a + (t0 * t1 * v.s * u.b + t1 * w0 + t0 * v.s * w1) := by ring
      exact propext ⟨imp x y h, imp y x (LocRep.rel_symm h)⟩

theorem inP_mkLoc {a b s : TQ k J} {hs : s ≠ 0} :
    inP (mkLoc a b s hs) ↔ ∃ t : TQ k J, t ≠ 0 ∧ ∃ w : TQ k J, t * b + w ≤ t * a + w := Iff.rfl

theorem inP_zero : inP (0 : LocAlg k J) := ⟨1, tq_one_ne_zero, 0, le_refl _⟩

theorem inP_one : inP (1 : LocAlg k J) := ⟨1, tq_one_ne_zero, 0, by simpa using tq_zero_le (1 : TQ k J)⟩

theorem inP_ofTQ_sub {a b : TQ k J} (h : b ≤ a) : inP (ofTQ a - ofTQ b) := by
  have heq : ofTQ a - ofTQ b = mkLoc a b 1 tq_one_ne_zero :=
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  rw [heq, inP_mkLoc]
  exact ⟨1, tq_one_ne_zero, 0, by simpa using h⟩

theorem inP_add {x y : LocAlg k J} (hx : inP x) (hy : inP y) : inP (x + y) := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      rcases hx with ⟨t1, ht1, w1, h1⟩
      rcases hy with ⟨t2, ht2, w2, h2⟩
      refine ⟨t1 * t2, tq_mul_ne_zero ht1 ht2, t2 * ry.s * w1 + t1 * rx.s * w2, ?_⟩
      have ha := tq_mul_le_mul (le_refl (t2 * ry.s)) h1
      have hb := tq_mul_le_mul (le_refl (t1 * rx.s)) h2
      have hsum := tq_add_le_add ha hb
      calc
        t1 * t2 * (ry.s * rx.b + rx.s * ry.b) + (t2 * ry.s * w1 + t1 * rx.s * w2)
          = t2 * ry.s * (t1 * rx.b + w1) + t1 * rx.s * (t2 * ry.b + w2) := by ring
        _ ≤ t2 * ry.s * (t1 * rx.a + w1) + t1 * rx.s * (t2 * ry.a + w2) := hsum
        _ = t1 * t2 * (ry.s * rx.a + rx.s * ry.a) + (t2 * ry.s * w1 + t1 * rx.s * w2) := by ring

theorem inP_mul_ofTQ {u : TQ k J} {x : LocAlg k J} (hx : inP x) : inP (ofTQ u * x) := by
  induction x using Quotient.ind with
  | _ rx =>
    rcases hx with ⟨t, ht, w, hle⟩
    refine ⟨t, ht, u * w, ?_⟩
    have hm := tq_mul_le_mul (le_refl u) hle
    calc
      t * (u * rx.b + 0 * rx.a) + u * w = u * (t * rx.b + w) := by ring
      _ ≤ u * (t * rx.a + w) := hm
      _ = t * (u * rx.a + 0 * rx.b) + u * w := by ring

theorem inP_mul_invTQ {s : TQ k J} (hs : s ≠ 0) {x : LocAlg k J} (hx : inP x) :
    inP (invTQ s hs * x) := by
  induction x using Quotient.ind with
  | _ rx =>
    rcases hx with ⟨t, ht, w, hle⟩
    refine ⟨t, ht, w, ?_⟩
    simpa [one_mul, zero_mul, add_zero] using hle

theorem inP_smul_nonneg {q : ℚ} (hq : 0 ≤ q) {x : LocAlg k J} (hx : inP x) :
    inP (q • x) := by
  rw [rat_smul_def]
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq
  have hcast : (q.num : LocAlg k J) = ofTQ (q.num.natAbs : TQ k J) := by
    rw [ofTQ_natCast]
    have habs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum
    simpa using congrArg (Int.cast : ℤ → LocAlg k J) habs.symm
  show inP (((q.num : LocAlg k J) * invTQ (q.den : TQ k J) (tq_natCast_ne_zero q.den_nz)) * x)
  rw [hcast, mul_assoc]
  exact inP_mul_ofTQ (inP_mul_invTQ _ hx)

/-- Crucial non-degeneracy: `-1 ∉ P` whenever `2 ≤ |J|`, proved by evaluating at our concrete
`flatteningSpectralPoint`! -/
theorem not_inP_neg_one (hJ : 2 ≤ Fintype.card J) : ¬ inP (-1 : LocAlg k J) := by
  classical
  -- Construct a nontrivial cut `cut : J → Bool` from `2 ≤ |J|`.
  have hex : ∃ a b : J, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  rcases hex with ⟨a, b, hab⟩
  let cut : J → Bool := fun j => decide (j = a)
  have hT : ∃ j, cut j = true := ⟨a, by simp [cut]⟩
  have hF : ∃ j, cut j = false := ⟨b, by simp [cut, hab.symm]⟩
  let F : SpectralPoint k J := flatteningSpectralPoint cut hT hF
  intro hneg
  have hrep : (-1 : LocAlg k J) = mkLoc 0 1 1 tq_one_ne_zero := rfl
  rw [hrep, inP_mkLoc] at hneg
  rcases hneg with ⟨t, ht, w, hle⟩
  have hmono := F.onTQ_mono hle
  rw [F.onTQ_add, F.onTQ_add, F.onTQ_mul, F.onTQ_mul, F.onTQ_one, F.onTQ_zero, mul_one, mul_zero] at hmono
  have h1 : 1 ≤ F.onTQ t := F.onTQ_one_le ht
  linarith

/-- Every element `z : LocAlg k J` lies in `[-N, N]` in the `P`-order for some natural `N`. -/
theorem exists_nat_bound (z : LocAlg k J) :
    ∃ N : ℕ, inP ((N : LocAlg k J) - z) ∧ inP (z + (N : LocAlg k J)) := by
  induction z using Quotient.ind with
  | _ r =>
    obtain ⟨N₁, hN₁⟩ := tq_exists_nat_ge r.a
    obtain ⟨N₂, hN₂⟩ := tq_exists_nat_ge r.b
    let N : ℕ := N₁ + N₂
    have h1s : (1 : TQ k J) ≤ r.s := tq_one_le_of_ne_zero r.hs
    have hN1 : r.a ≤ (N : TQ k J) * r.s := by
      calc
        r.a ≤ (N₁ : TQ k J) := hN₁
        _ ≤ (N : TQ k J) := tq_natCast_le_natCast (Nat.le_add_right N₁ N₂)
        _ = (N : TQ k J) * 1 := (mul_one _).symm
        _ ≤ (N : TQ k J) * r.s := tq_mul_le_mul (le_refl _) h1s
    have hN2 : r.b ≤ (N : TQ k J) * r.s := by
      calc
        r.b ≤ (N₂ : TQ k J) := hN₂
        _ ≤ (N : TQ k J) := tq_natCast_le_natCast (Nat.le_add_left N₂ N₁)
        _ = (N : TQ k J) * 1 := (mul_one _).symm
        _ ≤ (N : TQ k J) * r.s := tq_mul_le_mul (le_refl _) h1s
    let z : LocAlg k J := mkLoc r.a r.b r.s r.hs
    refine ⟨N, ?_, ?_⟩
    · have hsub : (N : LocAlg k J) - z =
          mkLoc ((N : TQ k J) * r.s + r.b) r.a r.s r.hs := by
        rw [← ofTQ_natCast]
        exact Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
      change inP ((N : LocAlg k J) - z)
      rw [hsub, inP_mkLoc]
      exact ⟨1, tq_one_ne_zero, 0, by
        simpa using le_trans hN1 (tq_le_add_right ((N : TQ k J) * r.s) r.b)⟩
    · have hadd : z + (N : LocAlg k J) =
          mkLoc (r.a + (N : TQ k J) * r.s) r.b r.s r.hs := by
        rw [← ofTQ_natCast]
        exact Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
      change inP (z + (N : LocAlg k J))
      rw [hadd, inP_mkLoc]
      exact ⟨1, tq_one_ne_zero, 0, by
        simpa using le_trans hN2 (by rw [add_comm]; exact tq_le_add_right ((N : TQ k J) * r.s) r.a)⟩

noncomputable def locBound (z : LocAlg k J) : ℕ :=
  Classical.choose (exists_nat_bound z)

theorem locBound_sub_inP (z : LocAlg k J) : inP ((locBound z : LocAlg k J) - z) :=
  (Classical.choose_spec (exists_nat_bound z)).1

theorem locBound_add_inP (z : LocAlg k J) : inP (z + (locBound z : LocAlg k J)) :=
  (Classical.choose_spec (exists_nat_bound z)).2

end LocalizedAlgebra

/-! ### 3. Zorn Separation, Compactness of `StateSet`, and Extreme Point Multiplicativity -/

section StateSeparation

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- The compact convex set of positive normalized `ℚ`-linear states on `LocAlg k J`. -/
def StateSet : Set (LocAlg k J → ℝ) :=
  { f | f 1 = 1 ∧
        (∀ x y, f (x + y) = f x + f y) ∧
        (∀ (q : ℚ) x, f (q • x) = (q : ℝ) * f x) ∧
        (∀ x, inP x → 0 ≤ f x) }

theorem StateSet.map_zero {f : LocAlg k J → ℝ} (hf : f ∈ StateSet) : f 0 = 0 := by
  have h := hf.2.2.1 0 0; simpa using h

theorem StateSet.map_neg {f : LocAlg k J → ℝ} (hf : f ∈ StateSet) (x : LocAlg k J) :
    f (-x) = -f x := by
  have h := hf.2.2.1 (-1) x; simpa using h

theorem StateSet.map_sub {f : LocAlg k J → ℝ} (hf : f ∈ StateSet) (x y : LocAlg k J) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf.2.1, StateSet.map_neg hf, sub_eq_add_neg]

theorem StateSet.map_natCast {f : LocAlg k J → ℝ} (hf : f ∈ StateSet) (n : ℕ) :
    f (n : LocAlg k J) = (n : ℝ) := by
  rw [← natCast_smul_one, hf.2.2.1, hf.1]; simp

theorem StateSet.mem_Icc_bound {f : LocAlg k J → ℝ} (hf : f ∈ StateSet) (x : LocAlg k J) :
    f x ∈ Set.Icc (-(locBound x : ℝ)) (locBound x : ℝ) := by
  have h1 : 0 ≤ f ((locBound x : LocAlg k J) - x) := hf.2.2.2 _ (locBound_sub_inP x)
  have h2 : 0 ≤ f (x + (locBound x : LocAlg k J)) := hf.2.2.2 _ (locBound_add_inP x)
  rw [StateSet.map_sub hf, StateSet.map_natCast hf] at h1
  rw [hf.2.1, StateSet.map_natCast hf] at h2
  exact ⟨by linarith, by linarith⟩

theorem isClosed_stateSet : IsClosed (StateSet (k := k) (J := J)) := by
  have hEq : StateSet (k := k) (J := J) =
      { f | f 1 = 1 } ∩
      (⋂ x : LocAlg k J, ⋂ y : LocAlg k J, { f | f (x + y) = f x + f y }) ∩
      (⋂ q : ℚ, ⋂ x : LocAlg k J, { f | f (q • x) = (q : ℝ) * f x }) ∩
      (⋂ x : { x : LocAlg k J // inP x }, { f | 0 ≤ f x.1 }) := by
    ext f
    simp [StateSet, Set.mem_iInter, and_assoc]
  rw [hEq]
  refine (((isClosed_eq (continuous_apply 1) continuous_const).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun q => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply (q • x)) (continuous_const.mul (continuous_apply x))
  · exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x.1)

theorem isCompact_stateSet : IsCompact (StateSet (k := k) (J := J)) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun x : LocAlg k J => isCompact_Icc (a := -(locBound x : ℝ)) (b := (locBound x : ℝ)))
    isClosed_stateSet fun f hf x _ => StateSet.mem_Icc_bound hf x

/-- Partial `ℚ`-linear functional positive on a cone `P'` (total function `fn` ignored outside `dom`). -/
structure ExtPair (k : Type*) [Field k] (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J]
    (P' : LocAlg k J → Prop) where
  dom : Submodule ℚ (LocAlg k J)
  fn : LocAlg k J → ℝ
  one_mem : (1 : LocAlg k J) ∈ dom
  map_one : fn 1 = 1
  map_add : ∀ x ∈ dom, ∀ y ∈ dom, fn (x + y) = fn x + fn y
  map_smul : ∀ (q : ℚ), ∀ x ∈ dom, fn (q • x) = (q : ℝ) * fn x
  pos : ∀ x ∈ dom, P' x → 0 ≤ fn x

/-- **Cone Separation via Zorn's Lemma (ETG lines 1035–1044)**:
If `z₀ ∉ P`, there exists a positive normalized `ℚ`-linear state `f ∈ StateSet` with `f z₀ ≤ 0`. -/
theorem exists_state_nonpos_of_not_inP (hJ : 2 ≤ Fintype.card J)
    {z₀ : LocAlg k J} (hz₀ : ¬ inP z₀) :
    ∃ f ∈ StateSet (k := k) (J := J), f z₀ ≤ 0 := by
  classical
  -- Enlarged cone `P' = P - ℚ≥0 · z₀`
  let P' : LocAlg k J → Prop := fun x => ∃ p, inP p ∧ ∃ q : ℚ, 0 ≤ q ∧ x = p - q • z₀
  have hP'_ofP : ∀ x, inP x → P' x := fun x hx => ⟨x, hx, 0, le_refl 0, by simp⟩
  have hP'_negz : P' (-z₀) := ⟨0, inP_zero, 1, by norm_num, by simp⟩
  have hP'_add : ∀ {x y}, P' x → P' y → P' (x + y) := by
    rintro x y ⟨p1, hp1, q1, hq1, rfl⟩ ⟨p2, hp2, q2, hq2, rfl⟩
    refine ⟨p1 + p2, inP_add hp1 hp2, q1 + q2, add_nonneg hq1 hq2, ?_⟩
    rw [add_smul]; abel
  have hP'_smul : ∀ {q : ℚ}, 0 ≤ q → ∀ {x}, P' x → P' (q • x) := by
    rintro q hq x ⟨p, hp, r, hr, rfl⟩
    refine ⟨q • p, inP_smul_nonneg hq hp, q * r, mul_nonneg hq hr, ?_⟩
    rw [smul_sub, mul_smul]
  have hP'_not_neg1 : ¬ P' (-1) := by
    rintro ⟨p, hp, q, hq, heq⟩
    by_cases hq0 : q = 0
    · subst hq0; simp only [zero_smul, sub_zero] at heq
      exact not_inP_neg_one hJ (heq ▸ hp)
    · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hz : z₀ = q⁻¹ • (1 + p) := by
        have h1 : q • z₀ = 1 + p := by
          calc
            q • z₀ = q • z₀ + (-1) + 1 := by ring
            _ = q • z₀ + (p - q • z₀) + 1 := by rw [heq]
            _ = 1 + p := by ring
        rw [← h1, inv_smul_smul₀ hq0]
      exact hz₀ (hz ▸ inP_smul_nonneg (inv_nonneg.mpr hq) (inP_add inP_one hp))
  -- Preorder on partial extensions `ExtPair k J P'`
  let lePair (p1 p2 : ExtPair k J P') : Prop :=
    p1.dom ≤ p2.dom ∧ ∀ x ∈ p1.dom, p2.fn x = p1.fn x
  have hle_refl : ∀ p, lePair p p := fun p => ⟨le_refl _, fun _ _ => rfl⟩
  haveI : Std.Refl lePair := ⟨hle_refl⟩
  have hle_trans : ∀ {p1 p2 p3}, lePair p1 p2 → lePair p2 p3 → lePair p1 p3 :=
    fun h12 h23 => ⟨le_trans h12.1 h23.1, fun x hx => (h23.2 x (h12.1 hx)).trans (h12.2 x hx)⟩
  -- Base element on `ℚ ∙ 1`
  have h1_ne : ∀ q : ℚ, q • (1 : LocAlg k J) = 0 → q = 0 := by
    intro q hq
    by_contra hq0
    have h10 : (-1 : LocAlg k J) = 0 := by
      have := congrArg (fun u => (-q⁻¹) • u) hq
      simpa [smul_smul, inv_mul_cancel₀ hq0] using this
    exact hP'_not_neg1 (h10 ▸ hP'_ofP 0 inP_zero)
  let baseDom : Submodule ℚ (LocAlg k J) := Submodule.span ℚ {(1 : LocAlg k J)}
  have hmem_base : ∀ x ∈ baseDom, ∃ q : ℚ, x = q • (1 : LocAlg k J) := by
    intro x hx; rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩; exact ⟨q, rfl⟩
  let baseFn : LocAlg k J → ℝ := fun x =>
    if h : x ∈ baseDom then ((Classical.choose (hmem_base x h) : ℚ) : ℝ) else 0
  have hbase_eval : ∀ q : ℚ, baseFn (q • (1 : LocAlg k J)) = (q : ℝ) := by
    intro q
    have hmem : q • (1 : LocAlg k J) ∈ baseDom := Submodule.mem_span_singleton.mpr ⟨q, rfl⟩
    dsimp only [baseFn]; rw [dif_pos hmem]
    have hspec := Classical.choose_spec (hmem_base _ hmem)
    have hsub : (Classical.choose (hmem_base _ hmem) - q) • (1 : LocAlg k J) = 0 := by
      rw [sub_smul, ← hspec, sub_self]
    have heq : Classical.choose (hmem_base _ hmem) = q := sub_eq_zero.mp (h1_ne _ hsub)
    rw [heq]
  let p0 : ExtPair k J P' :=
    { dom := baseDom
      fn := baseFn
      one_mem := Submodule.subset_span (Set.mem_singleton 1)
      map_one := by simpa using hbase_eval 1
      map_add := fun x hx y hy => by
        rcases hmem_base x hx with ⟨q1, rfl⟩
        rcases hmem_base y hy with ⟨q2, rfl⟩
        rw [← add_smul, hbase_eval, hbase_eval, hbase_eval, Rat.cast_add]
      map_smul := fun q x hx => by
        rcases hmem_base x hx with ⟨q1, rfl⟩
        rw [smul_smul, hbase_eval, hbase_eval, Rat.cast_mul]
      pos := fun x hx hpx => by
        rcases hmem_base x hx with ⟨q, rfl⟩
        rw [hbase_eval]
        by_contra hlt; push Not at hlt
        have hqneg : q < 0 := by exact_mod_cast hlt
        have hinv : 0 ≤ (-q)⁻¹ := inv_nonneg.mpr (by linarith)
        have hneg1 : (-1 : LocAlg k J) = (-q)⁻¹ • (q • 1) := by
          rw [smul_smul]
          have hqq : (-q)⁻¹ * q = -1 := by field_simp [ne_of_lt hqneg]
          rw [hqq]; simp
        exact hP'_not_neg1 (hneg1 ▸ hP'_smul hinv hpx) }
  -- Apply Zorn's lemma (`exists_maximal_of_nonempty_chains_bounded`) using `lePair`!
  have hchain : ∀ c : Set (ExtPair k J P'), IsChain lePair c → c.Nonempty →
      ∃ ub : ExtPair k J P', ∀ p ∈ c, lePair p ub := by
    intro c hc ⟨pStart, hpStart⟩
    let carrier : Set (LocAlg k J) := { x | ∃ p ∈ c, x ∈ p.dom }
    let domUb : Submodule ℚ (LocAlg k J) :=
      { carrier := carrier
        zero_mem' := ⟨pStart, hpStart, pStart.dom.zero_mem⟩
        add_mem' := fun {x y} ⟨p1, hp1, hx1⟩ ⟨p2, hp2, hy2⟩ => by
          rcases hc.total hp1 hp2 with h12 | h21
          · exact ⟨p2, hp2, p2.dom.add_mem (h12.1 hx1) hy2⟩
          · exact ⟨p1, hp1, p1.dom.add_mem hx1 (h21.1 hy2)⟩
        smul_mem' := fun q {x} ⟨p, hp, hx⟩ => ⟨p, hp, p.dom.smul_mem q hx⟩ }
    let fnUb : LocAlg k J → ℝ := fun x =>
      if h : ∃ p ∈ c, x ∈ p.dom then (Classical.choose h).fn x else 0
    have hfn_eq : ∀ p ∈ c, ∀ x ∈ p.dom, fnUb x = p.fn x := by
      intro p hp x hx
      have hex : ∃ p' ∈ c, x ∈ p'.dom := ⟨p, hp, hx⟩
      dsimp only [fnUb]; rw [dif_pos hex]
      rcases Classical.choose_spec hex with ⟨hp', hx'⟩
      rcases hc.total hp hp' with h12 | h21
      · exact h12.2 x hx
      · exact (h21.2 x hx').symm
    let ub : ExtPair k J P' :=
      { dom := domUb
        fn := fnUb
        one_mem := ⟨pStart, hpStart, pStart.one_mem⟩
        map_one := by rw [hfn_eq pStart hpStart 1 pStart.one_mem, pStart.map_one]
        map_add := fun x ⟨p1, hp1, hx1⟩ y ⟨p2, hp2, hy2⟩ => by
          rcases hc.total hp1 hp2 with h12 | h21
          · have hx2 := h12.1 hx1
            rw [hfn_eq p2 hp2 (x + y) (p2.dom.add_mem hx2 hy2), hfn_eq p2 hp2 x hx2,
                hfn_eq p2 hp2 y hy2, p2.map_add x hx2 y hy2]
          · have hy1 := h21.1 hy2
            rw [hfn_eq p1 hp1 (x + y) (p1.dom.add_mem hx1 hy1), hfn_eq p1 hp1 x hx1,
                hfn_eq p1 hp1 y hy1, p1.map_add x hx1 y hy1]
        map_smul := fun q x ⟨p, hp, hx⟩ => by
          rw [hfn_eq p hp (q • x) (p.dom.smul_mem q hx), hfn_eq p hp x hx, p.map_smul q x hx]
        pos := fun x ⟨p, hp, hx⟩ hpx => by
          rw [hfn_eq p hp x hx]; exact p.pos x hx hpx }
    exact ⟨ub, fun p hp => ⟨fun x hx => ⟨p, hp, hx⟩, fun x hx => hfn_eq p hp x hx⟩⟩
  haveI : Nonempty (ExtPair k J P') := ⟨p0⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_nonempty_chains_bounded hchain hle_trans
  -- Show `m.dom = ⊤`!
  have hdom_top : ∀ h : LocAlg k J, h ∈ m.dom := by
    intro h
    by_contra hnot
    let L : Set ℝ := { r | ∃ x ∈ m.dom, P' (h - x) ∧ r = m.fn x }
    let U : Set ℝ := { r | ∃ y ∈ m.dom, P' (y - h) ∧ r = m.fn y }
    have hL_ne : L.Nonempty := by
      let N : ℚ := (locBound h : ℚ)
      have hx_mem : (-N) • (1 : LocAlg k J) ∈ m.dom := m.dom.smul_mem (-N) m.one_mem
      refine ⟨m.fn ((-N) • 1), (-N) • 1, hx_mem, ?_, rfl⟩
      have heq : h - (-N) • (1 : LocAlg k J) = h + (locBound h : LocAlg k J) := by
        rw [neg_smul, sub_neg_eq_add, natCast_smul_one]
      rw [heq]; exact hP'_ofP _ (locBound_add_inP h)
    have hU_ne : U.Nonempty := by
      let N : ℚ := (locBound h : ℚ)
      have hy_mem : N • (1 : LocAlg k J) ∈ m.dom := m.dom.smul_mem N m.one_mem
      refine ⟨m.fn (N • 1), N • 1, hy_mem, ?_, rfl⟩
      have heq : N • (1 : LocAlg k J) - h = (locBound h : LocAlg k J) - h := by
        rw [natCast_smul_one]
      rw [heq]; exact hP'_ofP _ (locBound_sub_inP h)
    have hLU : ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
      rintro a ⟨x, hx, hpx, rfl⟩ b ⟨y, hy, hpy, rfl⟩
      have hsub : y - x = (y - h) + (h - x) := by abel
      have hp : P' (y - x) := hsub ▸ hP'_add hpy hpx
      have hpos := m.pos (y - x) (m.dom.sub_mem hy hx) hp
      have hneg : m.fn (-x) = -m.fn x := by simpa using m.map_smul (-1) x hx
      rw [sub_eq_add_neg, m.map_add y hy (-x) (m.dom.neg_mem hx), hneg] at hpos
      linarith
    have hL_bdd : BddAbove L := by
      rcases hU_ne with ⟨b, hb⟩; exact ⟨b, fun a ha => hLU a ha b hb⟩
    let c : ℝ := sSup L
    have hc_ge : ∀ a ∈ L, a ≤ c := fun a ha => le_csSup hL_bdd ha
    have hc_le : ∀ b ∈ U, c ≤ b := fun b hb => csSup_le hL_ne fun a ha => hLU a ha b hb
    -- Extend `m` to `dom' = m.dom ⊔ (ℚ ∙ h)` with `fn'(x + q • h) = m.fn x + q * c`!
    let dom' : Submodule ℚ (LocAlg k J) := m.dom ⊔ Submodule.span ℚ {h}
    have hmem_dom' : ∀ z ∈ dom', ∃ x ∈ m.dom, ∃ q : ℚ, z = x + q • h := by
      intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨q, rfl⟩
      exact ⟨x, hx, q, rfl⟩
    have huniq : ∀ {x1 x2 : LocAlg k J}, x1 ∈ m.dom → x2 ∈ m.dom → ∀ {q1 q2 : ℚ},
        x1 + q1 • h = x2 + q2 • h → x1 = x2 ∧ q1 = q2 := by
      intro x1 x2 hx1 hx2 q1 q2 heq
      have hq : q1 = q2 := by
        by_contra hne
        have hsub : (q1 - q2) • h = x2 - x1 := by
          rw [sub_smul]
          apply eq_of_sub_eq_zero
          calc
            q1 • h - q2 • h - (x2 - x1) = (x1 + q1 • h) - (x2 + q2 • h) := by abel
            _ = 0 := sub_eq_zero.mpr heq
        have hmem : h ∈ m.dom := by
          have : h = (q1 - q2)⁻¹ • (x2 - x1) := by
            rw [← hsub, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
          rw [this]; exact m.dom.smul_mem _ (m.dom.sub_mem hx2 hx1)
        exact hnot hmem
      subst hq
      exact ⟨add_right_cancel heq, rfl⟩
    let fn' : LocAlg k J → ℝ := fun z =>
      if hz : z ∈ dom' then
        m.fn (Classical.choose (hmem_dom' z hz)) +
          ((Classical.choose (Classical.choose_spec (hmem_dom' z hz)).2 : ℚ) : ℝ) * c
      else 0
    have hfn'_eval : ∀ x ∈ m.dom, ∀ q : ℚ, fn' (x + q • h) = m.fn x + (q : ℝ) * c := by
      intro x hx q
      have hz : x + q • h ∈ dom' :=
        Submodule.add_mem _ (Submodule.mem_sup_left hx)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨q, rfl⟩))
      dsimp only [fn']; rw [dif_pos hz]
      have hx' := (Classical.choose_spec (hmem_dom' _ hz)).1
      have heq := Classical.choose_spec (Classical.choose_spec (hmem_dom' _ hz)).2
      rcases huniq hx' hx heq.symm with ⟨hx_eq, hq_eq⟩
      rw [hq_eq, hx_eq]
    let m' : ExtPair k J P' :=
      { dom := dom'
        fn := fn'
        one_mem := Submodule.mem_sup_left m.one_mem
        map_one := by simpa [m.map_one] using hfn'_eval 1 m.one_mem 0
        map_add := fun z1 hz1 z2 hz2 => by
          rcases hmem_dom' z1 hz1 with ⟨x1, hx1, q1, rfl⟩
          rcases hmem_dom' z2 hz2 with ⟨x2, hx2, q2, rfl⟩
          have heq : (x1 + q1 • h) + (x2 + q2 • h) = (x1 + x2) + (q1 + q2) • h := by
            rw [add_smul]; abel
          rw [heq, hfn'_eval (x1 + x2) (m.dom.add_mem hx1 hx2) (q1 + q2),
              hfn'_eval x1 hx1 q1, hfn'_eval x2 hx2 q2, m.map_add x1 hx1 x2 hx2, Rat.cast_add]
          ring
        map_smul := fun r z hz => by
          rcases hmem_dom' z hz with ⟨x, hx, q, rfl⟩
          have heq : r • (x + q • h) = r • x + (r * q) • h := by rw [smul_add, mul_smul]
          rw [heq, hfn'_eval (r • x) (m.dom.smul_mem r hx) (r * q), hfn'_eval x hx q,
              m.map_smul r x hx, Rat.cast_mul]
          ring
        pos := fun z hz hpz => by
          rcases hmem_dom' z hz with ⟨x, hx, q, rfl⟩
          rw [hfn'_eval x hx q]
          rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
          · have hpos : 0 < -q := neg_pos.mpr hqneg
            have hinv : 0 ≤ (-q)⁻¹ := inv_nonneg.mpr (le_of_lt hpos)
            have hpy : P' (((-q)⁻¹ • x) - h) := by
              have heq : ((-q)⁻¹ • x) - h = (-q)⁻¹ • (x + q • h) := by
                rw [smul_add, smul_smul]
                have hmul : (-q)⁻¹ * q = -1 := by field_simp [ne_of_lt hqneg]
                rw [hmul, neg_one_smul, sub_eq_add_neg]
              rw [heq]; exact hP'_smul hinv hpz
            have hUmem : m.fn ((-q)⁻¹ • x) ∈ U := ⟨(-q)⁻¹ • x, m.dom.smul_mem _ hx, hpy, rfl⟩
            have hle := hc_le _ hUmem
            rw [m.map_smul (-q)⁻¹ x hx] at hle
            have hqR : (0 : ℝ) < (-q : ℚ) := by exact_mod_cast hpos
            have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hqR)
            have h1 : ((-q : ℚ) : ℝ) * (((-q)⁻¹ : ℚ) : ℝ) = 1 := by
              rw [← Rat.cast_mul, mul_inv_cancel₀ (ne_of_gt hpos), Rat.cast_one]
            rw [← mul_assoc, h1, one_mul, Rat.cast_neg] at hmul
            linarith
          · simp only [zero_smul, add_zero, Rat.cast_zero, zero_mul] at hpz ⊢
            exact m.pos x hx hpz
          · have hinv : 0 ≤ q⁻¹ := inv_nonneg.mpr (le_of_lt hqpos)
            have hpx : P' (h - (-q⁻¹) • x) := by
              have heq : h - (-q⁻¹) • x = q⁻¹ • (x + q • h) := by
                rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hqpos), one_smul,
                    neg_smul, sub_neg_eq_add, add_comm]
              rw [heq]; exact hP'_smul hinv hpz
            have hLmem : m.fn ((-q⁻¹) • x) ∈ L := ⟨(-q⁻¹) • x, m.dom.smul_mem _ hx, hpx, rfl⟩
            have hge := hc_ge _ hLmem
            rw [m.map_smul (-q⁻¹) x hx] at hge
            have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
            have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hqR)
            have h1 : (q : ℝ) * (((-q⁻¹ : ℚ) : ℝ)) = -1 := by
              rw [← Rat.cast_mul, mul_neg, mul_inv_cancel₀ (ne_of_gt hqpos), Rat.cast_neg, Rat.cast_one]
            rw [← mul_assoc, h1, neg_one_mul] at hmul
            linarith }
    have hle : lePair m m' :=
      ⟨le_sup_left, fun x hx => by simpa using hfn'_eval x hx 0⟩
    have hback := hm_max m' hle
    exact hnot (hback.1 (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton h))))
  refine ⟨m.fn, ⟨m.map_one, fun x y => m.map_add x (hdom_top x) y (hdom_top y),
    fun q x => m.map_smul q x (hdom_top x), fun x hx => m.pos x (hdom_top x) (hP'_ofP x hx)⟩, ?_⟩
  have hneg : 0 ≤ m.fn (-z₀) := m.pos (-z₀) (hdom_top (-z₀)) hP'_negz
  have h1 : m.fn (-z₀) = -m.fn z₀ := by simpa using m.map_smul (-1) z₀ (hdom_top z₀)
  linarith

/-- A nonempty closed face of `StateSet`. -/
def IsClosedFace (F : Set (LocAlg k J → ℝ)) : Prop :=
  F ⊆ StateSet ∧ F.Nonempty ∧ IsClosed F ∧
  ∀ f₁ ∈ StateSet, ∀ f₂ ∈ StateSet, ∀ t : ℝ, 0 < t → t < 1 →
    (fun x => t * f₁ x + (1 - t) * f₂ x) ∈ F → f₁ ∈ F ∧ f₂ ∈ F

/-- **Extreme State Separation Theorem (ETG lines 1045–1054)**:
If `z₀ ∉ P`, there exists a genuine `SpectralPoint k J` whose rational extension to `LocAlg k J`
satisfies `ℓ z₀ ≤ 0`! -/
theorem exists_spectralPoint_nonpos_of_not_inP (hJ : 2 ≤ Fintype.card J)
    {z₀ : LocAlg k J} (hz₀ : ¬ inP z₀) :
    ∃ (F : SpectralPoint k J) (ℓ : LocAlg k J → ℝ),
      ℓ ∈ StateSet ∧ (∀ X : SiteTensor k J, ℓ (ofTQ (toTQ X)) = F X) ∧
      (∀ s x, ℓ (ofTQ s * x) = ℓ (ofTQ s) * ℓ x) ∧ ℓ z₀ ≤ 0 := by
  obtain ⟨f₀, hf₀_mem, hf₀_le⟩ := exists_state_nonpos_of_not_inP hJ hz₀
  -- Minimize `f ↦ f z₀` over compact nonempty `StateSet`.
  obtain ⟨fMin, hfMin_mem, hfMin_le⟩ :=
    isCompact_stateSet.exists_isMinOn ⟨f₀, hf₀_mem⟩ (continuous_apply z₀).continuousOn
  let m₀ : ℝ := fMin z₀
  have hm₀_le : m₀ ≤ 0 := le_trans (hfMin_le hf₀_mem) hf₀_le
  let F₀ : Set (LocAlg k J → ℝ) := { f ∈ StateSet | f z₀ = m₀ }
  have hF₀_face : IsClosedFace F₀ := by
    refine ⟨fun _ h => h.1, ⟨fMin, hfMin_mem, rfl⟩,
      isClosed_stateSet.inter (isClosed_eq (continuous_apply z₀) continuous_const), ?_⟩
    intro f₁ hf₁ f₂ hf₂ t ht0 ht1 hcomb
    have h1 : m₀ ≤ f₁ z₀ := hfMin_le hf₁
    have h2 : m₀ ≤ f₂ z₀ := hfMin_le hf₂
    have heq : t * f₁ z₀ + (1 - t) * f₂ z₀ = m₀ := hcomb.2
    have he1 : f₁ z₀ = m₀ := by nlinarith
    have he2 : f₂ z₀ = m₀ := by nlinarith
    exact ⟨⟨hf₁, he1⟩, ⟨hf₂, he2⟩⟩
  -- Apply Zorn's lemma (`zorn_superset_nonempty`) to the collection of closed faces inside `F₀`.
  let Faces : Set (Set (LocAlg k J → ℝ)) := { F | IsClosedFace F ∧ F ⊆ F₀ }
  have hFaces_chain : ∀ c ⊆ Faces, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ Faces, ∀ F ∈ c, lb ⊆ F := by
    intro c hcS hcChain hcNe
    let lb : Set (LocAlg k J → ℝ) := ⋂₀ c
    haveI : Nonempty c := hcNe.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := fun U hU V hV => by
      rcases hcChain.total hU hV with hUV | hVU
      · exact ⟨U, hU, le_refl U, hUV⟩
      · exact ⟨V, hV, hVU, le_refl V⟩
    have hlb_ne : lb.Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun U hU => (hcS hU).1.2.1)
        (fun U hU => isCompact_stateSet.of_isClosed_subset (hcS hU).1.2.2.1 (hcS hU).1.1)
        (fun U hU => (hcS hU).1.2.2.1)
    rcases hcNe with ⟨F1, hF1⟩
    have hlb_sub_F1 : lb ⊆ F1 := Set.sInter_subset_of_mem hF1
    refine ⟨lb, ⟨⟨hlb_sub_F1.trans (hcS hF1).1.1, hlb_ne,
      isClosed_sInter fun U hU => (hcS hU).1.2.2.1, ?_⟩, hlb_sub_F1.trans (hcS hF1).2⟩,
      fun U hU => Set.sInter_subset_of_mem hU⟩
    intro f₁ hf₁ f₂ hf₂ t ht0 ht1 hcomb
    constructor
    · exact fun U hU => ((hcS hU).1.2.2.2 f₁ hf₁ f₂ hf₂ t ht0 ht1 (hcomb U hU)).1
    · exact fun U hU => ((hcS hU).1.2.2.2 f₁ hf₁ f₂ hf₂ t ht0 ht1 (hcomb U hU)).2
  obtain ⟨Fmin, hFmin_sub, hFmin_min⟩ :=
    zorn_superset_nonempty Faces hFaces_chain F₀ ⟨hF₀_face, Set.Subset.rfl⟩
  have hFmin_face : IsClosedFace Fmin := hFmin_min.prop.1
  rcases hFmin_face.2.1 with ⟨ℓ, hℓ_mem⟩
  have hℓ_state : ℓ ∈ StateSet := hFmin_face.1 hℓ_mem
  have hℓ_z₀ : ℓ z₀ ≤ 0 := by
    have : ℓ ∈ F₀ := hFmin_sub hℓ_mem
    rw [this.2]; exact hm₀_le
  -- Minimality forces `Fmin = {ℓ}`, hence `ℓ` is an extreme point of `StateSet`!
  have hFmin_sing : ∀ g ∈ Fmin, g = ℓ := by
    intro g hg
    by_contra hne
    have hex : ∃ x : LocAlg k J, g x ≠ ℓ x := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨x, hx⟩
    have hFmin_comp : IsCompact Fmin :=
      isCompact_stateSet.of_isClosed_subset hFmin_face.2.2.1 hFmin_face.1
    obtain ⟨fX, hfX_mem, hfX_le⟩ :=
      hFmin_comp.exists_isMinOn hFmin_face.2.1 (continuous_apply x).continuousOn
    let F' : Set (LocAlg k J → ℝ) := { f ∈ Fmin | f x = fX x }
    have hF'_face : IsClosedFace F' := by
      refine ⟨fun _ h => hFmin_face.1 h.1, ⟨fX, hfX_mem, rfl⟩,
        hFmin_face.2.2.1.inter (isClosed_eq (continuous_apply x) continuous_const), ?_⟩
      intro f₁ hf₁ f₂ hf₂ t ht0 ht1 hcomb
      have h12 := hFmin_face.2.2.2 f₁ hf₁ f₂ hf₂ t ht0 ht1 hcomb.1
      have h1 : fX x ≤ f₁ x := hfX_le h12.1
      have h2 : fX x ≤ f₂ x := hfX_le h12.2
      have heq : t * f₁ x + (1 - t) * f₂ x = fX x := hcomb.2
      exact ⟨⟨h12.1, by nlinarith⟩, ⟨h12.2, by nlinarith⟩⟩
    have hF'_sub : F' ⊆ Fmin := fun _ h => h.1
    have hF'_eq : F' = Fmin := hFmin_min.eq_of_subset ⟨hF'_face, hF'_sub.trans hFmin_sub⟩ hF'_sub
    have hg' : g ∈ F' := hF'_eq.symm ▸ hg
    have hℓ' : ℓ ∈ F' := hF'_eq.symm ▸ hℓ_mem
    exact hx (hg'.2.trans hℓ'.2.symm)
  have hℓ_ext : ∀ f₁ ∈ StateSet, ∀ f₂ ∈ StateSet, ∀ t : ℝ, 0 < t → t < 1 →
      (∀ x, ℓ x = t * f₁ x + (1 - t) * f₂ x) → f₁ = ℓ ∧ f₂ = ℓ := by
    intro f₁ hf₁ f₂ hf₂ t ht0 ht1 hcomb
    have hmem : (fun x => t * f₁ x + (1 - t) * f₂ x) ∈ Fmin := by
      have : (fun x => t * f₁ x + (1 - t) * f₂ x) = ℓ := funext fun x => (hcomb x).symm
      rw [this]; exact hℓ_mem
    have h12 := hFmin_face.2.2.2 f₁ hf₁ f₂ hf₂ t ht0 ht1 hmem
    exact ⟨hFmin_sing f₁ h12.1, hFmin_sing f₂ h12.2⟩
  -- Extremality ⇒ Multiplicativity `ℓ (ofTQ s * h) = ℓ (ofTQ s) * ℓ h` (ETG lines 1049–1054)!
  have hℓ_mul : ∀ (s : TQ k J) (h : LocAlg k J), ℓ (ofTQ s * h) = ℓ (ofTQ s) * ℓ h := by
    intro s h
    by_cases hs : s = 0
    · subst hs; rw [ofTQ_zero, zero_mul, StateSet.map_zero hℓ_state, zero_mul]
    · have h1s : (1 + s : TQ k J) ≠ 0 := tq_add_ne_zero_left tq_one_ne_zero
      let u : LocAlg k J := ofTQ s * invTQ (1 + s) h1s
      let v : LocAlg k J := invTQ (1 + s) h1s
      have huv : u + v = 1 := by
        dsimp only [u, v]
        have : ofTQ s * invTQ (1 + s) h1s + invTQ (1 + s) h1s =
            ofTQ (1 + s) * invTQ (1 + s) h1s := by rw [ofTQ_add, ofTQ_one]; ring
        rw [this, ofTQ_mul_invTQ]
      have hu_inP : ∀ x, inP x → inP (u * x) := fun x hx => by
        dsimp only [u]; rw [mul_assoc]; exact inP_mul_ofTQ (inP_mul_invTQ h1s hx)
      have hv_inP : ∀ x, inP x → inP (v * x) := fun x hx => inP_mul_invTQ h1s hx
      -- Lower-bound `ℓ u > 0` and `ℓ v > 0` using `1 ≤ s ≤ r`!
      obtain ⟨r, hr⟩ := tq_exists_nat_ge s
      have hr1_ne : (r + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero r
      have h1s_le : (1 + s : TQ k J) ≤ ((r + 1 : ℕ) : TQ k J) := by
        rw [Nat.cast_succ, add_comm]; exact tq_add_le_add hr (le_refl 1)
      have hv_lb : inP (v - invTQ ((r + 1 : ℕ) : TQ k J) (tq_natCast_ne_zero hr1_ne)) := by
        have heq : v - invTQ ((r + 1 : ℕ) : TQ k J) (tq_natCast_ne_zero hr1_ne) =
            invTQ (1 + s) h1s * (invTQ ((r + 1 : ℕ) : TQ k J) (tq_natCast_ne_zero hr1_ne) *
              (ofTQ ((r + 1 : ℕ) : TQ k J) - ofTQ (1 + s))) := by
          dsimp only [v]
          have hA := ofTQ_mul_invTQ (1 + s) h1s
          have hB := ofTQ_mul_invTQ ((r + 1 : ℕ) : TQ k J) (tq_natCast_ne_zero hr1_ne)
          calc
            invTQ (1 + s) h1s - invTQ ((r + 1 : ℕ) : TQ k J) _
              = invTQ (1 + s) h1s * (ofTQ ((r + 1 : ℕ) : TQ k J) * invTQ ((r + 1 : ℕ) : TQ k J) _) -
                (ofTQ (1 + s) * invTQ (1 + s) h1s) * invTQ ((r + 1 : ℕ) : TQ k J) _ := by
                rw [hA, hB, mul_one, one_mul]
            _ = invTQ (1 + s) h1s * (invTQ ((r + 1 : ℕ) : TQ k J) _ *
                  (ofTQ ((r + 1 : ℕ) : TQ k J) - ofTQ (1 + s))) := by ring
        rw [heq]
        exact inP_mul_invTQ _ (inP_mul_invTQ _ (inP_ofTQ_sub h1s_le))
      have hu_ge_v : inP (u - v) := by
        have heq : u - v = v * (ofTQ s - ofTQ 1) := by dsimp only [u, v]; rw [ofTQ_one]; ring
        rw [heq]; exact inP_mul_invTQ h1s (inP_ofTQ_sub (tq_one_le_of_ne_zero hs))
      have hinv_val : ℓ (invTQ ((r + 1 : ℕ) : TQ k J) (tq_natCast_ne_zero hr1_ne)) = 1 / ((r + 1 : ℕ) : ℝ) := by
        have hq : invTQ ((r + 1 : ℕ) : TQ k J) (tq_natCast_ne_zero hr1_ne) =
            ((r + 1 : ℕ) : ℚ)⁻¹ • (1 : LocAlg k J) := by
          rw [rat_smul_def, mul_one]
          have h1 : (((r + 1 : ℕ) : ℚ)⁻¹ : ℚ).num = 1 := by
            rw [Rat.inv_natCast_num_of_pos (Nat.succ_pos r)]
          have h2 : (((r + 1 : ℕ) : ℚ)⁻¹ : ℚ).den = r + 1 := by
            rw [Rat.inv_natCast_den_of_pos (Nat.succ_pos r)]
          change invTQ ((r + 1 : ℕ) : TQ k J) _ =
            ((((r + 1 : ℕ) : ℚ)⁻¹ : ℚ).num : LocAlg k J) *
              invTQ ((((r + 1 : ℕ) : ℚ)⁻¹ : ℚ).den : TQ k J) _
          simp only [h1, h2, Int.cast_one, one_mul]
        rw [hq, hℓ_state.2.2.1, hℓ_state.1, mul_one, Rat.cast_inv, Rat.cast_natCast, one_div]
      have hℓv_pos : 0 < ℓ v := by
        have h1 := hℓ_state.2.2.2 _ hv_lb
        rw [StateSet.map_sub hℓ_state, hinv_val] at h1
        have hpos : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hℓu_pos : 0 < ℓ u := by
        have h1 := hℓ_state.2.2.2 _ hu_ge_v
        rw [StateSet.map_sub hℓ_state] at h1
        linarith
      have hℓuv : ℓ u + ℓ v = 1 := by rw [← hℓ_state.2.1, huv, hℓ_state.1]
      have hℓu_lt1 : ℓ u < 1 := by linarith
      let f₁ : LocAlg k J → ℝ := fun x => ℓ (u * x) / ℓ u
      let f₂ : LocAlg k J → ℝ := fun x => ℓ (v * x) / ℓ v
      have hf₁_state : f₁ ∈ StateSet :=
        ⟨by simp [f₁, ne_of_gt hℓu_pos],
         fun x y => by simp only [f₁, mul_add, hℓ_state.2.1, add_div],
         fun q x => by
           simp only [f₁]
           have hsm : u * (q • x) = q • (u * x) := by rw [Algebra.mul_smul_comm]
           rw [hsm, hℓ_state.2.2.1, mul_div_assoc],
         fun x hx => div_nonneg (hℓ_state.2.2.2 _ (hu_inP x hx)) (le_of_lt hℓu_pos)⟩
      have hf₂_state : f₂ ∈ StateSet :=
        ⟨by simp [f₂, ne_of_gt hℓv_pos],
         fun x y => by simp only [f₂, mul_add, hℓ_state.2.1, add_div],
         fun q x => by
           simp only [f₂]
           have hsm : v * (q • x) = q • (v * x) := by rw [Algebra.mul_smul_comm]
           rw [hsm, hℓ_state.2.2.1, mul_div_assoc],
         fun x hx => div_nonneg (hℓ_state.2.2.2 _ (hv_inP x hx)) (le_of_lt hℓv_pos)⟩
      have hcomb : ∀ x, ℓ x = ℓ u * f₁ x + (1 - ℓ u) * f₂ x := by
        intro x
        have h1u : 1 - ℓ u = ℓ v := by linarith
        rw [h1u]; dsimp only [f₁, f₂]
        rw [mul_div_cancel₀ _ (ne_of_gt hℓu_pos), mul_div_cancel₀ _ (ne_of_gt hℓv_pos),
            ← hℓ_state.2.1, ← add_mul, huv, one_mul]
      rcases hℓ_ext f₁ hf₁_state f₂ hf₂_state (ℓ u) hℓu_pos hℓu_lt1 hcomb with ⟨hf1_eq, hf2_eq⟩
      have hmul_u : ∀ x, ℓ (u * x) = ℓ u * ℓ x := fun x => by
        have := congrFun hf1_eq x; dsimp only [f₁] at this
        exact (div_eq_iff (ne_of_gt hℓu_pos)).mp this |>.trans (mul_comm _ _)
      have hmul_v : ∀ x, ℓ (v * x) = ℓ v * ℓ x := fun x => by
        have := congrFun hf2_eq x; dsimp only [f₂] at this
        exact (div_eq_iff (ne_of_gt hℓv_pos)).mp this |>.trans (mul_comm _ _)
      have hvs : v * ofTQ s = u := by dsimp only [u, v]; ring
      have hlhs : ℓ (u * h) = ℓ v * ℓ (ofTQ s * h) := by
        rw [← hvs, mul_assoc, hmul_v]
      have hrhs : ℓ (u * h) = ℓ v * (ℓ (ofTQ s) * ℓ h) := by
        rw [hmul_u, ← hvs, hmul_v, mul_assoc]
      exact mul_left_cancel₀ (ne_of_gt hℓv_pos) (hlhs.symm.trans hrhs)
  -- Package `X ↦ ℓ (ofTQ (toTQ X))` as a genuine `SpectralPoint k J`!
  let F : SpectralPoint k J :=
    { toFun := fun X => ℓ (ofTQ (toTQ X))
      nonneg := fun X => by
        have h := hℓ_state.2.2.2 (ofTQ (toTQ X) - ofTQ 0) (inP_ofTQ_sub (tq_zero_le _))
        rwa [ofTQ_zero, sub_zero] at h
      map_zero := by rw [toTQ_zero, ofTQ_zero, StateSet.map_zero hℓ_state]
      map_one := by rw [toTQ_one, ofTQ_one, hℓ_state.1]
      mono := fun {X Y} hXY => by
        have h := hℓ_state.2.2.2 (ofTQ (toTQ Y) - ofTQ (toTQ X)) (inP_ofTQ_sub hXY)
        rw [StateSet.map_sub hℓ_state] at h; linarith
      map_mul := fun X Y => by rw [toTQ_mul, ofTQ_mul, hℓ_mul]
      map_add := fun X Y => by rw [toTQ_add, ofTQ_add, hℓ_state.2.1] }
  exact ⟨F, ℓ, hℓ_state, fun _ => rfl, hℓ_mul, hℓ_z₀⟩

/-- Compact subset of multiplicative states `SpecSet ⊆ StateSet` (in bijection with `SpectralPoint k J`). -/
def SpecSet : Set (LocAlg k J → ℝ) :=
  { f ∈ StateSet | ∀ (s : TQ k J) (x : LocAlg k J), f (ofTQ s * x) = f (ofTQ s) * f x }

theorem isClosed_specSet : IsClosed (SpecSet (k := k) (J := J)) := by
  have hEq : SpecSet (k := k) (J := J) =
      StateSet ∩ (⋂ s : TQ k J, ⋂ x : LocAlg k J, { f | f (ofTQ s * x) = f (ofTQ s) * f x }) := by
    ext f; simp [SpecSet, Set.mem_iInter]
  rw [hEq]
  exact isClosed_stateSet.inter
    (isClosed_iInter fun s => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply (ofTQ s * x))
        ((continuous_apply (ofTQ s)).mul (continuous_apply x)))

theorem isCompact_specSet : IsCompact (SpecSet (k := k) (J := J)) :=
  isCompact_stateSet.of_isClosed_subset isClosed_specSet fun _ h => h.1

/-- Convert any `f ∈ SpecSet` into a concrete `SpectralPoint k J`. -/
def SpecSet.toSpectralPoint {f : LocAlg k J → ℝ} (hf : f ∈ SpecSet) : SpectralPoint k J where
  toFun X := f (ofTQ (toTQ X))
  nonneg X := by
    have h := hf.1.2.2.2 (ofTQ (toTQ X) - ofTQ 0) (inP_ofTQ_sub (tq_zero_le _))
    rwa [ofTQ_zero, sub_zero] at h
  map_zero := by rw [toTQ_zero, ofTQ_zero, StateSet.map_zero hf.1]
  map_one := by rw [toTQ_one, ofTQ_one, hf.1.1]
  mono {X Y} hXY := by
    have h := hf.1.2.2.2 (ofTQ (toTQ Y) - ofTQ (toTQ X)) (inP_ofTQ_sub hXY)
    rw [StateSet.map_sub hf.1] at h; linarith
  map_mul X Y := by rw [toTQ_mul, ofTQ_mul, hf.2]
  map_add X Y := by rw [toTQ_add, ofTQ_add, hf.1.2.1]

/-- Embed any `SpectralPoint k J` canonically into `SpecSet` via `(a - b) / s ↦ (F a - F b) / F s`. -/
noncomputable def _root_.HyperbolicTensorSpectrum.SpectralPoint.toSpecSet (F : SpectralPoint k J) : LocAlg k J → ℝ :=
  Quotient.lift (fun r => (F.onTQ r.a - F.onTQ r.b) / F.onTQ r.s) fun x y h => by
    rcases h with ⟨t, ht, w, heq⟩
    have hF := congrArg F.onTQ heq
    simp only [F.onTQ_add, F.onTQ_mul] at hF
    have ht_pos : 0 < F.onTQ t := lt_of_lt_of_le zero_lt_one (F.onTQ_one_le ht)
    have hx_pos : 0 < F.onTQ x.s := lt_of_lt_of_le zero_lt_one (F.onTQ_one_le x.hs)
    have hy_pos : 0 < F.onTQ y.s := lt_of_lt_of_le zero_lt_one (F.onTQ_one_le y.hs)
    have hcross : F.onTQ y.s * (F.onTQ x.a - F.onTQ x.b) = F.onTQ x.s * (F.onTQ y.a - F.onTQ y.b) := by
      have : F.onTQ t * (F.onTQ y.s * (F.onTQ x.a - F.onTQ x.b)) =
          F.onTQ t * (F.onTQ x.s * (F.onTQ y.a - F.onTQ y.b)) := by linarith
      exact mul_left_cancel₀ (ne_of_gt ht_pos) this
    rw [div_eq_div_iff (ne_of_gt hx_pos) (ne_of_gt hy_pos)]
    linarith

theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.toSpecSet_ofTQ (F : SpectralPoint k J) (x : TQ k J) :
    F.toSpecSet (ofTQ x) = F.onTQ x := by
  change (F.onTQ x - F.onTQ 0) / F.onTQ 1 = F.onTQ x
  rw [F.onTQ_zero, F.onTQ_one, sub_zero, div_one]

theorem _root_.HyperbolicTensorSpectrum.SpectralPoint.toSpecSet_mem (F : SpectralPoint k J) :
    F.toSpecSet ∈ SpecSet := by
  have hpos : ∀ s : TQ k J, s ≠ 0 → 0 < F.onTQ s := fun s hs =>
    lt_of_lt_of_le zero_lt_one (F.onTQ_one_le hs)
  have h1 : F.toSpecSet 1 = 1 := by
    change (F.onTQ 1 - F.onTQ 0) / F.onTQ 1 = 1
    rw [F.onTQ_one, F.onTQ_zero]; norm_num
  have hadd : ∀ x y : LocAlg k J, F.toSpecSet (x + y) = F.toSpecSet x + F.toSpecSet y := by
    intro x y
    induction x using Quotient.ind with | _ rx =>
    induction y using Quotient.ind with | _ ry =>
    change (F.onTQ (ry.s * rx.a + rx.s * ry.a) - F.onTQ (ry.s * rx.b + rx.s * ry.b)) /
        F.onTQ (rx.s * ry.s) =
      (F.onTQ rx.a - F.onTQ rx.b) / F.onTQ rx.s + (F.onTQ ry.a - F.onTQ ry.b) / F.onTQ ry.s
    simp only [F.onTQ_add, F.onTQ_mul]
    have hx : F.onTQ rx.s ≠ 0 := ne_of_gt (hpos rx.s rx.hs)
    have hy : F.onTQ ry.s ≠ 0 := ne_of_gt (hpos ry.s ry.hs)
    field_simp [hx, hy]; ring
  have hmul : ∀ x y : LocAlg k J, F.toSpecSet (x * y) = F.toSpecSet x * F.toSpecSet y := by
    intro x y
    induction x using Quotient.ind with | _ rx =>
    induction y using Quotient.ind with | _ ry =>
    change (F.onTQ (rx.a * ry.a + rx.b * ry.b) - F.onTQ (rx.a * ry.b + rx.b * ry.a)) /
        F.onTQ (rx.s * ry.s) =
      ((F.onTQ rx.a - F.onTQ rx.b) / F.onTQ rx.s) * ((F.onTQ ry.a - F.onTQ ry.b) / F.onTQ ry.s)
    simp only [F.onTQ_add, F.onTQ_mul]
    have hx : F.onTQ rx.s ≠ 0 := ne_of_gt (hpos rx.s rx.hs)
    have hy : F.onTQ ry.s ≠ 0 := ne_of_gt (hpos ry.s ry.hs)
    field_simp [hx, hy]; ring
  have hnat : ∀ n : ℕ, F.toSpecSet (n : LocAlg k J) = (n : ℝ) := by
    intro n; induction n with
    | zero =>
      change (F.onTQ 0 - F.onTQ 0) / F.onTQ 1 = 0
      rw [F.onTQ_zero, F.onTQ_one]; norm_num
    | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, hadd, ih, h1]
  have hint : ∀ z : ℤ, F.toSpecSet (z : LocAlg k J) = (z : ℝ) := by
    intro z; cases z with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have h0 : F.toSpecSet 0 = 0 := by simpa using hnat 0
      have hsum : F.toSpecSet (-(n + 1 : ℕ) : LocAlg k J) + F.toSpecSet ((n + 1 : ℕ) : LocAlg k J) = 0 := by
        rw [← hadd, neg_add_cancel, h0]
      rw [hnat] at hsum
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at hsum ⊢
      linarith
  have hsmul : ∀ (q : ℚ) (x : LocAlg k J), F.toSpecSet (q • x) = (q : ℝ) * F.toSpecSet x := by
    intro q x
    rw [rat_smul_def, hmul]
    congr 1
    show F.toSpecSet ((q.num : LocAlg k J) * invTQ (q.den : TQ k J) (tq_natCast_ne_zero q.den_nz)) = (q : ℝ)
    rw [hmul, hint]
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    have hinv_eq : F.toSpecSet (invTQ (q.den : TQ k J) (tq_natCast_ne_zero q.den_nz)) = (q.den : ℝ)⁻¹ := by
      have hm := hmul (q.den : LocAlg k J) (invTQ (q.den : TQ k J) (tq_natCast_ne_zero q.den_nz))
      rw [← ofTQ_natCast, ofTQ_mul_invTQ, h1, ofTQ_natCast, hnat] at hm
      exact eq_inv_of_mul_eq_one_right hm.symm
    rw [hinv_eq, ← div_eq_mul_inv]
    simpa using congrArg (Rat.cast (K := ℝ)) (Rat.num_div_den q)
  have hP : ∀ x : LocAlg k J, inP x → 0 ≤ F.toSpecSet x := by
    intro x hx
    induction x using Quotient.ind with | _ r =>
    rcases hx with ⟨t, ht, w, hle⟩
    have hmono := F.onTQ_mono hle
    simp only [F.onTQ_add, F.onTQ_mul] at hmono
    have ht_pos : 0 < F.onTQ t := hpos t ht
    have hs_pos : 0 < F.onTQ r.s := hpos r.s r.hs
    have hba : F.onTQ r.b ≤ F.onTQ r.a := by nlinarith
    exact div_nonneg (sub_nonneg.mpr hba) (le_of_lt hs_pos)
  exact ⟨⟨h1, hadd, hsmul, hP⟩, fun s x => by rw [hmul]⟩

end StateSeparation

/-! ### 4. Strassen's Strict Spectral Comparison (ETG Lemma 2.2) -/

section StrictComparison

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- Helper: concrete tensor power `X^⊗m` via `tensorProdIdx (fun _ : Fin m => X)`. -/
noncomputable def tensorPow (X : SiteTensor k J) (m : ℕ) : SiteTensor k J :=
  tensorProdIdx (fun _ : Fin m => X)

theorem toTQ_tensorPow (X : SiteTensor k J) (m : ℕ) :
    toTQ (tensorPow X m) = (toTQ X) ^ m := by
  unfold tensorPow
  rw [toTQ_tensorProdIdx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **STRASSEN'S STRICT SPECTRAL COMPARISON LEMMA (ETG Lemma 2.2, ZERO CUSTOM AXIOMS)**:
Suppose `2 ≤ |J|` and `X, Y : SiteTensor k J` are nonzero tensors such that `F X < F Y` for EVERY
`F : SpectralPoint k J`. Then there exists a fixed integer `K ≥ 1` such that for EVERY `m ≥ 1`:
$$X^{\otimes m} \;\le_t\; \bigoplus_{i : \mathrm{Fin}\ K} Y^{\otimes m}.$$ -/
theorem strict_spectral_comparison (hJ : 2 ≤ Fintype.card J)
    {X Y : SiteTensor k J} (hX : ¬ X.IsZero) (hY : ¬ Y.IsZero)
    (hlt : ∀ F : SpectralPoint k J, F X < F Y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
      tensorPow X m ≤ₜ directSumIdx (fun _ : Fin K => tensorPow Y m) := by
  classical
  -- Step 1: Compactness of `SpecSet` yields an integer `b ≥ 1` with `b * F Y > (b + 1) * F X` for all `F`.
  have hex_cut : ∃ a b : J, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  rcases hex_cut with ⟨a₀, b₀, hab₀⟩
  let cut0 : J → Bool := fun j => decide (j = a₀)
  let F₀ : SpectralPoint k J :=
    flatteningSpectralPoint cut0 ⟨a₀, by simp [cut0]⟩ ⟨b₀, by simp [cut0, hab₀.symm]⟩
  have hSpec_ne : (SpecSet (k := k) (J := J)).Nonempty := ⟨F₀.toSpecSet, F₀.toSpecSet_mem⟩
  let xL : LocAlg k J := ofTQ (toTQ X)
  let yL : LocAlg k J := ofTQ (toTQ Y)
  have hcont_diff : Continuous (fun f : LocAlg k J → ℝ => f yL - f xL) :=
    (continuous_apply yL).sub (continuous_apply xL)
  obtain ⟨fMin, hfMin_mem, hfMin_le⟩ :=
    isCompact_specSet.exists_isMinOn hSpec_ne hcont_diff.continuousOn
  let δ : ℝ := fMin yL - fMin xL
  have hδ_pos : 0 < δ := by
    have hlt0 := hlt (SpecSet.toSpectralPoint hfMin_mem)
    dsimp only [SpecSet.toSpectralPoint] at hlt0
    dsimp only [δ, xL, yL]; linarith
  let M : ℝ := (locBound xL : ℝ)
  obtain ⟨b, hb⟩ := exists_nat_gt (M / δ + 1)
  have hb_ineq : ∀ F : SpectralPoint k J, ((b + 1 : ℕ) : ℝ) * F X < (b : ℝ) * F Y := by
    intro F
    have hmem : F.toSpecSet ∈ SpecSet := F.toSpecSet_mem
    have hdiff : δ ≤ F Y - F X := by
      have h1 : fMin yL - fMin xL ≤ F.toSpecSet yL - F.toSpecSet xL := hfMin_le hmem
      dsimp only [δ, xL, yL] at h1 ⊢
      rw [F.toSpecSet_ofTQ, F.toSpecSet_ofTQ, F.onTQ_mk, F.onTQ_mk] at h1
      exact h1
    have hFX_le : F X ≤ M := by
      have h1 := (StateSet.mem_Icc_bound hmem.1 xL).2
      simpa [xL, F.toSpecSet_ofTQ, F.onTQ_mk, M] using h1
    have hMb : M < (b : ℝ) * δ := by
      have h1 : M / δ < (b : ℝ) := by linarith
      exact (div_lt_iff₀ hδ_pos).mp h1
    push_cast; nlinarith
  -- Step 2: Therefore `z₀ = b * Y - (b + 1) * X` MUST belong to the positive cone `inP`!
  let xQ : TQ k J := toTQ X
  let yQ : TQ k J := toTQ Y
  let z₀ : LocAlg k J := ofTQ ((b : TQ k J) * yQ) - ofTQ (((b + 1 : ℕ) : TQ k J) * xQ)
  have hz₀_inP : inP z₀ := by
    by_contra hnot
    obtain ⟨F, ℓ, hℓ_state, hℓ_F, _, hℓ_z₀⟩ := exists_spectralPoint_nonpos_of_not_inP hJ hnot
    have hnat_ℓ : ∀ (n : ℕ) (T : SiteTensor k J), ℓ (ofTQ ((n : TQ k J) * toTQ T)) = (n : ℝ) * F T := by
      intro n T
      induction n with
      | zero => simp [ofTQ_zero, StateSet.map_zero hℓ_state]
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ofTQ_add, hℓ_state.2.1, ih, hℓ_F T, Nat.cast_succ]
        ring
    have heval : ℓ z₀ = (b : ℝ) * F Y - ((b + 1 : ℕ) : ℝ) * F X := by
      dsimp only [z₀, xQ, yQ]
      rw [StateSet.map_sub hℓ_state, hnat_ℓ b Y, hnat_ℓ (b + 1) X]
    have hgt := hb_ineq F
    linarith
  -- Step 3: Clear denominators & trade `q` times (ETG lines 1056–1063)!
  have hz₀_eq : z₀ = mkLoc ((b : TQ k J) * yQ) (((b + 1 : ℕ) : TQ k J) * xQ) 1 tq_one_ne_zero :=
    Quotient.sound ⟨1, tq_one_ne_zero, 0, by ring⟩
  rw [hz₀_eq, inP_mkLoc] at hz₀_inP
  rcases hz₀_inP with ⟨c, hc_ne, w, hcw⟩
  have hyQ_ne : yQ ≠ 0 := fun h => hY (toTQ_eq_zero_iff.mp h)
  have hcy_ne : c * yQ ≠ 0 := tq_mul_ne_zero hc_ne hyQ_ne
  obtain ⟨q0, hq0⟩ := tq_exists_nat_ge w
  let q : ℕ := q0 + 1
  have hq_ne : q ≠ 0 := Nat.succ_ne_zero q0
  have hw_le : w ≤ (q : TQ k J) * (c * yQ) := by
    calc
      w ≤ (q0 : TQ k J) := hq0
      _ ≤ (q : TQ k J) := tq_natCast_le_natCast (Nat.le_succ q0)
      _ = (q : TQ k J) * 1 := (mul_one _).symm
      _ ≤ (q : TQ k J) * (c * yQ) := tq_mul_le_mul (le_refl _) (tq_one_le_of_ne_zero hcy_ne)
  -- Induction on `t ≤ q`: `(q - t) * (b * c * yQ) + t * ((b + 1) * c * xQ) + w ≤ q * (b * c * yQ) + w`!
  have htrade : ∀ t : ℕ, t ≤ q →
      ((q - t : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
        (t : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)) + w ≤
      (q : TQ k J) * ((b : TQ k J) * (c * yQ)) + w := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ht_le : t ≤ q := Nat.le_of_succ_le ht
      have hsub : q - t = (q - (t + 1)) + 1 := by omega
      have hstep :
          ((q - (t + 1) : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
            ((t + 1 : ℕ) : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)) + w ≤
          ((q - t : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
            (t : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)) + w := by
        have hcw' : ((b + 1 : ℕ) : TQ k J) * (c * xQ) + w ≤ (b : TQ k J) * (c * yQ) + w := by
          have e1 : c * (((b + 1 : ℕ) : TQ k J) * xQ) + w = ((b + 1 : ℕ) : TQ k J) * (c * xQ) + w := by ring
          have e2 : c * ((b : TQ k J) * yQ) + w = (b : TQ k J) * (c * yQ) + w := by ring
          rwa [e1, e2] at hcw
        have hadd := tq_add_le_add
          (le_refl (((q - (t + 1) : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
                    (t : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)))) hcw'
        calc
          ((q - (t + 1) : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
              ((t + 1 : ℕ) : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)) + w
            = (((q - (t + 1) : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
                (t : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ))) +
              (((b + 1 : ℕ) : TQ k J) * (c * xQ) + w) := by
              rw [Nat.cast_succ]; ring
          _ ≤ (((q - (t + 1) : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
                (t : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ))) +
              ((b : TQ k J) * (c * yQ) + w) := hadd
          _ = ((q - t : ℕ) : TQ k J) * ((b : TQ k J) * (c * yQ)) +
              (t : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)) + w := by
              rw [hsub]; push_cast; ring
      exact le_trans hstep (ih ht_le)
  -- At `t = q`: `c' * xQ ≤ c' * yQ` where `c' = q * (b + 1) * c ≠ 0`!
  let c' : TQ k J := (q : TQ k J) * (((b + 1 : ℕ) : TQ k J) * c)
  have hc'_ne : c' ≠ 0 :=
    tq_mul_ne_zero (tq_natCast_ne_zero hq_ne)
      (tq_mul_ne_zero (tq_natCast_ne_zero (Nat.succ_ne_zero b)) hc_ne)
  have hc'_xy : c' * xQ ≤ c' * yQ := by
    have hq_trade := htrade q (le_refl q)
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add] at hq_trade
    calc
      c' * xQ = (q : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)) := by dsimp only [c']; ring
      _ ≤ (q : TQ k J) * (((b + 1 : ℕ) : TQ k J) * (c * xQ)) + w := tq_le_add_right _ _
      _ ≤ (q : TQ k J) * ((b : TQ k J) * (c * yQ)) + w := hq_trade
      _ ≤ (q : TQ k J) * ((b : TQ k J) * (c * yQ)) + (q : TQ k J) * (c * yQ) :=
          tq_add_le_add (le_refl _) hw_le
      _ = c' * yQ := by dsimp only [c']; push_cast; ring
  -- Reusing `c'` by induction on `m` gives `c' * xQ^m ≤ c' * yQ^m` for ALL `m`!
  have hc'_pow : ∀ m : ℕ, c' * xQ ^ m ≤ c' * yQ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        c' * xQ ^ (m + 1) = (c' * xQ ^ m) * xQ := by rw [pow_succ]; ring
        _ ≤ (c' * yQ ^ m) * xQ := tq_mul_le_mul ih (le_refl xQ)
        _ = yQ ^ m * (c' * xQ) := by ring
        _ ≤ yQ ^ m * (c' * yQ) := tq_mul_le_mul (le_refl _) hc'_xy
        _ = c' * yQ ^ (m + 1) := by rw [pow_succ]; ring
  -- Pick `K ≥ 1` with `c' ≤ K`: then `xQ^m ≤ c' * xQ^m ≤ c' * yQ^m ≤ K * yQ^m`!
  obtain ⟨K0, hK0⟩ := tq_exists_nat_ge c'
  let K : ℕ := K0 + 1
  have hK_ge : c' ≤ (K : TQ k J) := le_trans hK0 (tq_natCast_le_natCast (Nat.le_succ K0))
  refine ⟨K, Nat.succ_pos K0, fun m _ => ?_⟩
  rw [← toTQ_le_iff, toTQ_directSumIdx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, toTQ_tensorPow, toTQ_tensorPow]
  calc
    xQ ^ m = 1 * xQ ^ m := (one_mul _).symm
    _ ≤ c' * xQ ^ m := tq_mul_le_mul (tq_one_le_of_ne_zero hc'_ne) (le_refl _)
    _ ≤ c' * yQ ^ m := hc'_pow m
    _ ≤ (K : TQ k J) * yQ ^ m := tq_mul_le_mul hK_ge (le_refl _)

end StrictComparison

/-! ### 5. Strassen Monomial Extension Theorem (ETG Thm. 3.1 lines 1184–1205) -/

section MonomialExtension

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]

/-- Helper: every `MonomialSpec J` evaluates to a nonzero `SiteTensor k J`. -/
theorem monomialSpec_toTensor_not_isZero (k : Type*) [Field k] (M : MonomialSpec J) :
    ¬ (M.toTensor k).IsZero := by
  intro hz
  let z0 : Assign M.q := fun α => ⟨0, M.hq α⟩
  let idx0 : ∀ j : J, Fin ((M.toTensor k).dims j) := fun j => leafEquiv M.S M.q j (leafProj z0 j)
  have h1 : (M.toTensor k).coeff idx0 = 1 := by
    simp only [MonomialSpec.toTensor, monomialTensor]
    rw [Finset.sum_eq_single z0]
    · rw [if_pos (fun _ => rfl)]
    · intro z _ hne
      rw [if_neg]; intro h; apply hne; funext α
      have hne_S : (M.S α).Nonempty := Finset.card_pos.mp (by have := M.hcard α; omega)
      rcases hne_S with ⟨j, hj⟩
      have hj' := (leafEquiv M.S M.q j).injective (h j)
      exact congrFun hj' ⟨α, hj⟩
    · intro h; exact absurd (Finset.mem_univ z0) h
  exact one_ne_zero (h1.symm.trans (hz idx0))

/-- **STRASSEN MONOMIAL EXTENSION THEOREM (ETG Thm. 3.1 lines 1184–1205, ZERO CUSTOM AXIOMS)**:
Let `2 ≤ |J|` and let `val : MonomialSpec J → ℝ` be ANY positive multiplicative functional on
shared-index monomials normalized by `val (Δ_univ(m)) = m` and monotone under finite direct sums:
$$\bigoplus_{i : \mathrm{Fin}\ p} M_i \;\le_t\; \bigoplus_{j : \mathrm{Fin}\ s} N_j
  \;\Longrightarrow\; \sum_{i} \mathrm{val}(M_i) \;\le\; \sum_{j} \mathrm{val}(N_j).$$
Then there exists a genuine `SpectralPoint k J` attaining
$$F(M.\mathrm{toTensor}\ k) = \mathrm{val}(M) \quad \forall M : \mathrm{MonomialSpec}\ J!$$ -/
theorem strassen_monomial_extension (hJ : 2 ≤ Fintype.card J)
    (val : MonomialSpec J → ℝ)
    (hval_pos : ∀ M : MonomialSpec J, 0 < val M)
    (hval_mul : ∀ M N : MonomialSpec J, val (M.mul N) = val M * val N)
    (hval_prodIdx : ∀ {ι : Type} [Fintype ι] (Ms : ι → MonomialSpec J),
      val (MonomialSpec.prodIdx Ms) = ∏ i : ι, val (Ms i))
    (hval_ghzUniv : ∀ {m : ℕ} (hm : 0 < m),
      val (MonomialSpec.ghz Finset.univ hJ m hm) = (m : ℝ))
    (hval_sum_mono : ∀ {p s : ℕ} (Ms : Fin p → MonomialSpec J) (Ns : Fin s → MonomialSpec J),
      directSumIdx (fun i => (Ms i).toTensor k) ≤ₜ directSumIdx (fun j => (Ns j).toTensor k) →
      ∑ i : Fin p, val (Ms i) ≤ ∑ j : Fin s, val (Ns j)) :
    ∃ F : SpectralPoint k J, ∀ M : MonomialSpec J, F (M.toTensor k) = val M := by
  classical
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  by_contra hno
  push Not at hno
  -- Step 1: Compactness of `SpecSet` gives finitely many `G_0, ..., G_{s-1}` and `δ > 0` such that
  -- every `F : SpectralPoint k J` violates `F(G_i) / val(G_i)` by at least `1 + δ` for some `i`!
  let U : MonomialSpec J × ℕ → Set (LocAlg k J → ℝ) := fun p =>
    let x := ofTQ (toTQ (p.1.toTensor k))
    let r : ℝ := 1 + 1 / ((p.2 + 1 : ℕ) : ℝ)
    { f | r * val p.1 < f x ∨ r * f x < val p.1 }
  have hU_open : ∀ p, IsOpen (U p) := fun p =>
    (isOpen_lt continuous_const (continuous_apply _)).union
      (isOpen_lt (continuous_const.mul (continuous_apply _)) continuous_const)
  have hcover : SpecSet (k := k) (J := J) ⊆ ⋃ p : MonomialSpec J × ℕ, U p := by
    intro f hf
    let F : SpectralPoint k J := SpecSet.toSpectralPoint hf
    obtain ⟨M, hM_ne⟩ := hno F
    have hvalM_pos : 0 < val M := hval_pos M
    have hFM_pos : 0 < F (M.toTensor k) := F.pos_of_not_isZero (monomialSpec_toTensor_not_isZero k M)
    rw [Set.mem_iUnion]
    rcases lt_or_gt_of_ne hM_ne with hlt | hgt
    · -- `F M < val M`: pick `n` with `(1 + 1/(n+1)) * F M < val M`!
      have hgap : 0 < val M - F (M.toTensor k) := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (F (M.toTensor k) / (val M - F (M.toTensor k)))
      refine ⟨(M, n), Or.inr ?_⟩
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hgt_n : F (M.toTensor k) / (val M - F (M.toTensor k)) < ((n + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hmul := (div_lt_iff₀ hgap).mp hgt_n
      have hdiv : F (M.toTensor k) / ((n + 1 : ℕ) : ℝ) < val M - F (M.toTensor k) :=
        (div_lt_iff₀ hn1_pos).mpr (by linarith)
      show (1 + 1 / ((n + 1 : ℕ) : ℝ)) * F (M.toTensor k) < val M
      linarith [show (1 + 1 / ((n + 1 : ℕ) : ℝ)) * F (M.toTensor k) =
        F (M.toTensor k) + F (M.toTensor k) / ((n + 1 : ℕ) : ℝ) by ring]
    · -- `val M < F M`: pick `n` with `(1 + 1/(n+1)) * val M < F M`!
      have hgap : 0 < F (M.toTensor k) - val M := sub_pos.mpr hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (val M / (F (M.toTensor k) - val M))
      refine ⟨(M, n), Or.inl ?_⟩
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hgt_n : val M / (F (M.toTensor k) - val M) < ((n + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hmul := (div_lt_iff₀ hgap).mp hgt_n
      have hdiv : val M / ((n + 1 : ℕ) : ℝ) < F (M.toTensor k) - val M :=
        (div_lt_iff₀ hn1_pos).mpr (by linarith)
      show (1 + 1 / ((n + 1 : ℕ) : ℝ)) * val M < F (M.toTensor k)
      linarith [show (1 + 1 / ((n + 1 : ℕ) : ℝ)) * val M =
        val M + val M / ((n + 1 : ℕ) : ℝ) by ring]
  obtain ⟨finCov, hfinCov⟩ := isCompact_specSet.elim_finite_subcover U hU_open hcover
  -- `finCov` must be nonempty because `flatteningSpectralPoint ∈ SpecSet`!
  have hex_cut : ∃ a b : J, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  rcases hex_cut with ⟨a₀, b₀, hab₀⟩
  let cut0 : J → Bool := fun j => decide (j = a₀)
  let F₀ : SpectralPoint k J :=
    flatteningSpectralPoint cut0 ⟨a₀, by simp [cut0]⟩ ⟨b₀, by simp [cut0, hab₀.symm]⟩
  have hfinCov_ne : finCov.Nonempty := by
    have hmem := hfinCov F₀.toSpecSet_mem
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  let s : ℕ := finCov.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hfinCov_ne
  let eCov : Fin s ≃ finCov := (Fintype.equivFinOfCardEq (Fintype.card_coe finCov)).symm
  let G : Fin s → MonomialSpec J := fun i => (eCov i).1.1
  let nMax : ℕ := finCov.sup Prod.snd
  let δ : ℝ := 1 / ((nMax + 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hviol : ∀ F : SpectralPoint k J, ∃ i : Fin s,
      (1 + δ) * val (G i) < F ((G i).toTensor k) ∨
      (1 + δ) * F ((G i).toTensor k) < val (G i) := by
    intro F
    have hmem := hfinCov F.toSpecSet_mem
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨p, hp, hUp⟩
    let i : Fin s := eCov.symm ⟨p, hp⟩
    have hGi : G i = p.1 := by simp [G, i]
    have hle_n : p.2 ≤ nMax := Finset.le_sup (f := Prod.snd) hp
    have hδ_le : δ ≤ 1 / ((p.2 + 1 : ℕ) : ℝ) := by
      dsimp only [δ]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle_n)
    have hF_eq : F.toSpecSet (ofTQ (toTQ (p.1.toTensor k))) = F (p.1.toTensor k) := by
      rw [F.toSpecSet_ofTQ, F.onTQ_mk]
    refine ⟨i, ?_⟩
    rw [hGi]
    rcases hUp with h1 | h2
    · left; rw [hF_eq] at h1
      have hpos := hval_pos p.1; nlinarith
    · right; rw [hF_eq] at h2
      have hpos := F.pos_of_not_isZero (monomialSpec_toTensor_not_isZero k p.1); nlinarith
  -- Step 2: Choose exponent `e ≥ 1` with `(1 + δ)^e > 8 * s`!
  -- By Bernoulli: `(1 + δ)^e ≥ 1 + e * δ`, so `e > 8 * s / δ` works immediately!
  obtain ⟨e0, he0⟩ := exists_nat_gt ((8 * (s : ℝ)) / δ)
  let e : ℕ := e0 + 1
  have he_pow : 8 * (s : ℝ) < (1 + δ) ^ e := by
    have hbern : 1 + (e : ℝ) * δ ≤ (1 + δ) ^ e := one_add_mul_le_pow (by linarith) e
    have he_gt : (8 * (s : ℝ)) / δ < (e : ℝ) := by
      have : (e : ℝ) = (e0 : ℝ) + 1 := by exact_mod_cast rfl
      linarith
    have hmul := (div_lt_iff₀ hδ_pos).mp he_gt
    linarith
  -- Step 3: Build `M = ∏_i G_i^e` and the `2s` variants `variant (i, b)` (`b = true` ⇒ `2e`, `b = false` ⇒ `0`)!
  let Gpow (i : Fin s) (t : ℕ) : MonomialSpec J := MonomialSpec.prodIdx (fun _ : Fin t => G i)
  have hval_Gpow : ∀ i t, val (Gpow i t) = (val (G i)) ^ t := fun i t => by
    dsimp only [Gpow]; rw [hval_prodIdx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hF_Gpow : ∀ (F : SpectralPoint k J) i t, F ((Gpow i t).toTensor k) = (F ((G i).toTensor k)) ^ t := by
    intro F i t
    dsimp only [Gpow]
    rw [F.map_equiv (MonomialSpec.toTensor_prodIdx_equiv k _)]
    have h1 : toTQ (tensorProdIdx (fun _ : Fin t => (G i).toTensor k)) =
        (toTQ ((G i).toTensor k)) ^ t := toTQ_tensorPow _ t
    have h2 : F (tensorProdIdx (fun _ : Fin t => (G i).toTensor k)) =
        F.onTQ ((toTQ ((G i).toTensor k)) ^ t) := by rw [← h1]; rfl
    rw [h2]
    clear h1 h2
    induction t with
    | zero => rw [pow_zero, pow_zero, F.onTQ_one]
    | succ t ih => rw [pow_succ, pow_succ, F.onTQ_mul, ih, F.onTQ_mk]
  let M : MonomialSpec J := MonomialSpec.prodIdx (fun i : Fin s => Gpow i e)
  let variant : Fin s × Bool → MonomialSpec J := fun ⟨i₀, up⟩ =>
    MonomialSpec.prodIdx fun i : Fin s =>
      if i = i₀ then (if up then Gpow i (2 * e) else Gpow i 0) else Gpow i e
  have hval_M : val M = ∏ i : Fin s, (val (G i)) ^ e := by
    dsimp only [M]; rw [hval_prodIdx]; refine Finset.prod_congr rfl fun i _ => hval_Gpow i e
  have hF_M : ∀ F : SpectralPoint k J, F (M.toTensor k) = ∏ i : Fin s, (F ((G i).toTensor k)) ^ e := by
    intro F; dsimp only [M]
    rw [F.map_equiv (MonomialSpec.toTensor_prodIdx_equiv k _)]
    have hprod_F : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → SiteTensor k J),
        F (tensorProdIdx f) = ∏ i : ι, F (f i) := by
      intro ι _ _ f
      let φ : TQ k J →+* ℝ :=
        { toFun := F.onTQ, map_one' := F.onTQ_one, map_mul' := F.onTQ_mul,
          map_zero' := F.onTQ_zero, map_add' := F.onTQ_add }
      have h1 := toTQ_tensorProdIdx f
      have h2 : F (tensorProdIdx f) = φ (∏ i : ι, toTQ (f i)) := by rw [← h1]; rfl
      rw [h2, map_prod φ]
      rfl
    rw [hprod_F]
    refine Finset.prod_congr rfl fun i _ => hF_Gpow F i e
  have hF_prodIdx : ∀ (F : SpectralPoint k J) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → MonomialSpec J),
      F ((MonomialSpec.prodIdx f).toTensor k) = ∏ i : ι, F ((f i).toTensor k) := by
    intro F ι _ _ f
    rw [F.map_equiv (MonomialSpec.toTensor_prodIdx_equiv k _)]
    let φ : TQ k J →+* ℝ :=
      { toFun := F.onTQ, map_one' := F.onTQ_one, map_mul' := F.onTQ_mul,
        map_zero' := F.onTQ_zero, map_add' := F.onTQ_add }
    have h1 := toTQ_tensorProdIdx (fun i => (f i).toTensor k)
    have h2 : F (tensorProdIdx (fun i => (f i).toTensor k)) = φ (∏ i : ι, toTQ ((f i).toTensor k)) := by
      rw [← h1]; rfl
    rw [h2, map_prod φ]
    rfl
  -- Ratios for `variant (i₀, true)` and `variant (i₀, false)`!
  have hval_var_true : ∀ i₀ : Fin s, val (variant (i₀, true)) = val M * (val (G i₀)) ^ e := by
    intro i₀
    dsimp only [variant]
    rw [hval_prodIdx, hval_M]
    have h1 : ∀ i : Fin s,
        val (if i = i₀ then Gpow i (2 * e) else Gpow i e) =
        (val (G i)) ^ e * (if i = i₀ then (val (G i)) ^ e else 1) := by
      intro i; by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hval_Gpow, two_mul, pow_add]
      · simp only [hi, ↓reduceIte, hval_Gpow, mul_one]
    simp only [↓reduceIte]
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  have hF_var_true : ∀ (F : SpectralPoint k J) (i₀ : Fin s),
      F ((variant (i₀, true)).toTensor k) = F (M.toTensor k) * (F ((G i₀).toTensor k)) ^ e := by
    intro F i₀
    dsimp only [variant]
    rw [hF_prodIdx, hF_M]
    have h1 : ∀ i : Fin s,
        F ((if i = i₀ then Gpow i (2 * e) else Gpow i e).toTensor k) =
        (F ((G i).toTensor k)) ^ e * (if i = i₀ then (F ((G i).toTensor k)) ^ e else 1) := by
      intro i; by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hF_Gpow, two_mul, pow_add]
      · simp only [hi, ↓reduceIte, hF_Gpow, mul_one]
    simp only [↓reduceIte]
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  have hval_var_false : ∀ i₀ : Fin s, val (variant (i₀, false)) * (val (G i₀)) ^ e = val M := by
    intro i₀
    dsimp only [variant]
    rw [hval_prodIdx, hval_M]
    have h1 : ∀ i : Fin s,
        val (if i = i₀ then Gpow i 0 else Gpow i e) * (if i = i₀ then (val (G i)) ^ e else 1) =
        (val (G i)) ^ e := by
      intro i; by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hval_Gpow, pow_zero, one_mul]
      · simp only [hi, ↓reduceIte, hval_Gpow, mul_one]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (∏ i : Fin s, val (if i = i₀ then Gpow i 0 else Gpow i e)) * (val (G i₀)) ^ e =
        ∏ i : Fin s, (val (if i = i₀ then Gpow i 0 else Gpow i e) * (if i = i₀ then (val (G i)) ^ e else 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
    rw [hmul]
    exact Finset.prod_congr rfl fun i _ => h1 i
  have hF_var_false : ∀ (F : SpectralPoint k J) (i₀ : Fin s),
      F ((variant (i₀, false)).toTensor k) * (F ((G i₀).toTensor k)) ^ e = F (M.toTensor k) := by
    intro F i₀
    dsimp only [variant]
    rw [hF_prodIdx, hF_M]
    have h1 : ∀ i : Fin s,
        F ((if i = i₀ then Gpow i 0 else Gpow i e).toTensor k) *
          (if i = i₀ then (F ((G i).toTensor k)) ^ e else 1) =
        (F ((G i).toTensor k)) ^ e := by
      intro i; by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hF_Gpow, pow_zero, one_mul]
      · simp only [hi, ↓reduceIte, hF_Gpow, mul_one]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (∏ i : Fin s, F ((if i = i₀ then Gpow i 0 else Gpow i e).toTensor k)) * (F ((G i₀).toTensor k)) ^ e =
        ∏ i : Fin s, (F ((if i = i₀ then Gpow i 0 else Gpow i e).toTensor k) *
          (if i = i₀ then (F ((G i).toTensor k)) ^ e else 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
    rw [hmul]
    exact Finset.prod_congr rfl fun i _ => h1 i
  -- Step 4: Choose positive integers `L` and `c j` with `1/(8s) < c_j val(variant j) / (L val M) < 1/(4s)`!
  let r : Fin s × Bool → ℝ := fun j => val M / val (variant j)
  have hr_pos : ∀ j, 0 < r j := fun j => div_pos (hval_pos M) (hval_pos (variant j))
  obtain ⟨L0, hL0⟩ := exists_nat_gt (8 * (s : ℝ) * (∑ j : Fin s × Bool, (r j)⁻¹) + 1)
  let L : ℕ := L0 + 1
  have hL_pos : 0 < L := Nat.succ_pos L0
  have hL_large : ∀ j : Fin s × Bool, 1 < (L : ℝ) * r j / (8 * (s : ℝ)) := by
    intro j
    have hsR : (0 : ℝ) < 8 * (s : ℝ) := by positivity
    rw [one_lt_div hsR]
    have hle_sum : (r j)⁻¹ ≤ ∑ j' : Fin s × Bool, (r j')⁻¹ :=
      Finset.single_le_sum (fun j' _ => inv_nonneg.mpr (le_of_lt (hr_pos j'))) (Finset.mem_univ j)
    have hL_gt : 8 * (s : ℝ) * (r j)⁻¹ < (L : ℝ) := by
      have h1 : (L : ℝ) = (L0 : ℝ) + 1 := by exact_mod_cast rfl
      have h2 : 8 * (s : ℝ) * (r j)⁻¹ ≤ 8 * (s : ℝ) * ∑ j', (r j')⁻¹ :=
        mul_le_mul_of_nonneg_left hle_sum (le_of_lt hsR)
      linarith
    have hmul := mul_lt_mul_of_pos_right hL_gt (hr_pos j)
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt (hr_pos j)), mul_one] at hmul
  let c : Fin s × Bool → ℕ := fun j => Nat.floor ((L : ℝ) * r j / (8 * (s : ℝ))) + 1
  have hc_bounds : ∀ j : Fin s × Bool,
      (L : ℝ) * val M / (8 * (s : ℝ)) < (c j : ℝ) * val (variant j) ∧
      (c j : ℝ) * val (variant j) < (L : ℝ) * val M / (4 * (s : ℝ)) := by
    intro j
    have hx_gt1 := hL_large j
    have hfl_gt : (L : ℝ) * r j / (8 * (s : ℝ)) < (c j : ℝ) := by
      dsimp only [c]; push_cast; exact Nat.lt_floor_add_one _
    have hfl_lt : (c j : ℝ) < (L : ℝ) * r j / (4 * (s : ℝ)) := by
      have hle : (Nat.floor ((L : ℝ) * r j / (8 * (s : ℝ))) : ℝ) ≤ (L : ℝ) * r j / (8 * (s : ℝ)) :=
        Nat.floor_le (by linarith)
      have hc_cast : (c j : ℝ) = (Nat.floor ((L : ℝ) * r j / (8 * (s : ℝ))) : ℝ) + 1 := by
        dsimp only [c]; push_cast; rfl
      have h2x : (L : ℝ) * r j / (4 * (s : ℝ)) = 2 * ((L : ℝ) * r j / (8 * (s : ℝ))) := by ring
      linarith
    have hv_pos := hval_pos (variant j)
    have hr_mul : r j * val (variant j) = val M := div_mul_cancel₀ _ (ne_of_gt hv_pos)
    constructor
    · have h1 := mul_lt_mul_of_pos_right hfl_gt hv_pos
      have h2 : (L : ℝ) * r j / (8 * (s : ℝ)) * val (variant j) = (L : ℝ) * val M / (8 * (s : ℝ)) := by
        rw [div_mul_eq_mul_div, mul_assoc, hr_mul]
      linarith
    · have h1 := mul_lt_mul_of_pos_right hfl_lt hv_pos
      have h2 : (L : ℝ) * r j / (4 * (s : ℝ)) * val (variant j) = (L : ℝ) * val M / (4 * (s : ℝ)) := by
        rw [div_mul_eq_mul_div, mul_assoc, hr_mul]
      linarith
  -- Step 5: Set `X = L • M` and `Y = ⨁_{j} c_j • variant j`, prove `∀ F, F X < F Y`!
  let X : SiteTensor k J := directSumIdx (fun _ : Fin L => M.toTensor k)
  let YIdx := Σ j : Fin s × Bool, Fin (c j)
  let Y : SiteTensor k J := directSumIdx (fun p : YIdx => (variant p.1).toTensor k)
  have hX_F : ∀ F : SpectralPoint k J, F X = (L : ℝ) * F (M.toTensor k) := by
    intro F
    have h1 := toTQ_directSumIdx (fun _ : Fin L => M.toTensor k)
    have h2 : F X = F.onTQ (∑ _i : Fin L, toTQ (M.toTensor k)) := by rw [← h1]; rfl
    rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.onTQ_mul, F.onTQ_mk]
    have hnat : ∀ n : ℕ, F.onTQ (n : TQ k J) = (n : ℝ) := by
      intro n; induction n with
      | zero => exact F.onTQ_zero
      | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, F.onTQ_add, ih, F.onTQ_one]
    rw [hnat]
  have hY_F : ∀ F : SpectralPoint k J, F Y = ∑ j : Fin s × Bool, (c j : ℝ) * F ((variant j).toTensor k) := by
    intro F
    have h1 := toTQ_directSumIdx (fun p : YIdx => (variant p.1).toTensor k)
    have h2 : F Y = F.onTQ (∑ p : YIdx, toTQ ((variant p.1).toTensor k)) := by rw [← h1]; rfl
    rw [h2]
    have hsum_F : ∀ {ι : Type} [Fintype ι] (g : ι → TQ k J), F.onTQ (∑ i : ι, g i) = ∑ i : ι, F.onTQ (g i) := by
      intro ι _ g
      let φ : TQ k J →+* ℝ :=
        { toFun := F.onTQ, map_one' := F.onTQ_one, map_mul' := F.onTQ_mul,
          map_zero' := F.onTQ_zero, map_add' := F.onTQ_add }
      exact map_sum φ g Finset.univ
    rw [hsum_F, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [F.onTQ_mk]
  have hX_lt_Y : ∀ F : SpectralPoint k J, F X < F Y := by
    intro F
    obtain ⟨i₀, hi₀⟩ := hviol F
    have hFM_pos : 0 < F (M.toTensor k) := F.pos_of_not_isZero (monomialSpec_toTensor_not_isZero k M)
    have hFGi_pos : 0 < F ((G i₀).toTensor k) := F.pos_of_not_isZero (monomialSpec_toTensor_not_isZero k (G i₀))
    have hvalGi_pos : 0 < val (G i₀) := hval_pos (G i₀)
    have hvalM_pos : 0 < val M := hval_pos M
    have hL_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hs_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hex_j : ∃ j : Fin s × Bool, (L : ℝ) * F (M.toTensor k) < (c j : ℝ) * F ((variant j).toTensor k) := by
      rcases hi₀ with hup | hdn
      · refine ⟨(i₀, true), ?_⟩
        have hpow : (1 + δ) ^ e * (val (G i₀)) ^ e < (F ((G i₀).toTensor k)) ^ e := by
          rw [← mul_pow]; exact pow_lt_pow_left₀ hup (by positivity) (Nat.succ_ne_zero e0)
        have h8s : 8 * (s : ℝ) * (val (G i₀)) ^ e < (F ((G i₀).toTensor k)) ^ e :=
          lt_trans (mul_lt_mul_of_pos_right he_pow (pow_pos hvalGi_pos e)) hpow
        have hcb := (hc_bounds (i₀, true)).1
        rw [hval_var_true i₀] at hcb
        -- `c * val M * (val Gi)^e > L * val M / (8s)` ⇒ `c * (val Gi)^e > L / (8s)`!
        have hcb' : (L : ℝ) < (c (i₀, true) : ℝ) * (8 * (s : ℝ) * (val (G i₀)) ^ e) := by
          have h1 : (L : ℝ) * val M < (c (i₀, true) : ℝ) * (val M * (val (G i₀)) ^ e) * (8 * (s : ℝ)) :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (s : ℝ))).mp hcb
          nlinarith
        rw [hF_var_true F i₀]
        have hc_pos : (0 : ℝ) < (c (i₀, true) : ℝ) := by dsimp only [c]; positivity
        have hmul1 : (L : ℝ) < (c (i₀, true) : ℝ) * (F ((G i₀).toTensor k)) ^ e :=
          lt_trans hcb' (mul_lt_mul_of_pos_left h8s hc_pos)
        nlinarith
      · refine ⟨(i₀, false), ?_⟩
        have hpow : (1 + δ) ^ e * (F ((G i₀).toTensor k)) ^ e < (val (G i₀)) ^ e := by
          rw [← mul_pow]; exact pow_lt_pow_left₀ hdn (by positivity) (Nat.succ_ne_zero e0)
        have h8s : 8 * (s : ℝ) * (F ((G i₀).toTensor k)) ^ e < (val (G i₀)) ^ e :=
          lt_trans (mul_lt_mul_of_pos_right he_pow (pow_pos hFGi_pos e)) hpow
        have hcb := (hc_bounds (i₀, false)).1
        have hvf := hval_var_false i₀
        have hFf := hF_var_false F i₀
        -- From `c * val(var) > L * val M / (8s)` and `val M = val(var) * (val Gi)^e`:
        -- `c > L * (val Gi)^e / (8s) > L * (F Gi)^e`, multiply by `F(var)`: `c * F(var) > L * F(M)`!
        have hv_pos := hval_pos (variant (i₀, false))
        have hc_gt : (L : ℝ) * (val (G i₀)) ^ e < (c (i₀, false) : ℝ) * (8 * (s : ℝ)) := by
          have h1 : (L : ℝ) * (val (variant (i₀, false)) * (val (G i₀)) ^ e) <
              (c (i₀, false) : ℝ) * val (variant (i₀, false)) * (8 * (s : ℝ)) := by
            rw [hvf]; exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (s : ℝ))).mp hcb
          nlinarith
        have hc_gt2 : (L : ℝ) * (F ((G i₀).toTensor k)) ^ e < (c (i₀, false) : ℝ) := by
          have h1 : (L : ℝ) * (8 * (s : ℝ) * (F ((G i₀).toTensor k)) ^ e) < (L : ℝ) * (val (G i₀)) ^ e :=
            mul_lt_mul_of_pos_left h8s hL_real
          nlinarith
        have hFvar_pos : 0 < F ((variant (i₀, false)).toTensor k) :=
          F.pos_of_not_isZero (monomialSpec_toTensor_not_isZero k _)
        have hmul := mul_lt_mul_of_pos_right hc_gt2 hFvar_pos
        have hlhs : (L : ℝ) * (F ((G i₀).toTensor k)) ^ e * F ((variant (i₀, false)).toTensor k) =
            (L : ℝ) * F (M.toTensor k) := by
          rw [mul_assoc, mul_comm ((F ((G i₀).toTensor k)) ^ e), hFf]
        linarith
    rcases hex_j with ⟨j₀, hj₀⟩
    rw [hX_F F, hY_F F]
    calc
      (L : ℝ) * F (M.toTensor k) < (c j₀ : ℝ) * F ((variant j₀).toTensor k) := hj₀
      _ ≤ ∑ j : Fin s × Bool, (c j : ℝ) * F ((variant j).toTensor k) :=
        Finset.single_le_sum (f := fun j : Fin s × Bool => (c j : ℝ) * F ((variant j).toTensor k))
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (F.nonneg _)) (Finset.mem_univ j₀)
  -- Step 6: Apply `strict_spectral_comparison` (`X^m ≤ₜ K • Y^m` for all `m ≥ 1`), then `hval_sum_mono`!
  have hX_nz : ¬ X.IsZero := by
    intro hz
    have h0 := F₀.map_isZero hz
    rw [hX_F F₀] at h0
    have hpos : 0 < (L : ℝ) * F₀ (M.toTensor k) :=
      mul_pos (by exact_mod_cast hL_pos) (F₀.pos_of_not_isZero (monomialSpec_toTensor_not_isZero k M))
    linarith
  have hY_nz : ¬ Y.IsZero := by
    intro hz
    have h0 := F₀.map_isZero hz
    have h1 := hX_lt_Y F₀
    rw [h0] at h1
    linarith [F₀.nonneg X]
  obtain ⟨K, hK1, hK_pow⟩ := strict_spectral_comparison hJ hX_nz hY_nz hX_lt_Y
  -- Evaluate at `m = K + 1`!
  let m : ℕ := K + 1
  have hm1 : 1 ≤ m := Nat.succ_pos K
  have hres_m := hK_pow m hm1
  -- Rewrite LHS `tensorPow X m` as a single `MonomialSpec` `LHS_M`!
  let LM : MonomialSpec J := (MonomialSpec.ghz Finset.univ hJ L hL_pos).mul M
  let LHS_M : MonomialSpec J := MonomialSpec.prodIdx (fun _ : Fin m => LM)
  have hX_equiv_LM : X ≈ₜ LM.toTensor k :=
    MonomialSpec.directSumIdx_const_equiv_mul_ghz k hJ hL_pos M
  have hLHS_equiv : tensorPow X m ≈ₜ LHS_M.toTensor k := by
    have h1 : tensorPow X m ≈ₜ tensorProdIdx (fun _ : Fin m => LM.toTensor k) :=
      ⟨tensorProdIdx_restrict_mono (fun _ => hX_equiv_LM.1),
       tensorProdIdx_restrict_mono (fun _ => hX_equiv_LM.2)⟩
    exact equiv_trans h1 (equiv_symm (MonomialSpec.toTensor_prodIdx_equiv k _))
  -- Rewrite RHS `K • Y^m` as a finite `directSumIdx` of `MonomialSpec`s via `tensorPow_directSum_equiv_typeMonomials`!
  let sTotal : ℕ := Fintype.card YIdx
  let eY : Fin sTotal ≃ YIdx := (Fintype.equivFin YIdx).symm
  let Ns : Fin sTotal → MonomialSpec J := fun r => variant (eY r).1
  have hY_equiv : Y ≈ₜ directSumIdx (fun r : Fin sTotal => (Ns r).toTensor k) :=
    equiv_symm (directSumIdx_reindex_equiv eY (fun p : YIdx => (variant p.1).toTensor k))
  have hYm_equiv : tensorPow Y m ≈ₜ
      directSumIdx (fun d : RealType sTotal m => (typeMonomial hJ Ns d).toTensor k) := by
    have h1 : tensorPow Y m ≈ₜ tensorProdIdx (fun _ : Fin m => directSumIdx (fun r : Fin sTotal => (Ns r).toTensor k)) :=
      ⟨tensorProdIdx_restrict_mono (fun _ => hY_equiv.1),
       tensorProdIdx_restrict_mono (fun _ => hY_equiv.2)⟩
    exact equiv_trans h1 (tensorPow_directSum_equiv_typeMonomials k hJ (n := m) Ns)
  let KSpec : MonomialSpec J := MonomialSpec.ghz Finset.univ hJ K hK1
  let sRT : ℕ := Fintype.card (RealType sTotal m)
  let eRT : Fin sRT ≃ RealType sTotal m := (Fintype.equivFin (RealType sTotal m)).symm
  let RHS_Ms : Fin sRT → MonomialSpec J := fun t => KSpec.mul (typeMonomial hJ Ns (eRT t))
  have hRHS_equiv : directSumIdx (fun _ : Fin K => tensorPow Y m) ≈ₜ
      directSumIdx (fun t : Fin sRT => (RHS_Ms t).toTensor k) := by
    rw [← toTQ_eq_iff, toTQ_directSumIdx, toTQ_directSumIdx, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, toTQ_eq_iff.mpr hYm_equiv, toTQ_directSumIdx, Finset.mul_sum]
    have hre : ∑ d : RealType sTotal m, (K : TQ k J) * toTQ ((typeMonomial hJ Ns d).toTensor k) =
        ∑ t : Fin sRT, (K : TQ k J) * toTQ ((typeMonomial hJ Ns (eRT t)).toTensor k) :=
      (Fintype.sum_equiv eRT _ _ (fun _ => rfl)).symm
    rw [hre]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hK_mul : (K : TQ k J) * toTQ ((typeMonomial hJ Ns (eRT t)).toTensor k) =
        toTQ (directSumIdx (fun _ : Fin K => (typeMonomial hJ Ns (eRT t)).toTensor k)) := by
      rw [toTQ_directSumIdx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hK_mul]
    exact Quotient.sound (MonomialSpec.directSumIdx_const_equiv_mul_ghz k hJ hK1 (typeMonomial hJ Ns (eRT t)))
  -- Combine into a single `directSumIdx (Fin 1) ≤ₜ directSumIdx (Fin sRT)` restriction!
  have hfin1 : directSumIdx (fun _ : Fin 1 => LHS_M.toTensor k) ≈ₜ LHS_M.toTensor k := by
    rw [← toTQ_eq_iff, toTQ_directSumIdx]; simp
  have hfinal_res :
      directSumIdx (fun _ : Fin 1 => LHS_M.toTensor k) ≤ₜ
      directSumIdx (fun t : Fin sRT => (RHS_Ms t).toTensor k) :=
    restrict_trans hfin1.1
      (restrict_trans hLHS_equiv.2 (restrict_trans hres_m hRHS_equiv.1))
  -- Apply `hval_sum_mono`!
  have hineq := hval_sum_mono (fun _ : Fin 1 => LHS_M) RHS_Ms hfinal_res
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hineq
  -- Evaluate LHS: `val LHS_M = (L * val M)^m`!
  have hLHS_val : val LHS_M = ((L : ℝ) * val M) ^ m := by
    dsimp only [LHS_M, LM]
    rw [hval_prodIdx, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hval_mul, hval_ghzUniv hL_pos]
  -- Evaluate RHS: `∑ t, val (RHS_Ms t) = K * (∑ j, c j * val (variant j))^m`!
  have hRHS_val : ∑ t : Fin sRT, val (RHS_Ms t) =
      (K : ℝ) * (∑ j : Fin s × Bool, (c j : ℝ) * val (variant j)) ^ m := by
    have hre := Fintype.sum_equiv eRT (fun t : Fin sRT => val (RHS_Ms t))
      (fun d : RealType sTotal m => val (KSpec.mul (typeMonomial hJ Ns d))) (fun _ => rfl)
    rw [hre]
    have hterm : ∀ d : RealType sTotal m,
        val (KSpec.mul (typeMonomial hJ Ns d)) =
        (K : ℝ) * ((multCard d : ℝ) * ∏ t : Fin m, val (Ns (typeRep d t))) := by
      intro d
      rw [hval_mul, hval_ghzUniv hK1]
      unfold typeMonomial
      rw [hval_mul, hval_ghzUniv (multCard_pos d), hval_prodIdx]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hpow : ∑ d : RealType sTotal m, (multCard d : ℝ) * ∏ t : Fin m, val (Ns (typeRep d t)) =
        (∑ r : Fin sTotal, val (Ns r)) ^ m := by
      convert sum_realType_eq_pow (fun r : Fin sTotal => val (Ns r))
    rw [hpow]
    congr 2
    have hsumY : ∑ r : Fin sTotal, val (Ns r) = ∑ p : YIdx, val (variant p.1) :=
      Fintype.sum_equiv eY (fun r => val (Ns r)) (fun p => val (variant p.1)) (fun _ => rfl)
    rw [hsumY, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => by simp
  -- Yet `∑ j, c j * val (variant j) < (2 * s) * (L * val M / (4 * s)) = (L * val M) / 2`!
  have hsum_half : ∑ j : Fin s × Bool, (c j : ℝ) * val (variant j) < (L : ℝ) * val M / 2 := by
    have hne_idx : (Finset.univ : Finset (Fin s × Bool)).Nonempty := ⟨(⟨0, hs_pos⟩, true), Finset.mem_univ _⟩
    have hlt_sum : ∑ j : Fin s × Bool, (c j : ℝ) * val (variant j) <
        ∑ _j : Fin s × Bool, ((L : ℝ) * val M / (4 * (s : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty hne_idx fun j _ => (hc_bounds j).2
    have hcard : (Finset.univ : Finset (Fin s × Bool)).card = 2 * s := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlt_sum
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    have heq : ((2 * s : ℕ) : ℝ) * ((L : ℝ) * val M / (4 * (s : ℝ))) = (L : ℝ) * val M / 2 := by
      push_cast; field_simp [hs_ne]; ring
    linarith
  have hsum_nn : 0 ≤ ∑ j : Fin s × Bool, (c j : ℝ) * val (variant j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hval_pos _))
  have hLM_pos : 0 < (L : ℝ) * val M := mul_pos (by exact_mod_cast hL_pos) (hval_pos M)
  have hpow_lt : (∑ j : Fin s × Bool, (c j : ℝ) * val (variant j)) ^ m < ((L : ℝ) * val M / 2) ^ m :=
    pow_lt_pow_left₀ hsum_half hsum_nn (Nat.succ_ne_zero K)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hcomb : ((L : ℝ) * val M) ^ m < (K : ℝ) * (((L : ℝ) * val M) ^ m / (2 : ℝ) ^ m) := by
    rw [hLHS_val, hRHS_val] at hineq
    have hdiv : ((L : ℝ) * val M / 2) ^ m = ((L : ℝ) * val M) ^ m / (2 : ℝ) ^ m := div_pow _ _ _
    have hlt2 := mul_lt_mul_of_pos_left hpow_lt hK_pos
    rw [hdiv] at hlt2
    linarith
  have h2m_lt : (2 : ℝ) ^ m < (K : ℝ) := by
    have hpow_pos : 0 < ((L : ℝ) * val M) ^ m := pow_pos hLM_pos m
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1 : ((L : ℝ) * val M) ^ m * (2 : ℝ) ^ m < ((L : ℝ) * val M) ^ m * (K : ℝ) := by
      have h2 := (lt_div_iff₀ h2_pos).mp (by
        have heq : (K : ℝ) * (((L : ℝ) * val M) ^ m / (2 : ℝ) ^ m) =
            (((L : ℝ) * val M) ^ m * (K : ℝ)) / (2 : ℝ) ^ m := by ring
        rwa [heq] at hcomb)
      exact h2
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hpow_pos)
  -- Contradiction: `m = K + 1` satisfies `K < 2^(K + 1)`!
  have hnat_lt : K < 2 ^ m := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have hreal_lt : (K : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hnat_lt
  linarith

end MonomialExtension

end StrassenExtension

end HyperbolicTensorSpectrum
