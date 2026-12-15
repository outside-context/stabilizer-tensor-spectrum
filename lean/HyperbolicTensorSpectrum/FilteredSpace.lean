import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Finite $\mathbb{Z}$-Filtered Vector Spaces and the Two-Functional Tensor Separation Lemma

This module provides the sleek, characteristic-free linear-algebra engine powering our Lean
formalization of the **Laminar Small-Rank Obstruction Lemma** (Lemma 7.2):

1. `FilteredSpace k`: a finite-dimensional `k`-vector space `V` with a bounded monotone
   `ℤ`-filtration `F : ℤ → Submodule k V` (`F d = ⊥` for `d ≤ lo`, `F d = ⊤` for `d ≥ hi`).
2. `sum_finrank_grSlice`: telescoping dimension conservation
   $$\sum_{d \in (lo, hi]} \operatorname{finrank}_k(F(d) / F(d - 1)) = \operatorname{finrank}_k(V).$$
3. `quotientFiltered U K` & `card_badDegrees_le`: for ANY subspace `K ≤ U.V`, giving `U.V ⧸ K`
   the image filtration yields a finite set `badDegrees U K` of at most `finrank_k(K)` degrees
   outside which the quotient preserves survival at degree `d`:
   `v ∈ U.F d ∧ v ∉ U.F (d - 1) ∧ d ∉ badDegrees U K → K.mkQ v ∈ (U/K).F d ∧ K.mkQ v ∉ (U/K).F (d - 1)`.
4. `tensorFiltered U₁ U₂` & `tensorFiltered_sum_survives`: the **Two-Functional Tensor Separation
   Lemma** — over ANY field `k`, if a finite sum `∑_{β ∈ B} x_β ⊗ y_β` has total degree `d`
   and a witness `β₀ ∈ B` whose factors survive at degrees `(a₀, b₀)` with `a₀ + b₀ = d` while
   all other terms `β ≠ β₀` have `d₁(β) ≠ a₀`, then the sum survives at degree `d` in
   `tensorFiltered U₁ U₂` (proved in ~20 lines via a single product functional `φ₁ ⊗ φ₂`,
   needing zero graded bases or direct-sum isomorphisms!).
-/

open scoped BigOperators TensorProduct

namespace HyperbolicTensorSpectrum

/-- A finite-dimensional `k`-vector space equipped with a bounded monotone `ℤ`-filtration. -/
structure FilteredSpace (k : Type*) [Field k] where
  V : Type*
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finiteDim : FiniteDimensional k V]
  F : ℤ → Submodule k V
  mono : ∀ {a b : ℤ}, a ≤ b → F a ≤ F b
  lo : ℤ
  hi : ℤ
  lo_le_hi : lo ≤ hi
  bot_below : ∀ d ≤ lo, F d = ⊥
  top_above : ∀ d ≥ hi, F d = ⊤

attribute [instance] FilteredSpace.addCommGroup FilteredSpace.module FilteredSpace.finiteDim

namespace FilteredSpace

variable {k : Type*} [Field k]

/-- Degree-`d` associated graded slice `F(d) ⧸ (F(d-1) ∩ F(d))`. -/
abbrev grSlice (U : FilteredSpace k) (d : ℤ) : Type _ :=
  ↥(U.F d) ⧸ (U.F (d - 1)).comap (U.F d).subtype

theorem finrank_grSlice_add (U : FilteredSpace k) (d : ℤ) :
    Module.finrank k (U.grSlice d) + Module.finrank k (U.F (d - 1)) =
      Module.finrank k (U.F d) := by
  have hle : U.F (d - 1) ≤ U.F d := U.mono (by omega)
  have hq := Submodule.finrank_quotient_add_finrank ((U.F (d - 1)).comap (U.F d).subtype)
  have heq : ↥((U.F (d - 1)).comap (U.F d).subtype) ≃ₗ[k] ↥(U.F (d - 1)) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq heq] at hq
  exact hq

/-- Telescoping sum of graded slice dimensions over `(a, b]` equals `finrank F(b) - finrank F(a)`. -/
theorem sum_finrank_grSlice_Ioc (U : FilteredSpace k) {a b : ℤ} (hab : a ≤ b) :
    (∑ d ∈ Finset.Ioc a b, Module.finrank k (U.grSlice d)) + Module.finrank k (U.F a) =
      Module.finrank k (U.F b) := by
  obtain ⟨n, hn⟩ := Int.exists_add_of_le hab
  subst hn
  induction n with
  | zero =>
    have h0 : a + ((0 : ℕ) : ℤ) = a := by simp
    rw [h0]
    simp
  | succ n ih =>
    have hsub : (a + ((n + 1 : ℕ) : ℤ)) = (a + (n : ℤ)) + 1 := by push_cast; ring
    rw [hsub]
    have hIoc : Finset.Ioc a (a + (n : ℤ) + 1) =
        insert (a + (n : ℤ) + 1) (Finset.Ioc a (a + (n : ℤ))) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : a + (n : ℤ) + 1 ∉ Finset.Ioc a (a + (n : ℤ)) := by
      simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.sum_insert hnotmem]
    have hstep := U.finrank_grSlice_add (a + (n : ℤ) + 1)
    have hprev : Module.finrank k (U.F (a + (n : ℤ) + 1 - 1)) = Module.finrank k (U.F (a + (n : ℤ))) := by
      have heq : a + (n : ℤ) + 1 - 1 = a + (n : ℤ) := by ring
      rw [heq]
    have hih := ih (by omega)
    omega

/-- Total dimension conservation: `∑_{d ∈ (lo, hi]} finrank (grSlice U d) = finrank U.V`. -/
theorem sum_finrank_grSlice (U : FilteredSpace k) :
    ∑ d ∈ Finset.Ioc U.lo U.hi, Module.finrank k (U.grSlice d) = Module.finrank k U.V := by
  have h := U.sum_finrank_grSlice_Ioc U.lo_le_hi
  rw [U.bot_below U.lo le_rfl, U.top_above U.hi le_rfl, finrank_bot, finrank_top, add_zero] at h
  exact h

/-- Quotient of a filtered vector space by a subspace `K`, carrying the image filtration. -/
abbrev quotientFiltered (U : FilteredSpace k) (K : Submodule k U.V) : FilteredSpace k where
  V := U.V ⧸ K
  F d := (U.F d).map K.mkQ
  mono h := Submodule.map_mono (U.mono h)
  lo := U.lo
  hi := U.hi
  lo_le_hi := U.lo_le_hi
  bot_below d hd := by rw [U.bot_below d hd, Submodule.map_bot]
  top_above d hd := by
    rw [U.top_above d hd, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective K)]

/-- Induced degree-`d` graded surjection `grSlice U d →ₗ[k] grSlice (U ⧸ K) d`. -/
def grMkQ (U : FilteredSpace k) (K : Submodule k U.V) (d : ℤ) :
    U.grSlice d →ₗ[k] (U.quotientFiltered K).grSlice d :=
  Submodule.liftQ ((U.F (d - 1)).comap (U.F d).subtype)
    (((U.quotientFiltered K).F (d - 1)).comap ((U.quotientFiltered K).F d).subtype |>.mkQ.comp
      (K.mkQ.restrict (p := U.F d) (q := (U.F d).map K.mkQ) (fun x hx => Submodule.mem_map_of_mem hx)))
    (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.restrict_apply]
      exact Submodule.mem_map_of_mem (f := K.mkQ) hx)

theorem grMkQ_surjective (U : FilteredSpace k) (K : Submodule k U.V) (d : ℤ) :
    Function.Surjective (U.grMkQ K d) := by
  intro y
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  rcases Submodule.mem_map.mp hw with ⟨v, hv, hvw⟩
  refine ⟨Submodule.Quotient.mk ⟨v, hv⟩, ?_⟩
  have hmk : K.mkQ v ∈ (U.quotientFiltered K).F d := ⟨v, hv, rfl⟩
  change Submodule.Quotient.mk (⟨K.mkQ v, hmk⟩ : (U.quotientFiltered K).F d) =
    Submodule.Quotient.mk (⟨w, hw⟩ : (U.quotientFiltered K).F d)
  congr 1
  exact Subtype.ext hvw

/-- Sum of graded kernel dimensions equals `finrank K`! -/
theorem sum_finrank_ker_grMkQ (U : FilteredSpace k) (K : Submodule k U.V) :
    ∑ d ∈ Finset.Ioc U.lo U.hi, Module.finrank k (LinearMap.ker (U.grMkQ K d)) =
      Module.finrank k K := by
  have hpt : ∀ d ∈ Finset.Ioc U.lo U.hi,
      Module.finrank k (LinearMap.ker (U.grMkQ K d)) +
        Module.finrank k ((U.quotientFiltered K).grSlice d) =
      Module.finrank k (U.grSlice d) := by
    intro d _
    have hrn := LinearMap.finrank_range_add_finrank_ker (U.grMkQ K d)
    have hsurj : LinearMap.range (U.grMkQ K d) = ⊤ :=
      LinearMap.range_eq_top.mpr (U.grMkQ_surjective K d)
    rw [hsurj, finrank_top] at hrn
    omega
  have hsum :
      (∑ d ∈ Finset.Ioc U.lo U.hi, Module.finrank k (LinearMap.ker (U.grMkQ K d))) +
      (∑ d ∈ Finset.Ioc U.lo U.hi, Module.finrank k ((U.quotientFiltered K).grSlice d)) =
      ∑ d ∈ Finset.Ioc U.lo U.hi, Module.finrank k (U.grSlice d) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpt
  have h1 := U.sum_finrank_grSlice
  have h2 : ∑ d ∈ Finset.Ioc U.lo U.hi, Module.finrank k ((U.quotientFiltered K).grSlice d) =
      Module.finrank k (U.V ⧸ K) := (U.quotientFiltered K).sum_finrank_grSlice
  have hq := Submodule.finrank_quotient_add_finrank K
  omega

/-- The finite set of "bad" degrees in `(lo, hi]` where `grMkQ U K d` has nontrivial kernel. -/
noncomputable def badDegrees (U : FilteredSpace k) (K : Submodule k U.V) : Finset ℤ :=
  by
    classical
    exact (Finset.Ioc U.lo U.hi).filter (fun d => LinearMap.ker (U.grMkQ K d) ≠ ⊥)

/-- **Quotient Degree-Budget Bound**: At most `finrank_k K` degrees can lose injectivity under
quotienting by `K`! -/
theorem card_badDegrees_le (U : FilteredSpace k) (K : Submodule k U.V) :
    (U.badDegrees K).card ≤ Module.finrank k K := by
  classical
  rw [← U.sum_finrank_ker_grMkQ K]
  calc
    (U.badDegrees K).card
      = ∑ _d ∈ U.badDegrees K, 1 := by simp
    _ ≤ ∑ d ∈ U.badDegrees K, Module.finrank k (LinearMap.ker (U.grMkQ K d)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hne : LinearMap.ker (U.grMkQ K d) ≠ ⊥ := by
          unfold badDegrees at hd
          exact (Finset.mem_filter.mp hd).2
        have hpos : 0 < Module.finrank k (LinearMap.ker (U.grMkQ K d)) := by
          by_contra h0
          have hz : Module.finrank k (LinearMap.ker (U.grMkQ K d)) = 0 := by omega
          exact hne (Submodule.finrank_eq_zero.mp hz)
        omega
    _ ≤ ∑ d ∈ Finset.Ioc U.lo U.hi, Module.finrank k (LinearMap.ker (U.grMkQ K d)) := by
        refine Finset.sum_le_sum_of_subset ?_
        unfold badDegrees
        exact Finset.filter_subset _ _

/-- **Survival Under Quotient**: If `v ∈ U.F d \ U.F (d - 1)` and `d ∉ U.badDegrees K`,
then `K.mkQ v ∈ (U / K).F d \ (U / K).F (d - 1)`! -/
theorem quotient_survives_of_not_mem_badDegrees (U : FilteredSpace k) (K : Submodule k U.V)
    {d : ℤ} {v : U.V} (hmem : v ∈ U.F d) (hnmem : v ∉ U.F (d - 1))
    (hgood : d ∉ U.badDegrees K) :
    K.mkQ v ∈ (U.quotientFiltered K).F d ∧ K.mkQ v ∉ (U.quotientFiltered K).F (d - 1) := by
  constructor
  · exact Submodule.mem_map_of_mem hmem
  · intro hbad
    have hd_gt : U.lo < d := by
      by_contra hle; push Not at hle
      have hbot := U.bot_below d hle
      have hv0 : v = 0 := by rw [hbot] at hmem; exact (Submodule.mem_bot k).mp hmem
      exact hnmem (hv0 ▸ Submodule.zero_mem _)
    have hd_le : d ≤ U.hi := by
      by_contra hgt; push Not at hgt
      have htop := U.top_above (d - 1) (by omega)
      exact hnmem (htop ▸ Submodule.mem_top)
    have hIoc : d ∈ Finset.Ioc U.lo U.hi := Finset.mem_Ioc.mpr ⟨hd_gt, hd_le⟩
    have hker : LinearMap.ker (U.grMkQ K d) = ⊥ := by
      classical
      by_contra hne
      apply hgood
      unfold badDegrees
      exact Finset.mem_filter.mpr ⟨hIoc, hne⟩
    let x : U.grSlice d := Submodule.Quotient.mk ⟨v, hmem⟩
    have hx_ker : x ∈ LinearMap.ker (U.grMkQ K d) := by
      change (U.grMkQ K d) x = 0
      unfold x grMkQ
      rw [Submodule.liftQ_apply]
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.coe_subtype, LinearMap.restrict_apply]
      exact hbad
    rw [hker] at hx_ker
    have hx0 : x = 0 := (Submodule.mem_bot k).mp hx_ker
    have hprev : (⟨v, hmem⟩ : ↥(U.F d)) ∈ (U.F (d - 1)).comap (U.F d).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hx0
    exact hnmem hprev

/-! ### Tensor Product of Filtered Vector Spaces and the Two-Functional Separation Lemma -/

/-- Tensor product of two finite filtered vector spaces, carrying the tensor product filtration
`(F₁ ⊗ F₂)(d) = ⨆_{a + b ≤ d} image(F₁(a) ⊗ F₂(b) → V₁ ⊗ V₂)`. -/
abbrev tensorFiltered (U₁ U₂ : FilteredSpace k) : FilteredSpace k where
  V := U₁.V ⊗[k] U₂.V
  F d := ⨆ (a : ℤ) (b : ℤ) (_ : a + b ≤ d),
    LinearMap.range (TensorProduct.map (U₁.F a).subtype (U₂.F b).subtype)
  mono hab := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le (le_trans h hab) le_rfl))
  lo := U₁.lo + U₂.lo
  hi := U₁.hi + U₂.hi
  lo_le_hi := add_le_add U₁.lo_le_hi U₂.lo_le_hi
  bot_below d hd := by
    rw [eq_bot_iff]
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    rw [LinearMap.range_le_iff_comap, eq_top_iff]
    intro t _
    -- Since `a + b ≤ d ≤ U₁.lo + U₂.lo`, either `a ≤ U₁.lo` or `b ≤ U₂.lo`!
    have hor : a ≤ U₁.lo ∨ b ≤ U₂.lo := by omega
    simp only [Submodule.mem_comap, Submodule.mem_bot]
    rcases hor with ha | hb
    · have hbot : U₁.F a = ⊥ := U₁.bot_below a ha
      have h0 : (U₁.F a).subtype = 0 := by
        ext ⟨x, hx⟩; rw [hbot] at hx; exact (Submodule.mem_bot k).mp hx
      rw [h0, TensorProduct.map_zero_left]; rfl
    · have hbot : U₂.F b = ⊥ := U₂.bot_below b hb
      have h0 : (U₂.F b).subtype = 0 := by
        ext ⟨y, hy⟩; rw [hbot] at hy; exact (Submodule.mem_bot k).mp hy
      rw [h0, TensorProduct.map_zero_right]; rfl
  top_above d hd := by
    rw [eq_top_iff]
    refine le_iSup_of_le U₁.hi (le_iSup_of_le U₂.hi (le_iSup_of_le hd ?_))
    intro t _
    refine TensorProduct.induction_on t (Submodule.zero_mem _) (fun x y => ?_)
      (fun _ _ h1 h2 => Submodule.add_mem _ h1 h2)
    have hx : x ∈ U₁.F U₁.hi := by rw [U₁.top_above U₁.hi le_rfl]; trivial
    have hy : y ∈ U₂.F U₂.hi := by rw [U₂.top_above U₂.hi le_rfl]; trivial
    exact ⟨⟨x, hx⟩ ⊗ₜ[k] ⟨y, hy⟩, rfl⟩

theorem tmul_mem_tensorFiltered {U₁ U₂ : FilteredSpace k} {a b d : ℤ}
    (hab : a + b ≤ d) {x : U₁.V} {y : U₂.V} (hx : x ∈ U₁.F a) (hy : y ∈ U₂.F b) :
    x ⊗ₜ[k] y ∈ (tensorFiltered U₁ U₂).F d := by
  refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hab ?_))
  exact ⟨⟨x, hx⟩ ⊗ₜ[k] ⟨y, hy⟩, rfl⟩

/-- Elementary dual-functional existence over any field `k`:
if `x ∉ W`, there exists `φ : V →ₗ[k] k` vanishing on `W` with `φ x = 1`. -/
theorem exists_linearMap_vanishing_apply_one {V : Type*} [AddCommGroup V] [Module k V]
    (W : Submodule k V) {x : V} (hx : x ∉ W) :
    ∃ φ : V →ₗ[k] k, (∀ w ∈ W, φ w = 0) ∧ φ x = 1 := by
  have hne : (Submodule.Quotient.mk x : V ⧸ W) ≠ 0 := by
    intro h0; exact hx ((Submodule.Quotient.mk_eq_zero W).mp h0)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hne
  refine ⟨ψ.comp W.mkQ, fun w hw => ?_, hψ⟩
  simp [(Submodule.Quotient.mk_eq_zero W).mpr hw]

/-- **Two-Functional Tensor Separation Lemma**:
Given a finite sum `∑_{β ∈ B} x_β ⊗ y_β` in `U₁ ⊗ U₂` where every term has total degree
`d₁ β + d₂ β = d` (`x_β ∈ U₁.F (d₁ β)`, `y_β ∈ U₂.F (d₂ β)`), if there is a witness `β₀ ∈ B`
whose two factors survive at their degrees (`x_{β₀} ∉ U₁.F (d₁ β₀ - 1)`,
`y_{β₀} ∉ U₂.F (d₂ β₀ - 1)`) and all other terms `β ≠ β₀` have `d₁ β ≠ d₁ β₀`, then:
`∑_{β ∈ B} x_β ⊗ y_β ∈ (U₁ ⊗ U₂).F d` AND `∑_{β ∈ B} x_β ⊗ y_β ∉ (U₁ ⊗ U₂).F (d - 1)`! -/
theorem tensorFiltered_sum_survives {U₁ U₂ : FilteredSpace k} {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (d₁ d₂ : ι → ℤ) (d : ℤ)
    (x : ι → U₁.V) (y : ι → U₂.V)
    (hdeg : ∀ β ∈ B, d₁ β + d₂ β = d)
    (hmem₁ : ∀ β ∈ B, x β ∈ U₁.F (d₁ β))
    (hmem₂ : ∀ β ∈ B, y β ∈ U₂.F (d₂ β))
    {β₀ : ι} (hβ₀ : β₀ ∈ B)
    (hsurv₁ : x β₀ ∉ U₁.F (d₁ β₀ - 1))
    (hsurv₂ : y β₀ ∉ U₂.F (d₂ β₀ - 1))
    (huniq : ∀ β ∈ B, β ≠ β₀ → d₁ β ≠ d₁ β₀) :
    (∑ β ∈ B, x β ⊗ₜ[k] y β) ∈ (tensorFiltered U₁ U₂).F d ∧
    (∑ β ∈ B, x β ⊗ₜ[k] y β) ∉ (tensorFiltered U₁ U₂).F (d - 1) := by
  constructor
  · refine Submodule.sum_mem _ fun β hβ =>
      tmul_mem_tensorFiltered (le_of_eq (hdeg β hβ)) (hmem₁ β hβ) (hmem₂ β hβ)
  · obtain ⟨φ₁, hφ₁_zero, hφ₁_one⟩ := exists_linearMap_vanishing_apply_one (U₁.F (d₁ β₀ - 1)) hsurv₁
    obtain ⟨φ₂, hφ₂_zero, hφ₂_one⟩ := exists_linearMap_vanishing_apply_one (U₂.F (d₂ β₀ - 1)) hsurv₂
    let Φ : (U₁.V ⊗[k] U₂.V) →ₗ[k] k :=
      TensorProduct.lift (LinearMap.mk₂ k (fun u v => φ₁ u * φ₂ v)
        (fun u₁ u₂ v => by simp [add_mul])
        (fun c u v => by simp [mul_assoc])
        (fun u v₁ v₂ => by simp [mul_add])
        (fun c u v => by simp; ring))
    have hΦ_tmul : ∀ u v, Φ (u ⊗ₜ[k] v) = φ₁ u * φ₂ v := fun _ _ => rfl
    have hΦ_kill_prev : ∀ t ∈ (tensorFiltered U₁ U₂).F (d - 1), Φ t = 0 := by
      have hle : (tensorFiltered U₁ U₂).F (d - 1) ≤ LinearMap.ker Φ := by
        dsimp only [tensorFiltered]
        refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
        rw [LinearMap.range_le_iff_comap, eq_top_iff]
        intro t _
        refine TensorProduct.induction_on t (Submodule.zero_mem _) (fun u v => ?_)
          (fun _ _ h1 h2 => Submodule.add_mem _ h1 h2)
        simp only [Submodule.mem_comap, LinearMap.mem_ker, TensorProduct.map_tmul,
          Submodule.coe_subtype, hΦ_tmul]
        have hd0 := hdeg β₀ hβ₀
        have hor : a ≤ d₁ β₀ - 1 ∨ b ≤ d₂ β₀ - 1 := by omega
        rcases hor with ha | hb
        · rw [hφ₁_zero u.1 (U₁.mono ha u.2), zero_mul]
        · rw [hφ₂_zero v.1 (U₂.mono hb v.2), mul_zero]
      intro t ht
      exact hle ht
    have hΦ_sum : Φ (∑ β ∈ B, x β ⊗ₜ[k] y β) = 1 := by
      rw [map_sum, Finset.sum_eq_single β₀]
      · rw [hΦ_tmul, hφ₁_one, hφ₂_one, mul_one]
      · intro β hβ hne
        rw [hΦ_tmul]
        have hne1 := huniq β hβ hne
        have hd_eq : d₁ β + d₂ β = d₁ β₀ + d₂ β₀ := (hdeg β hβ).trans (hdeg β₀ hβ₀).symm
        have hor : d₁ β ≤ d₁ β₀ - 1 ∨ d₂ β ≤ d₂ β₀ - 1 := by omega
        rcases hor with h1 | h2
        · rw [hφ₁_zero (x β) (U₁.mono h1 (hmem₁ β hβ)), zero_mul]
        · rw [hφ₂_zero (y β) (U₂.mono h2 (hmem₂ β hβ)), mul_zero]
      · intro h; exact absurd hβ₀ h
    intro hmem_prev
    have h0 := hΦ_kill_prev _ hmem_prev
    rw [hΦ_sum] at h0
    exact one_ne_zero h0

/-- Canonical leaf filtered vector space on `ι → k` induced by an integer weight function
`ω : ι → ℤ` (basis vector `Pi.single i 1` has degree `ω i`). -/
noncomputable def basisFiltered {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → ℤ)
    (lo hi : ℤ) (hlo : ∀ i, lo < ω i) (hhi : ∀ i, ω i ≤ hi) (hle : lo ≤ hi) :
    FilteredSpace k where
  V := ι → k
  F d := Submodule.span k {v : ι → k | ∃ i : ι, ω i ≤ d ∧ v = Pi.single i 1}
  mono hab := Submodule.span_mono fun v ⟨i, hi, hv⟩ => ⟨i, le_trans hi hab, hv⟩
  lo := lo
  hi := hi
  lo_le_hi := hle
  bot_below d hd := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro v ⟨i, hi, _⟩
    have := hlo i
    omega
  top_above d hd := by
    rw [eq_top_iff]
    intro v _
    have hexp : v = ∑ i : ι, v i • Pi.single i (1 : k) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hexp]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨i, le_trans (hhi i) hd, rfl⟩

/-- Every standard basis vector `Pi.single i 1` survives at its exact weight `ω i`! -/
theorem single_survives_basisFiltered {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → ℤ)
    {lo hi : ℤ} (hlo : ∀ i, lo < ω i) (hhi : ∀ i, ω i ≤ hi) (hle : lo ≤ hi) (i : ι) :
    (Pi.single i (1 : k)) ∈ (basisFiltered (k := k) ω lo hi hlo hhi hle).F (ω i) ∧
    (Pi.single i (1 : k)) ∉ (basisFiltered (k := k) ω lo hi hlo hhi hle).F (ω i - 1) := by
  constructor
  · change Pi.single i (1 : k) ∈ Submodule.span k {v : ι → k | ∃ j : ι, ω j ≤ ω i ∧ v = Pi.single j 1}
    exact Submodule.subset_span ⟨i, le_rfl, rfl⟩
  · intro hmem
    let ev : (ι → k) →ₗ[k] k := LinearMap.proj i
    have hle_ker : (basisFiltered (k := k) ω lo hi hlo hhi hle).F (ω i - 1) ≤ LinearMap.ker ev := by
      change Submodule.span k {v : ι → k | ∃ j : ι, ω j ≤ ω i - 1 ∧ v = Pi.single j 1} ≤ LinearMap.ker ev
      rw [Submodule.span_le]
      rintro v ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ev, LinearMap.proj_apply]
      have hne : i ≠ j := by intro heq; subst heq; omega
      simp [Pi.single_apply, hne]
    have h0 : ev (Pi.single i (1 : k)) = 0 := hle_ker hmem
    simp [ev] at h0

end FilteredSpace

end HyperbolicTensorSpectrum
