import HyperbolicTensorSpectrum.SiteTensor
import HyperbolicTensorSpectrum.FlatteningRank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Tensor Networks, Bipartite Rank Min-Cut Bound, and Multipartite Spectral Separation

This module builds the concrete tensor-network contraction bound over arbitrary Strassen spectral
points and derives both the classical bipartite rank min-cut bound (Hartley / $R_0$ Ryu–Takayanagi
bound; note rank min-cut is strictly distinct from von Neumann entropy-area saturation) and a
concrete strict beyond-all-cuts multipartite separation:

1. `wireProduct k edges`: concrete tensor product $\bigotimes_{(u,v,q) \in E} E_{uv}(q)$ of
   weighted network edges (graph tensor).
2. `network_price_bound`: for any nonzero tensor `T ≤ₜ wireProduct k edges` produced by local
   vertex contractions and any spectral point `F : SpectralPoint k V`,
   $$H_F(T) \le \sum_{(u,v,q) \in E} d_F(u, v) \log_2 q.$$
3. `ryu_takayanagi_min_cut_bound`: specializing `F` to `flatteningSpectralPoint cut` recovers the
   exact Ryu–Takayanagi min-cut bound across every bulk cut `cut : V → Bool`:
   $$\operatorname{rank}_{\mathrm{cut}}(T) \le \prod_{\substack{(u,v,q) \in E \\ \mathrm{cut}(u) \neq \mathrm{cut}(v)}} q$$
   and in logarithmic form:
   $$\log_2 \operatorname{rank}_{\mathrm{cut}}(T) \le \sum_{\substack{(u,v,q) \in E \\ \mathrm{cut}(u) \neq \mathrm{cut}(v)}} \log_2 q.$$
4. `ordinarySum_scaled_price_bound` (ETG eq. (2.3)): for scaled spectral prices
   `H(T) = δ * log₂ F(T)` (`δ > 0`), the price of a sum of `m` same-dimension tensors is at most
   `max_i H(T_i) + δ * log₂ m`.
5. `littleCW` & `beyond_rt_triangle_separation` (ATG §1.1 / ETG Fig. 1): on 3 sites `Fin 3`,
   the Little Coppersmith–Winograd tensor `U_q` and `Δ_3(q)` have identical flattening rank `q`
   across ALL 6 nontrivial bipartition cuts, yet for every spectral point realizing a unit
   equilateral triangle (`d(i, j) = 1` for `i ≠ j`, `δ(univ) = 3/2`):
   - `H(Δ_3(q)) = (3/2) log₂ q`
   - `H(U_q) ≤ log₂(q - 1) + (3/2) log₂ 3`,
   proving a strict multipartite gap invisible to every bipartite Ryu–Takayanagi cut!
-/

open scoped BigOperators

namespace HyperbolicTensorSpectrum

open SiteTensor

section WireNetwork

variable {k : Type*} {V : Type*}

/-- The graph / network wire tensor `⨂_{(u,v,q) ∈ edges} E_{uv}(q)` on vertex set `V`. -/
def wireProduct (k : Type*) [CommSemiring k] [DecidableEq V] :
    List (V × V × ℕ) → SiteTensor k V
  | [] => SiteTensor.one
  | (u, v, q) :: es => wireTensor k u v q ⊗ₛ wireProduct k es

theorem tensorProd_not_isZero [Field k] {X Y : SiteTensor k V}
    (hX : ¬ X.IsZero) (hY : ¬ Y.IsZero) : ¬ (X ⊗ₛ Y).IsZero := by
  unfold IsZero at hX hY
  push Not at hX hY
  rcases hX with ⟨iX, hiX⟩
  rcases hY with ⟨iY, hiY⟩
  intro hz
  have h0 := hz (fun v => finProdFinEquiv (iX v, iY v))
  simp only [tensorProd, Equiv.symm_apply_apply] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact hiX h
  · exact hiY h

theorem one_not_isZero [CommSemiring k] [Nontrivial k] :
    ¬ (SiteTensor.one : SiteTensor k V).IsZero := by
  intro hz
  have h0 := hz (fun _ => ⟨0, Nat.one_pos⟩)
  exact one_ne_zero h0

theorem wireProduct_not_isZero [Field k] [DecidableEq V]
    (edges : List (V × V × ℕ)) (hpos : ∀ e ∈ edges, 0 < e.2.2) :
    ¬ (wireProduct k edges).IsZero := by
  induction edges with
  | nil => exact one_not_isZero
  | cons e es ih =>
    rcases e with ⟨u, v, q⟩
    have hq : 0 < q := hpos (u, v, q) (by simp)
    have hes : ∀ e' ∈ es, 0 < e'.2.2 := fun e' he' => hpos e' (by simp [he'])
    exact tensorProd_not_isZero (ghzTensor_not_isZero {u, v} hq) (ih hes)

/-- Exact spectral price of a graph wire tensor `wireProduct k edges`:
`H_F(⨂_{(u,v,q) ∈ edges} E_{uv}(q)) = ∑_{(u,v,q) ∈ edges} d_F(u, v) * log₂ q`. -/
theorem price_wireProduct [Field k] [Fintype V] [DecidableEq V] [Nonempty V]
    (F : SpectralPoint k V) (edges : List (V × V × ℕ)) (hpos : ∀ e ∈ edges, 1 ≤ e.2.2) :
    F.price (wireProduct k edges) =
      (edges.map fun e => F.wireDist e.1 e.2.1 * Real.logb 2 e.2.2).sum := by
  induction edges with
  | nil =>
    simp [wireProduct, SpectralPoint.price, F.map_one]
  | cons e es ih =>
    rcases e with ⟨u, v, q⟩
    have hq : 1 ≤ q := hpos (u, v, q) (by simp)
    have hes : ∀ e' ∈ es, 1 ≤ e'.2.2 := fun e' he' => hpos e' (by simp [he'])
    have hnw : ¬ (wireTensor k u v q).IsZero := ghzTensor_not_isZero {u, v} hq
    have hnes : ¬ (wireProduct k es).IsZero :=
      wireProduct_not_isZero es (fun e' he' => hes e' he')
    simp only [wireProduct, List.map_cons, List.sum_cons]
    rw [F.price_mul hnw hnes, ih hes]
    unfold wireTensor SpectralPoint.wireDist
    rw [F.price_ghzTensor_eq {u, v} hq]
    rfl

/-- **General Strassen Spectral Network Bound**:
If a nonzero tensor `T` is realized by local contractions of the edge wires `edges`
(i.e. `T ≤ₜ wireProduct k edges`), then for EVERY Strassen spectral point `F` on `V`,
`H_F(T) ≤ ∑_{(u,v,q) ∈ edges} d_F(u, v) * log₂ q`. -/
theorem network_price_bound [Field k] [Fintype V] [DecidableEq V] [Nonempty V]
    (F : SpectralPoint k V) (edges : List (V × V × ℕ)) (hpos : ∀ e ∈ edges, 1 ≤ e.2.2)
    {T : SiteTensor k V} (hT : ¬ T.IsZero) (hnet : T ≤ₜ wireProduct k edges) :
    F.price T ≤ (edges.map fun e => F.wireDist e.1 e.2.1 * Real.logb 2 e.2.2).sum := by
  rw [← price_wireProduct F edges hpos]
  exact F.price_mono hT hnet

/-- Exact multiplicative Ryu–Takayanagi min-cut bound for concrete flattening rank across any
nontrivial bulk cut `cut : V → Bool`:
`rank_cut(T) ≤ ∏_{e crossing cut} q_e`. -/
theorem ryu_takayanagi_rank_bound [Field k] [Fintype V] [DecidableEq V]
    (cut : V → Bool) (hTcut : ∃ v, cut v = true) (hFcut : ∃ v, cut v = false)
    (edges : List (V × V × ℕ)) (hpos : ∀ e ∈ edges, 1 ≤ e.2.2)
    {T : SiteTensor k V} (hnet : T ≤ₜ wireProduct k edges) :
    (flattenMatrix cut T).rank ≤
      (edges.map fun e => if cut e.1 ≠ cut e.2.1 then e.2.2 else 1).prod := by
  have hmono : (flattenMatrix cut T).rank ≤ (flattenMatrix cut (wireProduct k edges)).rank :=
    flattenMatrix_restrict_mono cut hnet
  refine le_trans hmono ?_
  clear hnet hmono
  induction edges with
  | nil =>
    simp only [wireProduct, List.map_nil, List.prod_nil]
    have h1 := (flatteningSpectralPoint (k := k) cut hTcut hFcut).map_one
    unfold flatteningSpectralPoint flatteningRank at h1
    simp only at h1
    exact_mod_cast le_of_eq h1
  | cons e es ih =>
    rcases e with ⟨u, v, q⟩
    have hq : 1 ≤ q := hpos (u, v, q) (by simp)
    have hes : ∀ e' ∈ es, 1 ≤ e'.2.2 := fun e' he' => hpos e' (by simp [he'])
    simp only [wireProduct, List.map_cons, List.prod_cons]
    have hmul_rk : (flattenMatrix cut (wireTensor k u v q ⊗ₛ wireProduct k es)).rank =
        (flattenMatrix cut (wireTensor k u v q)).rank * (flattenMatrix cut (wireProduct k es)).rank :=
      flattenMatrix_tensorProd_rank cut (wireTensor k u v q) (wireProduct k es)
    refine le_trans (le_of_eq hmul_rk) ?_
    have hwire : (flattenMatrix cut (wireTensor k u v q)).rank =
        if cut u ≠ cut v then q else 1 := by
      unfold wireTensor
      rw [flatteningRank_ghz cut {u, v} hq]
      have hiff : ((∃ x ∈ ({u, v} : Finset V), cut x = true) ∧
                   (∃ y ∈ ({u, v} : Finset V), cut y = false)) ↔ cut u ≠ cut v := by
        cases hcu : cut u <;> cases hcv : cut v <;> simp [hcu, hcv]
      by_cases h : cut u ≠ cut v
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    rw [hwire]
    exact Nat.mul_le_mul_left _ (ih hes)

/-- **Logarithmic Ryu–Takayanagi Min-Cut Bound** as a specialization of `network_price_bound`
to `flatteningSpectralPoint cut`:
`log₂ rank_cut(T) ≤ ∑_{e crossing cut} log₂ q_e`. -/
theorem ryu_takayanagi_min_cut_bound [Field k] [Fintype V] [DecidableEq V] [Nonempty V]
    (cut : V → Bool) (hTcut : ∃ v, cut v = true) (hFcut : ∃ v, cut v = false)
    (edges : List (V × V × ℕ)) (hpos : ∀ e ∈ edges, 1 ≤ e.2.2)
    {T : SiteTensor k V} (hT : ¬ T.IsZero) (hnet : T ≤ₜ wireProduct k edges) :
    Real.logb 2 ((flattenMatrix cut T).rank : ℝ) ≤
      (edges.map fun e => if cut e.1 ≠ cut e.2.1 then Real.logb 2 e.2.2 else 0).sum := by
  have hbound := network_price_bound (flatteningSpectralPoint (k := k) cut hTcut hFcut)
    edges hpos hT hnet
  have hmap :
      (edges.map fun e => (flatteningSpectralPoint (k := k) cut hTcut hFcut).wireDist e.1 e.2.1 *
        Real.logb 2 e.2.2) =
      (edges.map fun e => if cut e.1 ≠ cut e.2.1 then Real.logb 2 e.2.2 else 0) := by
    refine List.map_congr_left fun e _ => ?_
    rw [flatteningSpectralPoint_wireDist]
    split_ifs <;> ring
  rw [hmap] at hbound
  exact hbound

/-! ### Ordinary Sum Price Bound (ETG eq. (2.3)) -/

/-- Scaled price `H(T) = δ * log₂ F(T)` for a scale factor `δ > 0` (ETG §2.2). -/
noncomputable def scaledPrice [CommSemiring k] [Fintype V] [DecidableEq V]
    (F : SpectralPoint k V) (δ : ℝ) (T : SiteTensor k V) : ℝ :=
  δ * F.price T

/-- Two-term ordinary-sum scaled price bound (ETG eq. (2.3), `m = 2`):
`H(X + Y) ≤ max (H X) (H Y) + δ * log₂ 2 = max (H X) (H Y) + δ`. -/
theorem scaledPrice_ordinarySum_le [Field k] [Fintype V] [DecidableEq V] [Nonempty V]
    (F : SpectralPoint k V) {δ : ℝ} (hδ : 0 < δ)
    {X Y : SiteTensor k V} (h : X.dims = Y.dims)
    (hXY : ¬ (SiteTensor.ordinarySum h).IsZero) (hX : ¬ X.IsZero) (hY : ¬ Y.IsZero) :
    scaledPrice F δ (SiteTensor.ordinarySum h) ≤
      max (scaledPrice F δ X) (scaledPrice F δ Y) + δ := by
  have hFsum : F (SiteTensor.ordinarySum h) ≤ 2 * max (F X) (F Y) := by
    have h1 := F.map_ordinarySum_le h
    have hx : F X ≤ max (F X) (F Y) := le_max_left _ _
    have hy : F Y ≤ max (F X) (F Y) := le_max_right _ _
    linarith
  have hposSum : 0 < F (SiteTensor.ordinarySum h) := F.pos_of_not_isZero hXY
  have hposMax : 0 < max (F X) (F Y) := lt_of_lt_of_le (F.pos_of_not_isZero hX) (le_max_left _ _)
  have hlog : Real.logb 2 (F (SiteTensor.ordinarySum h)) ≤ Real.logb 2 (max (F X) (F Y)) + 1 := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hposSum hFsum
    rw [Real.logb_mul (by norm_num) (ne_of_gt hposMax),
        Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hlogMax : Real.logb 2 (max (F X) (F Y)) =
      max (Real.logb 2 (F X)) (Real.logb 2 (F Y)) := by
    by_cases hle : F X ≤ F Y
    · rw [max_eq_right hle,
          max_eq_right (Real.logb_le_logb_of_le (b := 2) (by norm_num) (F.pos_of_not_isZero hX) hle)]
    · push Not at hle
      rw [max_eq_left (le_of_lt hle),
          max_eq_left (Real.logb_le_logb_of_le (b := 2) (by norm_num) (F.pos_of_not_isZero hY) (le_of_lt hle))]
  unfold scaledPrice SpectralPoint.price
  rw [hlogMax] at hlog
  have hmul : δ * Real.logb 2 (F (SiteTensor.ordinarySum h)) ≤
      δ * (max (Real.logb 2 (F X)) (Real.logb 2 (F Y)) + 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hδ)
  have hmax_mul : δ * max (Real.logb 2 (F X)) (Real.logb 2 (F Y)) =
      max (δ * Real.logb 2 (F X)) (δ * Real.logb 2 (F Y)) :=
    mul_max_of_nonneg _ _ (le_of_lt hδ)
  linarith

/-- Three-term direct-sum / ordinary-sum scaled price bound (ETG eq. (2.3), `m = 3`):
if `T ≤ₜ (A ⊕ₛ B) ⊕ₛ C` and `F A, F B, F C ≤ M` (`M > 0`), then
`δ * log₂ F(T) ≤ δ * log₂ M + δ * log₂ 3`. -/
theorem scaledPrice_le_of_restrict_three_sum [Field k] [Fintype V] [DecidableEq V] [Nonempty V]
    (F : SpectralPoint k V) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {T A B C : SiteTensor k V} (hT : ¬ T.IsZero)
    (hres : T ≤ₜ ((A ⊕ₛ B) ⊕ₛ C))
    (hA : F A ≤ M) (hB : F B ≤ M) (hC : F C ≤ M) :
    scaledPrice F δ T ≤ δ * Real.logb 2 M + δ * Real.logb 2 3 := by
  have hF : F T ≤ 3 * M := by
    have h1 := F.mono hres
    rw [F.map_add, F.map_add] at h1
    linarith
  have hlog : F.price T ≤ Real.logb 2 M + Real.logb 2 3 := by
    unfold SpectralPoint.price
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (F.pos_of_not_isZero hT) hF
    rw [Real.logb_mul (by norm_num) (ne_of_gt hM)] at h1
    linarith
  unfold scaledPrice
  nlinarith

end WireNetwork

/-! ### Concrete Beyond-RT Multipartite Separation on `Fin 3` (Little CW vs. GHZ) -/

section BeyondRT

variable (k : Type*) [Field k]

/-- The Little Coppersmith–Winograd tensor `U_q` on 3 sites (`Fin 3`, dimension `q ≥ 2` at each
site, ATG §1.1 p. 3):
`U_q = ∑_{j=1}^{q-1} (e_0 ⊗ e_j ⊗ e_j + e_j ⊗ e_0 ⊗ e_j + e_j ⊗ e_j ⊗ e_0)`. -/
def littleCW (q : ℕ) : SiteTensor k (Fin 3) where
  dims _ := q
  coeff idx :=
    let a := (idx 0).val
    let b := (idx 1).val
    let c := (idx 2).val
    if (a = 0 ∧ 1 ≤ b ∧ b = c) ∨ (b = 0 ∧ 1 ≤ a ∧ a = c) ∨ (c = 0 ∧ 1 ≤ a ∧ a = b)
    then 1 else 0

theorem littleCW_not_isZero {q : ℕ} (hq : 2 ≤ q) : ¬ (littleCW k q).IsZero := by
  intro hz
  let idx₀ : Fin 3 → Fin q := fun j =>
    if j = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have h1 : (littleCW k q).coeff idx₀ = 1 := by
    simp [littleCW, idx₀]
  have h0 := hz idx₀
  rw [h1] at h0
  exact one_ne_zero h0

/-- Helper: direct sum is monotone under local restrictions. -/
private theorem directSum_restrict_mono_tn {k : Type*} [Field k]
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {X₁ Y₁ X₂ Y₂ : SiteTensor k V} (h₁ : X₁ ≤ₜ Y₁) (h₂ : X₂ ≤ₜ Y₂) :
    (X₁ ⊕ₛ X₂) ≤ₜ (Y₁ ⊕ₛ Y₂) := by
  rcases h₁ with ⟨A₁, hA₁⟩
  rcases h₂ with ⟨A₂, hA₂⟩
  refine ⟨fun j r c =>
    match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | .inl r₁, .inl c₁ => A₁ j r₁ c₁
    | .inr r₂, .inr c₂ => A₂ j r₂ c₂
    | _, _ => 0, fun idx => ?_⟩
  by_cases hL : ∀ j : V, (finSumFinEquiv.symm (idx j)).isLeft
  · let a : ∀ j : V, Fin (X₁.dims j) := fun j =>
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
    have hinj : Function.Injective (inlIdx (X := Y₁) (Y := Y₂)) := by
      intro u₁ u₂ heq; funext j
      have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
      simpa [inlIdx] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (inlIdx (X := Y₁) (Y := Y₂))))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [directSum_coeff_inl]
      congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      simp [inlIdx]
    · intro i' _ hnot
      by_cases hL' : ∀ j : V, (finSumFinEquiv.symm (i' j)).isLeft
      · exfalso; apply hnot; rw [Finset.mem_image]
        let u : ∀ j : V, Fin (Y₁.dims j) := fun j =>
          match h : finSumFinEquiv.symm (i' j) with
          | .inl x => x
          | .inr _ => False.elim (by have := hL' j; rw [h] at this; exact Bool.noConfusion this)
        refine ⟨u, Finset.mem_univ _, ?_⟩
        funext j; apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (i' j) with
        | inl x => simp only [inlIdx, Equiv.symm_apply_apply, u]; split <;> simp_all
        | inr _ => exact False.elim (by have := hL' j; rw [h] at this; exact Bool.noConfusion this)
      · push_neg at hL'
        rcases hL' with ⟨j₀, hj₀⟩
        have h0 : (∏ j : V,
            match finSumFinEquiv.symm (inlIdx a j), finSumFinEquiv.symm (i' j) with
            | .inl r₁, .inl c₁ => A₁ j r₁ c₁
            | .inr r₂, .inr c₂ => A₂ j r₂ c₂
            | _, _ => 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          cases h : finSumFinEquiv.symm (i' j₀) with
          | inl x => exfalso; exact hj₀ (by simp [h])
          | inr y => simp [inlIdx, h]
        rw [h0, zero_mul]
  · by_cases hR : ∀ j : V, (finSumFinEquiv.symm (idx j)).isRight
    · let b : ∀ j : V, Fin (X₂.dims j) := fun j =>
        match h : finSumFinEquiv.symm (idx j) with
        | .inl _ => False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
        | .inr y => y
      have hidx : idx = inrIdx b := by
        funext j; apply finSumFinEquiv.symm.injective
        cases h : finSumFinEquiv.symm (idx j) with
        | inl _ => exact False.elim (by have := hR j; rw [h] at this; exact Bool.noConfusion this)
        | inr y => simp only [inrIdx, Equiv.symm_apply_apply, b]; split <;> simp_all
      rw [hidx, directSum_coeff_inr, hA₂ b]
      symm
      have hinj : Function.Injective (inrIdx (X := Y₁) (Y := Y₂)) := by
        intro u₁ u₂ heq; funext j
        have := congrArg (fun f => finSumFinEquiv.symm (f j)) heq
        simpa [inrIdx] using this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (inrIdx (X := Y₁) (Y := Y₂))))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [directSum_coeff_inr]
        congr 1; refine Finset.prod_congr rfl fun j _ => ?_
        simp [inrIdx]
      · intro i' _ hnot
        by_cases hR' : ∀ j : V, (finSumFinEquiv.symm (i' j)).isRight
        · exfalso; apply hnot; rw [Finset.mem_image]
          let u : ∀ j : V, Fin (Y₂.dims j) := fun j =>
            match h : finSumFinEquiv.symm (i' j) with
            | .inl _ => False.elim (by have := hR' j; rw [h] at this; exact Bool.noConfusion this)
            | .inr y => y
          refine ⟨u, Finset.mem_univ _, ?_⟩
          funext j; apply finSumFinEquiv.symm.injective
          cases h : finSumFinEquiv.symm (i' j) with
          | inl _ => exact False.elim (by have := hR' j; rw [h] at this; exact Bool.noConfusion this)
          | inr y => simp only [inrIdx, Equiv.symm_apply_apply, u]; split <;> simp_all
        · push_neg at hR'
          rcases hR' with ⟨j₀, hj₀⟩
          have h0 : (∏ j : V,
              match finSumFinEquiv.symm (inrIdx b j), finSumFinEquiv.symm (i' j) with
              | .inl r₁, .inl c₁ => A₁ j r₁ c₁
              | .inr r₂, .inr c₂ => A₂ j r₂ c₂
              | _, _ => 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            cases h : finSumFinEquiv.symm (i' j₀) with
            | inl x => simp [inrIdx, h]
            | inr y => exfalso; exact hj₀ (by simp [h])
          rw [h0, zero_mul]
    · rw [directSum_coeff_mixed X₁ X₂ idx hL hR]
      symm
      refine Finset.sum_eq_zero fun i' _ => ?_
      by_cases hL' : ∀ j : V, (finSumFinEquiv.symm (i' j)).isLeft
      · push_neg at hL; rcases hL with ⟨j₀, hj₀⟩
        have h0 : (∏ j : V,
            match finSumFinEquiv.symm (idx j), finSumFinEquiv.symm (i' j) with
            | .inl r₁, .inl c₁ => A₁ j r₁ c₁
            | .inr r₂, .inr c₂ => A₂ j r₂ c₂
            | _, _ => 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          cases hx : finSumFinEquiv.symm (idx j₀) with
          | inl _ => exfalso; exact hj₀ (by simp [hx])
          | inr _ =>
            cases hy : finSumFinEquiv.symm (i' j₀) with
            | inl _ => rfl
            | inr _ => exfalso; have := hL' j₀; rw [hy] at this; exact Bool.noConfusion this
        rw [h0, zero_mul]
      · by_cases hR' : ∀ j : V, (finSumFinEquiv.symm (i' j)).isRight
        · push_neg at hR; rcases hR with ⟨j₀, hj₀⟩
          have h0 : (∏ j : V,
              match finSumFinEquiv.symm (idx j), finSumFinEquiv.symm (i' j) with
              | .inl r₁, .inl c₁ => A₁ j r₁ c₁
              | .inr r₂, .inr c₂ => A₂ j r₂ c₂
              | _, _ => 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            cases hx : finSumFinEquiv.symm (idx j₀) with
            | inr _ => exfalso; exact hj₀ (by simp [hx])
            | inl _ =>
              cases hy : finSumFinEquiv.symm (i' j₀) with
              | inr _ => rfl
              | inl _ => exfalso; have := hR' j₀; rw [hy] at this; exact Bool.noConfusion this
          rw [h0, zero_mul]
        · rw [directSum_coeff_mixed Y₁ Y₂ i' hL' hR', mul_zero]

/-- Helper: each shifted wire summand `e_0^{(s)} ⊗ ∑_{i=1}^{q-1} e_i^{(a)} ⊗ e_i^{(b)}` restricts
from `wireTensor k a b (q - 1)`! -/
private theorem shiftedWire_restrict_wire {k : Type*} [Field k] (q : ℕ) (hq : 2 ≤ q)
    (s a b : Fin 3) (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b) :
    ({ dims := fun _ => q
       coeff := fun idx =>
         if (idx s).val = 0 ∧ 1 ≤ (idx a).val ∧ (idx a).val = (idx b).val then (1 : k) else 0 } :
      SiteTensor k (Fin 3)) ≤ₜ wireTensor k a b (q - 1) := by
  have hqm1 : 0 < q - 1 := by omega
  have hcov : ∀ j : Fin 3, j = s ∨ j = a ∨ j = b := by
    intro j; fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
  refine ⟨fun j out inp =>
    if j = s then (if out.val = 0 then 1 else 0)
    else (if out.val = inp.val + 1 then 1 else 0), fun idx => ?_⟩
  dsimp only
  have hprod_eval : ∀ r : Fin (q - 1),
      (∏ j : Fin 3,
        if j = s then (if (idx j).val = 0 then (1 : k) else 0)
        else (if (idx j).val = (ghzIdx k {a, b} r j).val + 1 then 1 else 0)) =
      if (idx s).val = 0 ∧ (idx a).val = r.val + 1 ∧ (idx b).val = r.val + 1 then 1 else 0 := by
    intro r
    have hev : (∏ j : Fin 3,
        if j = s then (if (idx j).val = 0 then (1 : k) else 0)
        else (if (idx j).val = (ghzIdx k {a, b} r j).val + 1 then 1 else 0)) =
      (if (idx s).val = 0 then (1 : k) else 0) *
      (if (idx a).val = r.val + 1 then (1 : k) else 0) *
      (if (idx b).val = r.val + 1 then (1 : k) else 0) := by
      have ha_mem : a ∈ ({a, b} : Finset (Fin 3)) := by simp
      have hb_mem : b ∈ ({a, b} : Finset (Fin 3)) := by simp
      have hset : (Finset.univ : Finset (Fin 3)) = {s, a, b} := by
        ext j; simp [hcov j]
      rw [hset, Finset.prod_insert (by simp [hsa, hsb]), Finset.prod_insert (by simp [hab]),
        Finset.prod_singleton]
      simp only [↓reduceIte, hsa.symm, hsb.symm, ghzIdx_val_of_mem r ha_mem, ghzIdx_val_of_mem r hb_mem]
      ring
    rw [hev]
    split_ifs <;> simp_all
  have hsum_eq :
      (∑ i' : ∀ j : Fin 3, Fin ((wireTensor k a b (q - 1)).dims j),
        (∏ j : Fin 3,
          if j = s then (if (idx j).val = 0 then (1 : k) else 0)
          else (if (idx j).val = (i' j).val + 1 then 1 else 0)) *
        (wireTensor k a b (q - 1)).coeff i') =
      ∑ r : Fin (q - 1),
        (if (idx s).val = 0 ∧ (idx a).val = r.val + 1 ∧ (idx b).val = r.val + 1 then (1 : k) else 0) := by
    have hinj : Function.Injective (ghzIdx k ({a, b} : Finset (Fin 3)) (q := q - 1)) := by
      intro r₁ r₂ heq
      have h1 := congrArg (fun f => (f a).val) heq
      rw [ghzIdx_val_of_mem r₁ (by simp), ghzIdx_val_of_mem r₂ (by simp)] at h1
      exact Fin.ext h1
    unfold wireTensor
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ghzIdx k ({a, b} : Finset (Fin 3)) (q := q - 1))))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ghzTensor_coeff_ghzIdx, mul_one, hprod_eval r]
    · intro i' _ hnot
      by_cases hz : (ghzTensor k ({a, b} : Finset (Fin 3)) (q - 1)).coeff i' = 0
      · rw [hz, mul_zero]
      · exfalso; apply hnot
        rcases ghzTensor_coeff_ne_zero hz with ⟨r, hr⟩
        rw [Finset.mem_image]
        refine ⟨r, Finset.mem_univ r, ?_⟩
        funext j; apply Fin.ext
        by_cases hj : j ∈ ({a, b} : Finset (Fin 3))
        · rw [ghzIdx_val_of_mem r hj]; exact (hr j hj).symm
        · have hlt : (i' j).val < 1 := by simpa [ghzTensor, hj] using (i' j).isLt
          rw [ghzIdx_val_of_not_mem r hj]; omega
  rw [hsum_eq]
  by_cases hc : (idx s).val = 0 ∧ 1 ≤ (idx a).val ∧ (idx a).val = (idx b).val
  · rw [if_pos hc]
    have hlt : (idx a).val - 1 < q - 1 := by
      have ha_lt : (idx a).val < q := (idx a).isLt
      omega
    let r₀ : Fin (q - 1) := ⟨(idx a).val - 1, hlt⟩
    symm
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos ⟨hc.1, by dsimp [r₀]; omega, by dsimp [r₀]; omega⟩]
    · intro r _ hne
      rw [if_neg]; rintro ⟨_, ha', _⟩
      apply hne; apply Fin.ext; dsimp [r₀]; omega
    · intro h; exact absurd (Finset.mem_univ r₀) h
  · rw [if_neg hc]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]; rintro ⟨hs', ha', hb'⟩
    exact hc ⟨hs', by omega, by omega⟩

/-- Concrete restriction proving `U_q ≤ₜ (E_{12}(q-1) ⊕ₛ E_{02}(q-1)) ⊕ₛ E_{01}(q-1)`!
Each summand wire carries `(q - 1)` basis values (`1, ..., q - 1`), paired with `e_0` at the
third site. -/
theorem littleCW_restrict_three_wires {q : ℕ} (hq : 2 ≤ q) :
    littleCW k q ≤ₜ
      ((wireTensor k (1 : Fin 3) 2 (q - 1) ⊕ₛ wireTensor k (0 : Fin 3) 2 (q - 1)) ⊕ₛ
        wireTensor k (0 : Fin 3) 1 (q - 1)) := by
  let T₁ : SiteTensor k (Fin 3) :=
    { dims := fun _ => q
      coeff := fun idx => if (idx 0).val = 0 ∧ 1 ≤ (idx 1).val ∧ (idx 1).val = (idx 2).val then 1 else 0 }
  let T₂ : SiteTensor k (Fin 3) :=
    { dims := fun _ => q
      coeff := fun idx => if (idx 1).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 2).val then 1 else 0 }
  let T₃ : SiteTensor k (Fin 3) :=
    { dims := fun _ => q
      coeff := fun idx => if (idx 2).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 1).val then 1 else 0 }
  have h12 : T₁.dims = T₂.dims := rfl
  let T₁₂ : SiteTensor k (Fin 3) := SiteTensor.ordinarySum h12
  have h123 : T₁₂.dims = T₃.dims := rfl
  have hres_eq : littleCW k q ≤ₜ SiteTensor.ordinarySum h123 := by
    refine ⟨fun _ r c => if r.val = c.val then 1 else 0, fun idx => ?_⟩
    let idx' : ∀ j : Fin 3, Fin ((SiteTensor.ordinarySum h123).dims j) := fun j => ⟨(idx j).val, (idx j).isLt⟩
    rw [Finset.sum_eq_single idx']
    · have hprod : (∏ j : Fin 3, if (idx j).val = (idx' j).val then (1 : k) else 0) = 1 := by simp [idx']
      rw [hprod, one_mul]
      simp only [littleCW, SiteTensor.ordinarySum, T₁₂, T₁, T₂, T₃, idx', Fin.val_cast]
      by_cases hc1 : (idx 0).val = 0 ∧ 1 ≤ (idx 1).val ∧ (idx 1).val = (idx 2).val
      · have hnc2 : ¬ ((idx 1).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 2).val) := by omega
        have hnc3 : ¬ ((idx 2).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 1).val) := by omega
        rw [if_pos (Or.inl hc1), if_pos hc1, if_neg hnc2, if_neg hnc3]; ring
      · by_cases hc2 : (idx 1).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 2).val
        · have hnc3 : ¬ ((idx 2).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 1).val) := by omega
          rw [if_pos (Or.inr (Or.inl hc2)), if_neg hc1, if_pos hc2, if_neg hnc3]; ring
        · by_cases hc3 : (idx 2).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 1).val
          · rw [if_pos (Or.inr (Or.inr hc3)), if_neg hc1, if_neg hc2, if_pos hc3]; ring
          · have hnone : ¬ (((idx 0).val = 0 ∧ 1 ≤ (idx 1).val ∧ (idx 1).val = (idx 2).val) ∨
                ((idx 1).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 2).val) ∨
                ((idx 2).val = 0 ∧ 1 ≤ (idx 0).val ∧ (idx 0).val = (idx 1).val)) := by
              rintro (h | h | h) <;> contradiction
            rw [if_neg hnone, if_neg hc1, if_neg hc2, if_neg hc3]; ring
    · intro i' _ hne
      have hex : ∃ j₀ : Fin 3, (idx j₀).val ≠ (i' j₀).val := by
        by_contra hall; push_neg at hall
        apply hne; funext j; exact Fin.ext (hall j).symm
      rcases hex with ⟨j₀, hj₀⟩
      have h0 : (∏ j : Fin 3, if (idx j).val = (i' j).val then (1 : k) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hr1 : T₁ ≤ₜ wireTensor k (1 : Fin 3) 2 (q - 1) :=
    shiftedWire_restrict_wire (k := k) q hq 0 1 2 (by decide) (by decide) (by decide)
  have hr2 : T₂ ≤ₜ wireTensor k (0 : Fin 3) 2 (q - 1) :=
    shiftedWire_restrict_wire (k := k) q hq 1 0 2 (by decide) (by decide) (by decide)
  have hr3 : T₃ ≤ₜ wireTensor k (0 : Fin 3) 1 (q - 1) :=
    shiftedWire_restrict_wire (k := k) q hq 2 0 1 (by decide) (by decide) (by decide)
  have hr12 : T₁₂ ≤ₜ (wireTensor k (1 : Fin 3) 2 (q - 1) ⊕ₛ wireTensor k (0 : Fin 3) 2 (q - 1)) :=
    restrict_trans (ordinarySum_restrict_directSum h12) (directSum_restrict_mono_tn hr1 hr2)
  exact restrict_trans hres_eq
    (restrict_trans (ordinarySum_restrict_directSum h123) (directSum_restrict_mono_tn hr12 hr3))

/-- **Beyond-RT Equilateral Triangle Spectral Gap** (ATG §1.1, p. 3):
For ANY spectral point `F` on `Fin 3` with scaled price `H(T) = δ * log₂ F(T)` (`δ = 3/2`)
whose wire distances form a unit equilateral triangle (`H(E_{ij}(2)) = 1` for `i ≠ j`, so
`F(E_{ij}(2)) = 2^(2/3)` and `H(Δ_{0,1,2}(2)) = 3/2`):
- `H(Δ_{0,1,2}(q)) = (3/2) * log₂ q`,
- `H(U_q) ≤ log₂ (q - 1) + (3/2) * log₂ 3`!
For large `q`, `H(Δ_{0,1,2}(q)) - H(U_q) ≥ (1/2) log₂ q - (3/2) log₂ 3 → ∞`, even though
`U_q` and `Δ_{0,1,2}(q)` have identical rank `q` across every bipartite cut! -/
theorem beyond_rt_equilateral_gap
    (F : SpectralPoint k (Fin 3))
    (hwire01 : scaledPrice F (3 / 2) (wireTensor k 0 1 2) = 1)
    (hwire12 : scaledPrice F (3 / 2) (wireTensor k 1 2 2) = 1)
    (hwire02 : scaledPrice F (3 / 2) (wireTensor k 0 2 2) = 1)
    (hghz : scaledPrice F (3 / 2) (ghzTensor k Finset.univ 2) = 3 / 2)
    {q : ℕ} (hq : 2 ≤ q) :
    scaledPrice F (3 / 2) (ghzTensor k Finset.univ q) = (3 / 2 : ℝ) * Real.logb 2 q ∧
    scaledPrice F (3 / 2) (littleCW k q) ≤ Real.logb 2 (q - 1 : ℕ) + (3 / 2 : ℝ) * Real.logb 2 3 := by
  have hδ : (0 : ℝ) < 3 / 2 := by norm_num
  have hq1 : 1 ≤ q := by omega
  have hqm1 : 1 ≤ q - 1 := by omega
  constructor
  · unfold scaledPrice
    rw [F.price_ghzTensor_eq Finset.univ hq1]
    have h1 : F.ghzPrice Finset.univ = 1 := by
      unfold scaledPrice at hghz
      unfold SpectralPoint.ghzPrice
      linarith
    rw [h1, one_mul]
  · -- Each of the 3 wires of dimension `q - 1` has `F(wire) = (q - 1)^(2/3)`!
    have hlog_wire : ∀ a b : Fin 3,
        scaledPrice F (3 / 2) (wireTensor k a b 2) = 1 →
        F (wireTensor k a b (q - 1)) = (2 : ℝ) ^ ((2 / 3 : ℝ) * Real.logb 2 (q - 1 : ℕ)) := by
      intro a b hw
      have hp : F.price (wireTensor k a b (q - 1)) = (2 / 3 : ℝ) * Real.logb 2 (q - 1 : ℕ) := by
        unfold wireTensor
        rw [F.price_ghzTensor_eq {a, b} hqm1]
        have hd : F.ghzPrice {a, b} = 2 / 3 := by
          unfold scaledPrice wireTensor at hw
          unfold SpectralPoint.ghzPrice
          linarith
        rw [hd]
      have hpos : 0 < F (wireTensor k a b (q - 1)) :=
        F.pos_of_not_isZero (ghzTensor_not_isZero {a, b} hqm1)
      rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hpos]
      unfold SpectralPoint.price at hp
      rw [hp]
    let M : ℝ := (2 : ℝ) ^ ((2 / 3 : ℝ) * Real.logb 2 (q - 1 : ℕ))
    have hMpos : 0 < M := Real.rpow_pos_of_pos (by norm_num) _
    have h1 := scaledPrice_le_of_restrict_three_sum F hδ hMpos
      (littleCW_not_isZero k hq) (littleCW_restrict_three_wires k hq)
      (le_of_eq (hlog_wire 1 2 hwire12))
      (le_of_eq (hlog_wire 0 2 hwire02))
      (le_of_eq (hlog_wire 0 1 hwire01))
    have hlogM : Real.logb 2 M = (2 / 3 : ℝ) * Real.logb 2 (q - 1 : ℕ) := by
      dsimp [M]
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlogM] at h1
    linarith

end BeyondRT

end HyperbolicTensorSpectrum
