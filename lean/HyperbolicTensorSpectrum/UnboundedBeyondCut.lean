import HyperbolicTensorSpectrum.SiteTensor
import HyperbolicTensorSpectrum.FlatteningRank
import HyperbolicTensorSpectrum.TensorNetwork
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Unbounded `r/2` Beyond-All-Bipartite-Cut-Ranks Separation (`U_eq(r, d)` vs. `GHZ_r(d + 1)`)

This module formalizes the unconditional multi-party separation (upgrading
the 3-party `3/2` gap to linear `r/2` over every field `k`):

For every `r ≥ 2`, `d ≥ 2`, and every field `k`, define the concrete `r`-site tensor
`uEq k r d : SiteTensor k (Fin r)` of local dimension `d + 1` at every site:
$$U_{\mathrm{eq}}(r, d) = \sum_{a < b} \sum_{j=1}^{d-1} e_j^{(a)} e_j^{(b)} e_0^{\mathrm{rest}}
  + \sum_{a=0}^{r-1} e_d^{(a)} e_0^{\mathrm{rest}}.$$

Main machine-verified theorems (0 `sorry`, every field `k`):
1. `uEq_flatteningRank_eq`: For **EVERY** nontrivial bipartition cut `cut : Fin r → Bool`,
   $$(flattenMatrix\ cut\ (uEq\ k\ r\ d)).rank = d + 1
     = (flattenMatrix\ cut\ (ghzTensor\ k\ Finset.univ\ (d + 1))).rank.$$
   Thus ALL `2^(r-1) - 1` bipartite flattening ranks (bipartite Hartley / `R_0` RT cuts) are
   100% identical to `GHZ_r(d + 1)`!
2. `uEq_spectral_le`: For **EVERY** Strassen spectral point `F : SpectralPoint k (Fin r)`,
   $$F(uEq\ k\ r\ d) \le \sum_{a < b} F(E_{ab}(d - 1)) + r.$$
3. `uEq_starTree_linear_separation`: On ANY spectral point realizing the `r`-star tree metric
   with scale `δ = r` and pairwise wire price `H(E_{ab}(2)) = 2` (for `a ≠ b`),
   - `H(Δ_univ(d + 1)) = r * log₂ (d + 1)`,
   - `H(U_eq(r, d)) ≤ 2 * log₂ (d - 1) + r * log₂ (r * (r + 1) / 2)`,
   yielding an unbounded `r / 2` separation ratio invisible to every bipartite cut!
-/

open scoped BigOperators

namespace HyperbolicTensorSpectrum

open SiteTensor

section SumList

variable {k : Type*} {J : Type*}

/-- Entrywise sum of a list of tensors all sharing fixed local dimensions `D : J → ℕ`. -/
noncomputable def sumSameDims [AddCommMonoid k] (D : J → ℕ) (Ts : List (SiteTensor k J)) : SiteTensor k J where
  dims := D
  coeff idx :=
    letI := Classical.decEq (J → ℕ)
    (Ts.map fun T =>
      if h : T.dims = D then T.coeff (fun j => (idx j).cast (congrFun h.symm j)) else 0).sum

/-- For any spectral point `F` and list of tensors all with dimensions `D`,
`F (sumSameDims D Ts) ≤ (Ts.map F).sum`. -/
theorem spectralPoint_sumSameDims_le [CommSemiring k] [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) (D : J → ℕ) (Ts : List (SiteTensor k J))
    (hdims : ∀ T ∈ Ts, T.dims = D) :
    F (sumSameDims D Ts) ≤ (Ts.map F).sum := by
  induction Ts with
  | nil =>
    have hz : (sumSameDims (k := k) D []).IsZero := fun _ => by simp [sumSameDims]
    rw [F.map_isZero hz]
    simp
  | cons T rest ih =>
    have hT : T.dims = D := hdims T (by simp)
    have hrest : ∀ U ∈ rest, U.dims = D := fun U hU => hdims U (by simp [hU])
    have hsame : T.dims = (sumSameDims D rest).dims := hT
    have heq : sumSameDims D (T :: rest) ≈ₜ ordinarySum hsame := by
      have hcoeff : ∀ idx : ∀ j : J, Fin (D j),
          (sumSameDims D (T :: rest)).coeff idx =
          (ordinarySum hsame).coeff (fun j => (idx j).cast (congrFun hT.symm j)) := by
        intro idx
        simp only [sumSameDims, ordinarySum, List.map_cons, List.sum_cons, hT, ↓reduceDIte]
        congr 2
        refine List.map_congr_left fun U _ => ?_
        letI := Classical.decEq (J → ℕ)
        split_ifs with hU
        · congr 1
        · rfl
      constructor
      · refine ⟨fun j a b => if a.val = b.val then 1 else 0, fun idx => ?_⟩
        let b₀ : ∀ j : J, Fin ((ordinarySum hsame).dims j) :=
          fun j => (idx j).cast (congrFun hT.symm j)
        rw [Finset.sum_eq_single b₀]
        · have hprod : (∏ j : J, if (idx j).val = (b₀ j).val then (1 : k) else 0) = 1 := by
            refine Finset.prod_eq_one fun j _ => if_pos rfl
          rw [hprod, one_mul, hcoeff idx]
        · intro b _ hne
          have hne' : ∃ j, (idx j).val ≠ (b j).val := by
            by_contra hall; push Not at hall
            apply hne; funext j; apply Fin.ext
            simp only [b₀, Fin.val_cast]; exact (hall j).symm
          rcases hne' with ⟨j, hj⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      · refine ⟨fun j a b => if a.val = b.val then 1 else 0, fun idx => ?_⟩
        let b₀ : ∀ j : J, Fin ((sumSameDims D (T :: rest)).dims j) :=
          fun j => (idx j).cast (congrFun hT j)
        rw [Finset.sum_eq_single b₀]
        · have hprod : (∏ j : J, if (idx j).val = (b₀ j).val then (1 : k) else 0) = 1 := by
            refine Finset.prod_eq_one fun j _ => if_pos rfl
          rw [hprod, one_mul, hcoeff b₀]
          congr 1
        · intro b _ hne
          have hne' : ∃ j, (idx j).val ≠ (b j).val := by
            by_contra hall; push Not at hall
            apply hne; funext j; apply Fin.ext
            simp only [b₀, Fin.val_cast]; exact (hall j).symm
          rcases hne' with ⟨j, hj⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
        · intro h; exact absurd (Finset.mem_univ b₀) h
    calc
      F (sumSameDims D (T :: rest)) = F (ordinarySum hsame) := F.map_equiv heq
      _ ≤ F T + F (sumSameDims D rest) := F.map_ordinarySum_le hsame
      _ ≤ F T + (rest.map F).sum := by linarith [ih hrest]
      _ = ((T :: rest).map F).sum := by simp

end SumList

section UEqTensor

variable (k : Type*) [Field k]

/-- The `r`-party equal-bipartite-cut tensor `U_eq(r, d)` on `Fin r` with local dimension `d + 1`:
`U_eq(r, d) = ∑_{a < b} ∑_{j=1}^{d-1} e_j^(a) e_j^(b) e_0^rest + ∑_a e_d^(a) e_0^rest`. -/
def uEq (r d : ℕ) : SiteTensor k (Fin r) where
  dims _ := d + 1
  coeff idx :=
    if (∃ a b : Fin r, a < b ∧ 1 ≤ (idx a).val ∧ (idx a).val < d ∧
          (idx b).val = (idx a).val ∧ ∀ c : Fin r, c ≠ a → c ≠ b → (idx c).val = 0) ∨
       (∃ a : Fin r, (idx a).val = d ∧ ∀ c : Fin r, c ≠ a → (idx c).val = 0)
    then 1 else 0

/-- Helper: single pair-wire summand `W_{ab}` of `U_eq(r, d)` in ambient dimensions `const (d + 1)`. -/
def uEqPairTerm (r d : ℕ) (a b : Fin r) : SiteTensor k (Fin r) where
  dims _ := d + 1
  coeff idx :=
    if 1 ≤ (idx a).val ∧ (idx a).val < d ∧ (idx b).val = (idx a).val ∧
       ∀ c : Fin r, c ≠ a → c ≠ b → (idx c).val = 0
    then 1 else 0

/-- Helper: single site-`a` simple summand `S_a = e_d^(a) ⊗ e_0^rest` of `U_eq(r, d)`. -/
def uEqSingleTerm (r d : ℕ) (a : Fin r) : SiteTensor k (Fin r) where
  dims _ := d + 1
  coeff idx :=
    if (idx a).val = d ∧ ∀ c : Fin r, c ≠ a → (idx c).val = 0
    then 1 else 0

theorem uEq_not_isZero {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) : ¬ (uEq k r d).IsZero := by
  intro hz
  let a₀ : Fin r := ⟨0, hr⟩
  let idx₀ : Fin r → Fin (d + 1) := fun c =>
    if c = a₀ then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.succ_pos d⟩
  have h1 : (uEq k r d).coeff idx₀ = 1 := by
    simp only [uEq]
    rw [if_pos]
    right
    refine ⟨a₀, by simp [idx₀], fun c hc => by simp [idx₀, hc]⟩
  have h0 := hz idx₀
  rw [h1] at h0
  exact one_ne_zero h0

/-- Each pair summand `uEqPairTerm k r d a b` (`a ≠ b`) restricts from the wire `E_{ab}(d - 1)`. -/
theorem uEqPairTerm_restrict_wire {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    {a b : Fin r} (hab : a ≠ b) :
    uEqPairTerm k r d a b ≤ₜ wireTensor k a b (d - 1) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine ⟨fun c out inp =>
    if c = a ∨ c = b then (if out.val = inp.val + 1 then 1 else 0)
    else (if out.val = 0 then 1 else 0), fun idx => ?_⟩
  by_cases hcond : 1 ≤ (idx a).val ∧ (idx a).val < d ∧ (idx b).val = (idx a).val ∧
      ∀ c : Fin r, c ≠ a → c ≠ b → (idx c).val = 0
  · have hLHS : (uEqPairTerm k r d a b).coeff idx = 1 := by
      simp only [uEqPairTerm]; exact if_pos hcond
    rw [hLHS]
    let r₀ : Fin (d - 1) := ⟨(idx a).val - 1, by omega⟩
    let i'₀ : ∀ c : Fin r, Fin ((wireTensor k a b (d - 1)).dims c) :=
      ghzIdx k ({a, b} : Finset (Fin r)) r₀
    symm
    rw [Finset.sum_eq_single i'₀]
    · have hprod : (∏ c : Fin r,
          if c = a ∨ c = b then (if (idx c).val = (i'₀ c).val + 1 then (1 : k) else 0)
          else (if (idx c).val = 0 then 1 else 0)) = 1 := by
        refine Finset.prod_eq_one fun c _ => ?_
        by_cases hca : c = a
        · subst hca; simp only [true_or, ↓reduceIte, i'₀]
          rw [ghzIdx_val_of_mem r₀ (by simp)]
          dsimp [r₀]; rw [if_pos (by omega)]
        · by_cases hcb : c = b
          · subst hcb; simp only [or_true, ↓reduceIte, i'₀]
            rw [ghzIdx_val_of_mem r₀ (by simp)]
            dsimp [r₀]; rw [if_pos (by omega)]
          · simp only [hca, hcb, or_self, ↓reduceIte, hcond.2.2.2 c hca hcb]
      have hRHS : (wireTensor k a b (d - 1)).coeff i'₀ = 1 := ghzTensor_coeff_ghzIdx {a, b} r₀
      rw [hprod, hRHS, one_mul]
    · intro i' _ hne
      by_cases hvalid : (wireTensor k a b (d - 1)).coeff i' = 0
      · rw [hvalid, mul_zero]
      · simp only [wireTensor, ghzTensor] at hvalid
        have hex : ∃ r' : Fin (d - 1), ∀ c ∈ ({a, b} : Finset (Fin r)), (i' c).val = r'.val := by
          by_contra hc; rw [if_neg hc] at hvalid; exact hvalid rfl
        rcases hex with ⟨r', hr'⟩
        by_cases hrr' : r' = r₀
        · subst hrr'
          exfalso; apply hne; funext c; apply Fin.ext
          by_cases hc : c ∈ ({a, b} : Finset (Fin r))
          · dsimp only [i'₀]; rw [ghzIdx_val_of_mem r₀ hc]; exact hr' c hc
          · have hlt : (i' c).val < 1 := by simpa [wireTensor, ghzTensor, hc] using (i' c).isLt
            dsimp only [i'₀]; rw [ghzIdx_val_of_not_mem r₀ hc]; omega
        · have hbad : (idx a).val ≠ (i' a).val + 1 := by
            rw [hr' a (by simp)]
            intro heq; apply hrr'; apply Fin.ext; dsimp [r₀]; omega
          rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hbad]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i'₀) h
  · have hLHS : (uEqPairTerm k r d a b).coeff idx = 0 := by
      simp only [uEqPairTerm]; exact if_neg hcond
    rw [hLHS]
    symm
    refine Finset.sum_eq_zero fun i' _ => ?_
    by_cases hvalid : (wireTensor k a b (d - 1)).coeff i' = 0
    · rw [hvalid, mul_zero]
    · simp only [wireTensor, ghzTensor] at hvalid
      have hex : ∃ r' : Fin (d - 1), ∀ c ∈ ({a, b} : Finset (Fin r)), (i' c).val = r'.val := by
        by_contra hc; rw [if_neg hc] at hvalid; exact hvalid rfl
      rcases hex with ⟨r', hr'⟩
      by_cases ha_ok : (idx a).val = r'.val + 1
      · by_cases hb_ok : (idx b).val = r'.val + 1
        · have hex_bad : ∃ c : Fin r, c ≠ a ∧ c ≠ b ∧ (idx c).val ≠ 0 := by
            by_contra hall; push Not at hall
            exact hcond ⟨by omega, by have := r'.isLt; omega, by omega, hall⟩
          rcases hex_bad with ⟨c, hca, hcb, hc0⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hca, hcb, hc0]), zero_mul]
        · have hbad : (idx b).val ≠ (i' b).val + 1 := by rw [hr' b (by simp)]; exact hb_ok
          rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hbad]), zero_mul]
      · have hbad : (idx a).val ≠ (i' a).val + 1 := by rw [hr' a (by simp)]; exact ha_ok
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hbad]), zero_mul]

/-- Each single-site summand `uEqSingleTerm k r d a` is rank-1, hence restricts from `one`. -/
theorem uEqSingleTerm_restrict_one {r d : ℕ} (a : Fin r) :
    uEqSingleTerm k r d a ≤ₜ SiteTensor.one := by
  refine ⟨fun c out _ =>
    if c = a then (if out.val = d then 1 else 0)
    else (if out.val = 0 then 1 else 0), fun idx => ?_⟩
  let u0 : ∀ c : Fin r, Fin ((SiteTensor.one : SiteTensor k (Fin r)).dims c) :=
    fun _ => ⟨0, Nat.one_pos⟩
  rw [Finset.sum_eq_single u0]
  · simp only [SiteTensor.one, mul_one, uEqSingleTerm]
    by_cases hc : (idx a).val = d ∧ ∀ c : Fin r, c ≠ a → (idx c).val = 0
    · rw [if_pos hc]
      symm
      refine Finset.prod_eq_one fun c _ => ?_
      by_cases hca : c = a
      · subst hca; simp [hc.1]
      · simp [hca, hc.2 c hca]
    · rw [if_neg hc]
      symm
      by_cases ha : (idx a).val = d
      · have hex : ∃ c, c ≠ a ∧ (idx c).val ≠ 0 := by
          by_contra hall; push Not at hall; exact hc ⟨ha, hall⟩
        rcases hex with ⟨c, hca, hc0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hca, hc0])
      · exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
  · intro i' _ hne
    exfalso; apply hne; funext c; apply Fin.ext
    have hlt : (i' c).val < 1 := (i' c).isLt
    dsimp [u0]; omega
  · intro h; exact absurd (Finset.mem_univ u0) h

/-- **Exact Bipartite Cut-Rank Theorem**: For EVERY `r ≥ 2`, `d ≥ 2`, EVERY field `k`, and EVERY
nontrivial bipartition cut `cut : Fin r → Bool`, the flattening rank of `U_eq(r, d)` equals `d + 1`
— 100% identical to `GHZ_r(d + 1)` across ALL `2^(r-1) - 1` cuts! -/
theorem uEq_flatteningRank_eq {r d : ℕ} (hd : 2 ≤ d)
    (cut : Fin r → Bool) (hT : ∃ a, cut a = true) (hF : ∃ b, cut b = false) :
    (flattenMatrix cut (uEq k r d)).rank = d + 1 := by
  rcases hT with ⟨a₀, ha₀⟩
  rcases hF with ⟨b₀, hb₀⟩
  have hab₀ : a₀ ≠ b₀ := by intro heq; rw [heq, hb₀] at ha₀; exact Bool.noConfusion ha₀
  apply le_antisymm
  · -- UPPER BOUND: Explicit rank-(d+1) factorization `flattenMatrix cut (uEq k r d) = L * R`!
    -- Index `t : Fin (d + 1)`:
    --   `t = 0`: `e_all0^L ⊗ w^R` (all terms supported solely on the `false` side)
    --   `t = d`: `w^L ⊗ e_all0^R` (all terms supported solely on the `true` side)
    --   `1 ≤ t < d`: `u_t ⊗ v_t` (cross-cut pair terms with shared label `t`)
    let L : Matrix (LeftIdx (uEq k r d) cut) (Fin (d + 1)) k := fun row t =>
      if t.val = 0 then
        if ∀ j : {j : Fin r // cut j = true}, (row j).val = 0 then 1 else 0
      else if t.val = d then
        if (∃ a b : {j : Fin r // cut j = true}, a.val < b.val ∧
              1 ≤ (row a).val ∧ (row a).val < d ∧ (row b).val = (row a).val ∧
              ∀ c : {j : Fin r // cut j = true}, c ≠ a → c ≠ b → (row c).val = 0) ∨
           (∃ a : {j : Fin r // cut j = true}, (row a).val = d ∧
              ∀ c : {j : Fin r // cut j = true}, c ≠ a → (row c).val = 0)
        then 1 else 0
      else
        if ∃ a : {j : Fin r // cut j = true}, (row a).val = t.val ∧
             ∀ c : {j : Fin r // cut j = true}, c ≠ a → (row c).val = 0
        then 1 else 0
    let R : Matrix (Fin (d + 1)) (RightIdx (uEq k r d) cut) k := fun t col =>
      if t.val = 0 then
        if (∃ a b : {j : Fin r // cut j = false}, a.val < b.val ∧
              1 ≤ (col a).val ∧ (col a).val < d ∧ (col b).val = (col a).val ∧
              ∀ c : {j : Fin r // cut j = false}, c ≠ a → c ≠ b → (col c).val = 0) ∨
           (∃ a : {j : Fin r // cut j = false}, (col a).val = d ∧
              ∀ c : {j : Fin r // cut j = false}, c ≠ a → (col c).val = 0)
        then 1 else 0
      else if t.val = d then
        if ∀ j : {j : Fin r // cut j = false}, (col j).val = 0 then 1 else 0
      else
        if ∃ b : {j : Fin r // cut j = false}, (col b).val = t.val ∧
             ∀ c : {j : Fin r // cut j = false}, c ≠ b → (col c).val = 0
        then 1 else 0
    have hfac : flattenMatrix cut (uEq k r d) = L * R := by
      ext row col
      simp only [flattenMatrix, Matrix.mul_apply]
      let idx := (splitIdxEquiv (uEq k r d) cut).symm (row, col)
      have hidx_T : ∀ j : {j : Fin r // cut j = true}, idx j.val = row j := fun j => by
        simp [idx, splitIdxEquiv, j.property]
      have hidx_F : ∀ j : {j : Fin r // cut j = false}, idx j.val = col j := fun j => by
        have hf : cut j.val ≠ true := by simp [j.property]
        simp [idx, splitIdxEquiv, hf]
      -- Note at most ONE `t : Fin (d + 1)` can have `L row t ≠ 0`!
      -- Because `t = 0` requires all `row = 0`; `t = d` requires either two coords in [1,d-1] or one = d;
      -- `1 ≤ t < d` requires a UNIQUE nonzero coord equal to `t`.
      have hLR_disj : ∀ t₁ t₂ : Fin (d + 1), L row t₁ ≠ 0 → L row t₂ ≠ 0 → t₁ = t₂ := by
        intro t₁ t₂ h1 h2
        apply Fin.ext
        by_cases ht10 : t₁.val = 0
        · simp only [L, ht10, ↓reduceIte] at h1
          have hrow0 : ∀ j, (row j).val = 0 := by by_contra hc; rw [if_neg hc] at h1; exact h1 rfl
          by_cases ht20 : t₂.val = 0
          · omega
          · by_cases ht2d : t₂.val = d
            · simp only [L, ht20, ht2d, show d ≠ 0 by omega, ↓reduceIte] at h2
              have : False := by
                by_contra _
                have hex : (∃ a b : {j : Fin r // cut j = true}, a.val < b.val ∧
                    1 ≤ (row a).val ∧ (row a).val < d ∧ (row b).val = (row a).val ∧
                    ∀ c, c ≠ a → c ≠ b → (row c).val = 0) ∨
                    (∃ a : {j : Fin r // cut j = true}, (row a).val = d ∧
                    ∀ c, c ≠ a → (row c).val = 0) := by
                  by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
                rcases hex with ⟨a, _, _, hge, _, _, _⟩ | ⟨a, ha, _⟩
                · have := hrow0 a; omega
                · have := hrow0 a; omega
              exact this.elim
            · simp only [L, ht20, ht2d, ↓reduceIte] at h2
              have hex : ∃ a : {j : Fin r // cut j = true}, (row a).val = t₂.val ∧
                  ∀ c, c ≠ a → (row c).val = 0 := by
                by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
              rcases hex with ⟨a, ha, _⟩
              have := hrow0 a; omega
        · by_cases ht1d : t₁.val = d
          · simp only [L, ht10, ht1d, show d ≠ 0 by omega, ↓reduceIte] at h1
            have hex1 : (∃ a b : {j : Fin r // cut j = true}, a.val < b.val ∧
                1 ≤ (row a).val ∧ (row a).val < d ∧ (row b).val = (row a).val ∧
                ∀ c, c ≠ a → c ≠ b → (row c).val = 0) ∨
                (∃ a : {j : Fin r // cut j = true}, (row a).val = d ∧
                ∀ c, c ≠ a → (row c).val = 0) := by
              by_contra hc; rw [if_neg hc] at h1; exact h1 rfl
            by_cases ht20 : t₂.val = 0
            · simp only [L, ht20, ↓reduceIte] at h2
              have hrow0 : ∀ j, (row j).val = 0 := by by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
              rcases hex1 with ⟨a, _, _, hge, _, _, _⟩ | ⟨a, ha, _⟩ <;> (have := hrow0 a; omega)
            · by_cases ht2d : t₂.val = d
              · omega
              · simp only [L, ht20, ht2d, ↓reduceIte] at h2
                have hex2 : ∃ a : {j : Fin r // cut j = true}, (row a).val = t₂.val ∧
                    ∀ c, c ≠ a → (row c).val = 0 := by
                  by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
                rcases hex2 with ⟨x, hx, hx0⟩
                rcases hex1 with ⟨a, b, hab, hge, hlt, heqab, _⟩ | ⟨a, ha, _⟩
                · by_cases hxa : x = a
                  · have hxb : b ≠ x := fun h => ne_of_lt hab (by rw [h, hxa])
                    have := hx0 b hxb; omega
                  · have := hx0 a (Ne.symm hxa); omega
                · by_cases hxa : x = a
                  · subst hxa; omega
                  · have := hx0 a (Ne.symm hxa); omega
          · simp only [L, ht10, ht1d, ↓reduceIte] at h1
            have hex1 : ∃ a : {j : Fin r // cut j = true}, (row a).val = t₁.val ∧
                ∀ c, c ≠ a → (row c).val = 0 := by
              by_contra hc; rw [if_neg hc] at h1; exact h1 rfl
            rcases hex1 with ⟨x, hx, hx0⟩
            by_cases ht20 : t₂.val = 0
            · simp only [L, ht20, ↓reduceIte] at h2
              have hrow0 : ∀ j, (row j).val = 0 := by by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
              have := hrow0 x; omega
            · by_cases ht2d : t₂.val = d
              · simp only [L, ht20, ht2d, show d ≠ 0 by omega, ↓reduceIte] at h2
                have hex2 : (∃ a b : {j : Fin r // cut j = true}, a.val < b.val ∧
                    1 ≤ (row a).val ∧ (row a).val < d ∧ (row b).val = (row a).val ∧
                    ∀ c, c ≠ a → c ≠ b → (row c).val = 0) ∨
                    (∃ a : {j : Fin r // cut j = true}, (row a).val = d ∧
                    ∀ c, c ≠ a → (row c).val = 0) := by
                  by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
                rcases hex2 with ⟨a, b, hab, hge, hlt, heqab, _⟩ | ⟨a, ha, _⟩
                · by_cases hxa : x = a
                  · have hxb : b ≠ x := fun h => ne_of_lt hab (by rw [h, hxa])
                    have := hx0 b hxb; omega
                  · have := hx0 a (Ne.symm hxa); omega
                · by_cases hxa : x = a
                  · subst hxa; omega
                  · have := hx0 a (Ne.symm hxa); omega
              · simp only [L, ht20, ht2d, ↓reduceIte] at h2
                have hex2 : ∃ a : {j : Fin r // cut j = true}, (row a).val = t₂.val ∧
                    ∀ c, c ≠ a → (row c).val = 0 := by
                  by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
                rcases hex2 with ⟨y, hy, hy0⟩
                by_cases hxy : x = y
                · subst hxy; omega
                · have := hx0 y (Ne.symm hxy); omega
      -- Now match `(uEq k r d).coeff idx` with `∑ t, L row t * R t col`!
      by_cases hex : ∃ t : Fin (d + 1), L row t = 1 ∧ R t col = 1
      · rcases hex with ⟨t₀, hLt₀, hRt₀⟩
        have hRHS : (∑ t : Fin (d + 1), L row t * R t col) = 1 := by
          rw [Finset.sum_eq_single t₀]
          · rw [hLt₀, hRt₀, one_mul]
          · intro t _ hne
            have hL0 : L row t = 0 := by
              by_contra hnz
              exact hne (hLR_disj t t₀ hnz (by rw [hLt₀]; exact one_ne_zero))
            rw [hL0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ t₀) h
        change (uEq k r d).coeff idx = ∑ t : Fin (d + 1), L row t * R t col
        rw [hRHS]
        simp only [uEq]
        rw [if_pos]
        by_cases ht0 : t₀.val = 0
        · simp only [L, R, ht0, ↓reduceIte] at hLt₀ hRt₀
          have hrow0 : ∀ j : {j : Fin r // cut j = true}, (row j).val = 0 := by
            by_contra hc; rw [if_neg hc] at hLt₀; exact zero_ne_one hLt₀
          have hcol : (∃ a b : {j : Fin r // cut j = false}, a.val < b.val ∧
              1 ≤ (col a).val ∧ (col a).val < d ∧ (col b).val = (col a).val ∧
              ∀ c, c ≠ a → c ≠ b → (col c).val = 0) ∨
              (∃ a : {j : Fin r // cut j = false}, (col a).val = d ∧
              ∀ c, c ≠ a → (col c).val = 0) := by
            by_contra hc; rw [if_neg hc] at hRt₀; exact zero_ne_one hRt₀
          rcases hcol with ⟨a, b, hab, hge, hlt, heqab, hrest⟩ | ⟨a, ha, hrest⟩
          · left; refine ⟨a.val, b.val, hab, ?_, ?_, ?_, ?_⟩
            · rw [hidx_F a]; exact hge
            · rw [hidx_F a]; exact hlt
            · rw [hidx_F b, hidx_F a]; exact heqab
            · intro c hca hcb
              by_cases hct : cut c = true
              · rw [hidx_T ⟨c, hct⟩]; exact hrow0 ⟨c, hct⟩
              · have hcf : cut c = false := Bool.eq_false_iff.mpr hct
                rw [hidx_F ⟨c, hcf⟩]
                exact hrest ⟨c, hcf⟩ (fun h => hca (congrArg Subtype.val h))
                  (fun h => hcb (congrArg Subtype.val h))
          · right; refine ⟨a.val, ?_, ?_⟩
            · rw [hidx_F a]; exact ha
            · intro c hca
              by_cases hct : cut c = true
              · rw [hidx_T ⟨c, hct⟩]; exact hrow0 ⟨c, hct⟩
              · have hcf : cut c = false := Bool.eq_false_iff.mpr hct
                rw [hidx_F ⟨c, hcf⟩]
                exact hrest ⟨c, hcf⟩ (fun h => hca (congrArg Subtype.val h))
        · by_cases htd : t₀.val = d
          · simp only [L, R, ht0, htd, show d ≠ 0 by omega, ↓reduceIte] at hLt₀ hRt₀
            have hcol0 : ∀ j : {j : Fin r // cut j = false}, (col j).val = 0 := by
              by_contra hc; rw [if_neg hc] at hRt₀; exact zero_ne_one hRt₀
            have hrow : (∃ a b : {j : Fin r // cut j = true}, a.val < b.val ∧
                1 ≤ (row a).val ∧ (row a).val < d ∧ (row b).val = (row a).val ∧
                ∀ c, c ≠ a → c ≠ b → (row c).val = 0) ∨
                (∃ a : {j : Fin r // cut j = true}, (row a).val = d ∧
                ∀ c, c ≠ a → (row c).val = 0) := by
              by_contra hc; rw [if_neg hc] at hLt₀; exact zero_ne_one hLt₀
            rcases hrow with ⟨a, b, hab, hge, hlt, heqab, hrest⟩ | ⟨a, ha, hrest⟩
            · left; refine ⟨a.val, b.val, hab, ?_, ?_, ?_, ?_⟩
              · rw [hidx_T a]; exact hge
              · rw [hidx_T a]; exact hlt
              · rw [hidx_T b, hidx_T a]; exact heqab
              · intro c hca hcb
                by_cases hct : cut c = true
                · rw [hidx_T ⟨c, hct⟩]
                  exact hrest ⟨c, hct⟩ (fun h => hca (congrArg Subtype.val h))
                    (fun h => hcb (congrArg Subtype.val h))
                · have hcf : cut c = false := Bool.eq_false_iff.mpr hct
                  rw [hidx_F ⟨c, hcf⟩]; exact hcol0 ⟨c, hcf⟩
            · right; refine ⟨a.val, ?_, ?_⟩
              · rw [hidx_T a]; exact ha
              · intro c hca
                by_cases hct : cut c = true
                · rw [hidx_T ⟨c, hct⟩]
                  exact hrest ⟨c, hct⟩ (fun h => hca (congrArg Subtype.val h))
                · have hcf : cut c = false := Bool.eq_false_iff.mpr hct
                  rw [hidx_F ⟨c, hcf⟩]; exact hcol0 ⟨c, hcf⟩
          · simp only [L, R, ht0, htd, ↓reduceIte] at hLt₀ hRt₀
            have hrow : ∃ a : {j : Fin r // cut j = true}, (row a).val = t₀.val ∧
                ∀ c, c ≠ a → (row c).val = 0 := by
              by_contra hc; rw [if_neg hc] at hLt₀; exact zero_ne_one hLt₀
            have hcol : ∃ b : {j : Fin r // cut j = false}, (col b).val = t₀.val ∧
                ∀ c, c ≠ b → (col c).val = 0 := by
              by_contra hc; rw [if_neg hc] at hRt₀; exact zero_ne_one hRt₀
            rcases hrow with ⟨a, ha, hrestA⟩
            rcases hcol with ⟨b, hb, hrestB⟩
            have hneab : a.val ≠ b.val := by
              intro h; have := a.property; rw [h, b.property] at this; exact Bool.noConfusion this
            have hlt_t : t₀.val < d := by have := t₀.isLt; omega
            have hge_t : 1 ≤ t₀.val := by omega
            left
            rcases lt_or_gt_of_ne hneab with hltab | hgtab
            · refine ⟨a.val, b.val, hltab, ?_, ?_, ?_, ?_⟩
              · rw [hidx_T a]; omega
              · rw [hidx_T a]; omega
              · rw [hidx_F b, hidx_T a]; omega
              · intro c hca hcb
                by_cases hct : cut c = true
                · rw [hidx_T ⟨c, hct⟩]; exact hrestA ⟨c, hct⟩ (fun h => hca (congrArg Subtype.val h))
                · have hcf : cut c = false := Bool.eq_false_iff.mpr hct
                  rw [hidx_F ⟨c, hcf⟩]; exact hrestB ⟨c, hcf⟩ (fun h => hcb (congrArg Subtype.val h))
            · refine ⟨b.val, a.val, hgtab, ?_, ?_, ?_, ?_⟩
              · rw [hidx_F b]; omega
              · rw [hidx_F b]; omega
              · rw [hidx_T a, hidx_F b]; omega
              · intro c hcb hca
                by_cases hct : cut c = true
                · rw [hidx_T ⟨c, hct⟩]; exact hrestA ⟨c, hct⟩ (fun h => hca (congrArg Subtype.val h))
                · have hcf : cut c = false := Bool.eq_false_iff.mpr hct
                  rw [hidx_F ⟨c, hcf⟩]; exact hrestB ⟨c, hcf⟩ (fun h => hcb (congrArg Subtype.val h))
      · -- No `t` has both `L row t = 1` and `R t col = 1`!
        have hRHS : (∑ t : Fin (d + 1), L row t * R t col) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hL01 : L row t = 0 ∨ L row t = 1 := by
            dsimp only [L]; split_ifs <;> simp
          have hR01 : R t col = 0 ∨ R t col = 1 := by
            dsimp only [R]; split_ifs <;> simp
          rcases hL01 with hL0 | hL1
          · rw [hL0, zero_mul]
          · rcases hR01 with hR0 | hR1
            · rw [hR0, mul_zero]
            · exact absurd ⟨t, hL1, hR1⟩ hex
        change (uEq k r d).coeff idx = ∑ t : Fin (d + 1), L row t * R t col
        rw [hRHS]
        simp only [uEq]
        rw [if_neg]
        rintro (⟨a, b, hab, hge, hlt, heqab, hrest⟩ | ⟨a, ha, hrest⟩)
        · by_cases hca : cut a = true
          · by_cases hcb : cut b = true
            · apply hex; refine ⟨⟨d, Nat.lt_succ_self d⟩, ?_, ?_⟩
              · simp only [L, Nat.ne_of_gt (by omega : 0 < d), ↓reduceIte]
                rw [if_pos]; left
                refine ⟨⟨a, hca⟩, ⟨b, hcb⟩, hab, by rw [← hidx_T ⟨a, hca⟩]; exact hge,
                  by rw [← hidx_T ⟨a, hca⟩]; exact hlt,
                  by rw [← hidx_T ⟨b, hcb⟩, ← hidx_T ⟨a, hca⟩]; exact heqab,
                  fun c hc1 hc2 => by
                    rw [← hidx_T c]
                    exact hrest c.val (fun h => hc1 (Subtype.ext h)) (fun h => hc2 (Subtype.ext h))⟩
              · simp only [R, Nat.ne_of_gt (by omega : 0 < d), ↓reduceIte]
                rw [if_pos]
                intro j
                rw [← hidx_F j]
                exact hrest j.val (fun h => by have := j.property; rw [h, hca] at this; exact Bool.noConfusion this)
                  (fun h => by have := j.property; rw [h, hcb] at this; exact Bool.noConfusion this)
            · have hcbF : cut b = false := Bool.eq_false_iff.mpr hcb
              let t₀ : Fin (d + 1) := ⟨(idx a).val, by omega⟩
              apply hex; refine ⟨t₀, ?_, ?_⟩
              · simp only [L, show t₀.val ≠ 0 by dsimp [t₀]; omega,
                  show t₀.val ≠ d by dsimp [t₀]; omega, ↓reduceIte]
                rw [if_pos]
                refine ⟨⟨a, hca⟩, by rw [← hidx_T ⟨a, hca⟩], fun c hc => by
                  rw [← hidx_T c]
                  exact hrest c.val (fun h => hc (Subtype.ext h))
                    (fun h => by have := c.property; rw [h, hcbF] at this; exact Bool.noConfusion this)⟩
              · simp only [R, show t₀.val ≠ 0 by dsimp [t₀]; omega,
                  show t₀.val ≠ d by dsimp [t₀]; omega, ↓reduceIte]
                rw [if_pos]
                refine ⟨⟨b, hcbF⟩, by rw [← hidx_F ⟨b, hcbF⟩]; exact heqab, fun c hc => by
                  rw [← hidx_F c]
                  exact hrest c.val
                    (fun h => by have := c.property; rw [h, hca] at this; exact Bool.noConfusion this)
                    (fun h => hc (Subtype.ext h))⟩
          · have hcaF : cut a = false := Bool.eq_false_iff.mpr hca
            by_cases hcb : cut b = true
            · let t₀ : Fin (d + 1) := ⟨(idx a).val, by omega⟩
              apply hex; refine ⟨t₀, ?_, ?_⟩
              · simp only [L, show t₀.val ≠ 0 by dsimp [t₀]; omega,
                  show t₀.val ≠ d by dsimp [t₀]; omega, ↓reduceIte]
                rw [if_pos]
                refine ⟨⟨b, hcb⟩, by rw [← hidx_T ⟨b, hcb⟩]; exact heqab, fun c hc => by
                  rw [← hidx_T c]
                  exact hrest c.val
                    (fun h => by have := c.property; rw [h, hcaF] at this; exact Bool.noConfusion this)
                    (fun h => hc (Subtype.ext h))⟩
              · simp only [R, show t₀.val ≠ 0 by dsimp [t₀]; omega,
                  show t₀.val ≠ d by dsimp [t₀]; omega, ↓reduceIte]
                rw [if_pos]
                refine ⟨⟨a, hcaF⟩, by rw [← hidx_F ⟨a, hcaF⟩], fun c hc => by
                  rw [← hidx_F c]
                  exact hrest c.val (fun h => hc (Subtype.ext h))
                    (fun h => by have := c.property; rw [h, hcb] at this; exact Bool.noConfusion this)⟩
            · have hcbF : cut b = false := Bool.eq_false_iff.mpr hcb
              apply hex; refine ⟨⟨0, Nat.succ_pos d⟩, ?_, ?_⟩
              · simp only [L, ↓reduceIte]
                rw [if_pos]; intro j; rw [← hidx_T j]
                exact hrest j.val
                  (fun h => by have := j.property; rw [h, hcaF] at this; exact Bool.noConfusion this)
                  (fun h => by have := j.property; rw [h, hcbF] at this; exact Bool.noConfusion this)
              · simp only [R, ↓reduceIte]
                rw [if_pos]; left
                refine ⟨⟨a, hcaF⟩, ⟨b, hcbF⟩, hab, by rw [← hidx_F ⟨a, hcaF⟩]; exact hge,
                  by rw [← hidx_F ⟨a, hcaF⟩]; exact hlt,
                  by rw [← hidx_F ⟨b, hcbF⟩, ← hidx_F ⟨a, hcaF⟩]; exact heqab,
                  fun c hc1 hc2 => by
                    rw [← hidx_F c]
                    exact hrest c.val (fun h => hc1 (Subtype.ext h)) (fun h => hc2 (Subtype.ext h))⟩
        · by_cases hca : cut a = true
          · apply hex; refine ⟨⟨d, Nat.lt_succ_self d⟩, ?_, ?_⟩
            · simp only [L, Nat.ne_of_gt (by omega : 0 < d), ↓reduceIte]
              rw [if_pos]; right
              refine ⟨⟨a, hca⟩, by rw [← hidx_T ⟨a, hca⟩]; exact ha, fun c hc => by
                rw [← hidx_T c]; exact hrest c.val (fun h => hc (Subtype.ext h))⟩
            · simp only [R, Nat.ne_of_gt (by omega : 0 < d), ↓reduceIte]
              rw [if_pos]; intro j; rw [← hidx_F j]
              exact hrest j.val
                (fun h => by have := j.property; rw [h, hca] at this; exact Bool.noConfusion this)
          · have hcaF : cut a = false := Bool.eq_false_iff.mpr hca
            apply hex; refine ⟨⟨0, Nat.succ_pos d⟩, ?_, ?_⟩
            · simp only [L, ↓reduceIte]
              rw [if_pos]; intro j; rw [← hidx_T j]
              exact hrest j.val
                (fun h => by have := j.property; rw [h, hcaF] at this; exact Bool.noConfusion this)
            · simp only [R, ↓reduceIte]
              rw [if_pos]; right
              refine ⟨⟨a, hcaF⟩, by rw [← hidx_F ⟨a, hcaF⟩]; exact ha, fun c hc => by
                rw [← hidx_F c]; exact hrest c.val (fun h => hc (Subtype.ext h))⟩
    rw [hfac]
    calc
      (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card (Fin (d + 1)) := Matrix.rank_le_card_width L
      _ = d + 1 := Fintype.card_fin (d + 1)
  · -- LOWER BOUND: Explicit `(d + 1) × (d + 1)` identity submatrix using witness sites `a₀, b₀`!
    let fL : Fin (d + 1) → LeftIdx (uEq k r d) cut := fun s j =>
      if j.val = a₀ then s else ⟨0, Nat.succ_pos d⟩
    let fR : Fin (d + 1) → RightIdx (uEq k r d) cut := fun t j =>
      if j.val = b₀ then
        (if t.val = 0 then ⟨d, Nat.lt_succ_self d⟩
         else if t.val = d then ⟨0, Nat.succ_pos d⟩
         else t)
      else ⟨0, Nat.succ_pos d⟩
    have hI : (flattenMatrix cut (uEq k r d)).submatrix fL fR =
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) k) := by
      ext s t
      let idx := (splitIdxEquiv (uEq k r d) cut).symm (fL s, fR t)
      have ha_val : (idx a₀).val = s.val := by
        dsimp only [idx]; rw [splitIdxEquiv_symm_of_true _ cut (fL s) (fR t) ha₀]; simp [fL]
      have hb_val : (idx b₀).val =
          if t.val = 0 then d else if t.val = d then 0 else t.val := by
        dsimp only [idx]; rw [splitIdxEquiv_symm_of_false _ cut (fL s) (fR t) hb₀]
        dsimp only [fR]; rw [if_pos rfl]
        by_cases ht0 : t.val = 0
        · simp [ht0]
        · by_cases htd : t.val = d
          · simp [ht0, htd, show d ≠ 0 by omega]
          · simp [ht0, htd]
      have hother : ∀ c : Fin r, c ≠ a₀ → c ≠ b₀ → (idx c).val = 0 := by
        intro c hca hcb
        cases hct : cut c
        · dsimp only [idx]; rw [splitIdxEquiv_symm_of_false _ cut (fL s) (fR t) hct]; simp [fR, hcb]
        · dsimp only [idx]; rw [splitIdxEquiv_symm_of_true _ cut (fL s) (fR t) hct]; simp [fL, hca]
      change (uEq k r d).coeff idx = if s = t then 1 else 0
      simp only [uEq]
      by_cases hst : s = t
      · subst hst
        rw [if_pos, if_pos rfl]
        by_cases hs0 : s.val = 0
        · right
          refine ⟨b₀, by rw [hb_val, if_pos hs0], fun c hcb => ?_⟩
          by_cases hca : c = a₀
          · subst hca; rw [ha_val, hs0]
          · exact hother c hca hcb
        · by_cases hsd : s.val = d
          · right
            refine ⟨a₀, by rw [ha_val, hsd], fun c hca => ?_⟩
            by_cases hcb : c = b₀
            · subst hcb; rw [hb_val, if_neg hs0, if_pos hsd]
            · exact hother c hca hcb
          · left
            have hlt : s.val < d := by have := s.isLt; omega
            rcases lt_or_gt_of_ne hab₀ with hltab | hgtab
            · refine ⟨a₀, b₀, hltab, by omega, by omega, by rw [hb_val, if_neg hs0, if_neg hsd, ha_val],
                hother⟩
            · refine ⟨b₀, a₀, hgtab, by rw [hb_val, if_neg hs0, if_neg hsd]; omega,
                by rw [hb_val, if_neg hs0, if_neg hsd]; omega,
                by rw [hb_val, if_neg hs0, if_neg hsd, ha_val],
                fun c hcb hca => hother c hca hcb⟩
      · rw [if_neg, if_neg hst]
        have hsne : s.val ≠ t.val := fun h => hst (Fin.ext h)
        rintro (⟨a, b, hab, hge, hlt, heqab, hrest⟩ | ⟨a, ha, hrest⟩)
        · -- Both `a` and `b` have nonzero values, so `{a, b} = {a₀, b₀}`!
          have ha_in : a = a₀ ∨ a = b₀ := by
            by_contra hc; push Not at hc; have := hother a hc.1 hc.2; omega
          have hb_in : b = a₀ ∨ b = b₀ := by
            by_contra hc; push Not at hc; have := hother b hc.1 hc.2; omega
          have hne_ab : a ≠ b := ne_of_lt hab
          rcases ha_in with rfl | rfl
          · rcases hb_in with rfl | rfl
            · exact hne_ab rfl
            · rw [ha_val] at hge hlt heqab
              rw [hb_val] at heqab
              by_cases ht0 : t.val = 0
              · rw [if_pos ht0] at heqab; omega
              · by_cases htd : t.val = d
                · rw [if_neg ht0, if_pos htd] at heqab; omega
                · rw [if_neg ht0, if_neg htd] at heqab; omega
          · rcases hb_in with rfl | rfl
            · rw [hb_val] at hge hlt heqab
              rw [ha_val] at heqab
              by_cases ht0 : t.val = 0
              · rw [if_pos ht0] at hge hlt heqab; omega
              · by_cases htd : t.val = d
                · rw [if_neg ht0, if_pos htd] at hge hlt heqab; omega
                · rw [if_neg ht0, if_neg htd] at hge hlt heqab; omega
            · exact hne_ab rfl
        · -- Single site `a` has value `d`, all other sites `0`.
          have ha_in : a = a₀ ∨ a = b₀ := by
            by_contra hc; push Not at hc; have := hother a hc.1 hc.2; omega
          rcases ha_in with rfl | rfl
          · have hb0 := hrest b₀ (Ne.symm hab₀)
            rw [ha_val] at ha; rw [hb_val] at hb0
            by_cases ht0 : t.val = 0
            · rw [if_pos ht0] at hb0; omega
            · by_cases htd : t.val = d
              · omega
              · rw [if_neg ht0, if_neg htd] at hb0; omega
          · have ha0 := hrest a₀ hab₀
            rw [hb_val] at ha; rw [ha_val] at ha0
            by_cases ht0 : t.val = 0
            · omega
            · by_cases htd : t.val = d
              · rw [if_neg ht0, if_pos htd] at ha; omega
              · rw [if_neg ht0, if_neg htd] at ha
                have := t.isLt; omega
    calc
      d + 1 = Fintype.card (Fin (d + 1)) := (Fintype.card_fin (d + 1)).symm
      _ = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) k).rank := (Matrix.rank_one).symm
      _ = ((flattenMatrix cut (uEq k r d)).submatrix fL fR).rank := by rw [hI]
      _ ≤ (flattenMatrix cut (uEq k r d)).rank := Matrix.rank_submatrix_le _ _ _

/-- **Universal Spectral Upper Bound on `U_eq(r, d)`**:
For EVERY Strassen spectral point `F` on `Fin r` (`r ≥ 1, d ≥ 2`),
`F (U_eq(r, d)) ≤ (∑_{a < b} F (E_{ab}(d - 1))) + r`! -/
theorem uEq_spectral_le {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    (F : SpectralPoint k (Fin r)) :
    F (uEq k r d) ≤
      (∑ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2),
        F (wireTensor k p.1 p.2 (d - 1))) + (r : ℝ) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let pairs : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.1 < p.2)
  let pairList : List (Fin r × Fin r) := pairs.toList
  let singleList : List (Fin r) := (Finset.univ : Finset (Fin r)).toList
  let Ts : List (SiteTensor k (Fin r)) :=
    (pairList.map fun p => uEqPairTerm k r d p.1 p.2) ++
    (singleList.map fun a => uEqSingleTerm k r d a)
  have hdims : ∀ T ∈ Ts, T.dims = fun _ => d + 1 := by
    intro T hT
    simp only [Ts, List.mem_append, List.mem_map] at hT
    rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  -- Prove `uEq k r d = sumSameDims (fun _ => d + 1) Ts` entrywise!
  have heq_tensor : uEq k r d = sumSameDims (fun _ => d + 1) Ts := by
    have hcoeff : ∀ idx : Fin r → Fin (d + 1),
        (uEq k r d).coeff idx = (sumSameDims (fun _ => d + 1) Ts).coeff idx := by
      intro idx
      simp only [sumSameDims, Ts, List.map_append, List.sum_append, List.map_map]
      have hpair_sum :
          (List.map ((fun T : SiteTensor k (Fin r) =>
              letI := Classical.decEq (Fin r → ℕ)
              if h : T.dims = fun _ => d + 1 then T.coeff (fun j => (idx j).cast (congrFun h.symm j)) else 0) ∘
              fun p : Fin r × Fin r => uEqPairTerm k r d p.1 p.2) pairList).sum =
          ∑ p ∈ pairs, (uEqPairTerm k r d p.1 p.2).coeff idx := by
        have h1 : (List.map ((fun T : SiteTensor k (Fin r) =>
              letI := Classical.decEq (Fin r → ℕ)
              if h : T.dims = fun _ => d + 1 then T.coeff (fun j => (idx j).cast (congrFun h.symm j)) else 0) ∘
              fun p : Fin r × Fin r => uEqPairTerm k r d p.1 p.2) pairList) =
            pairList.map (fun p => (uEqPairTerm k r d p.1 p.2).coeff idx) := by
          refine List.map_congr_left fun p _ => ?_
          simp only [Function.comp_def, uEqPairTerm, ↓reduceDIte, Fin.cast_refl, id_eq]
        rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe]
        change ((pairList : Multiset (Fin r × Fin r)).map _).sum = _
        have hcoe : (pairList : Multiset (Fin r × Fin r)) = pairs.val := Finset.coe_toList pairs
        rw [hcoe]; rfl
      have hsingle_sum :
          (List.map ((fun T : SiteTensor k (Fin r) =>
              letI := Classical.decEq (Fin r → ℕ)
              if h : T.dims = fun _ => d + 1 then T.coeff (fun j => (idx j).cast (congrFun h.symm j)) else 0) ∘
              fun a : Fin r => uEqSingleTerm k r d a) singleList).sum =
          ∑ a : Fin r, (uEqSingleTerm k r d a).coeff idx := by
        have h1 : (List.map ((fun T : SiteTensor k (Fin r) =>
              letI := Classical.decEq (Fin r → ℕ)
              if h : T.dims = fun _ => d + 1 then T.coeff (fun j => (idx j).cast (congrFun h.symm j)) else 0) ∘
              fun a : Fin r => uEqSingleTerm k r d a) singleList) =
            singleList.map (fun a => (uEqSingleTerm k r d a).coeff idx) := by
          refine List.map_congr_left fun a _ => ?_
          simp only [Function.comp_def, uEqSingleTerm, ↓reduceDIte, Fin.cast_refl, id_eq]
        rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe]
        change ((singleList : Multiset (Fin r)).map _).sum = _
        have hcoe : (singleList : Multiset (Fin r)) = (Finset.univ : Finset (Fin r)).val := Finset.coe_toList _
        rw [hcoe]; rfl
      rw [hpair_sum, hsingle_sum]
      by_cases h1 : ∃ a b : Fin r, a < b ∧ 1 ≤ (idx a).val ∧ (idx a).val < d ∧
          (idx b).val = (idx a).val ∧ ∀ c : Fin r, c ≠ a → c ≠ b → (idx c).val = 0
      · rcases h1 with ⟨a, b, hab, hge, hlt, heqab, hrest⟩
        have hLHS : (uEq k r d).coeff idx = 1 := by
          simp only [uEq]; exact if_pos (Or.inl ⟨a, b, hab, hge, hlt, heqab, hrest⟩)
        rw [hLHS]
        have hS0 : ∑ c : Fin r, (uEqSingleTerm k r d c).coeff idx = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          simp only [uEqSingleTerm]
          rw [if_neg]; rintro ⟨hc, _⟩
          by_cases hca : c = a
          · subst hca; omega
          · by_cases hcb : c = b
            · subst hcb; omega
            · have := hrest c hca hcb; omega
        have hP1 : ∑ p ∈ pairs, (uEqPairTerm k r d p.1 p.2).coeff idx = 1 := by
          have hab_mem : (a, b) ∈ pairs := by simp [pairs, hab]
          rw [Finset.sum_eq_single (a, b)]
          · simp only [uEqPairTerm]; exact if_pos ⟨hge, hlt, heqab, hrest⟩
          · intro p hp hne
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            simp only [uEqPairTerm]
            rw [if_neg]; rintro ⟨hge', _, heq', _⟩
            have h1_in : p.1 = a ∨ p.1 = b := by
              by_contra hc; push Not at hc; have := hrest p.1 hc.1 hc.2; omega
            have h2_in : p.2 = a ∨ p.2 = b := by
              by_contra hc; push Not at hc; have := hrest p.2 hc.1 hc.2; omega
            apply hne
            rcases h1_in with h1a | h1b <;> rcases h2_in with h2a | h2b
            · rw [h1a, h2a] at hp_lt; exact absurd hp_lt (lt_irrefl a)
            · exact Prod.ext h1a h2b
            · rw [h1b, h2a] at hp_lt; exact absurd (lt_trans hab hp_lt) (lt_irrefl a)
            · rw [h1b, h2b] at hp_lt; exact absurd hp_lt (lt_irrefl b)
          · intro h; exact absurd hab_mem h
        rw [hP1, hS0, add_zero]
      · by_cases h2 : ∃ a : Fin r, (idx a).val = d ∧ ∀ c : Fin r, c ≠ a → (idx c).val = 0
        · rcases h2 with ⟨a, ha, hrest⟩
          have hLHS : (uEq k r d).coeff idx = 1 := by
            simp only [uEq]; exact if_pos (Or.inr ⟨a, ha, hrest⟩)
          rw [hLHS]
          have hP0 : ∑ p ∈ pairs, (uEqPairTerm k r d p.1 p.2).coeff idx = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            simp only [uEqPairTerm]
            rw [if_neg]; rintro ⟨hge', hlt', _, _⟩
            by_cases hpa : p.1 = a
            · subst hpa; omega
            · have := hrest p.1 hpa; omega
          have hS1 : ∑ c : Fin r, (uEqSingleTerm k r d c).coeff idx = 1 := by
            rw [Finset.sum_eq_single a]
            · simp only [uEqSingleTerm]; exact if_pos ⟨ha, hrest⟩
            · intro c _ hne
              simp only [uEqSingleTerm]
              rw [if_neg]; rintro ⟨hc, _⟩
              have := hrest c hne; omega
            · intro h; exact absurd (Finset.mem_univ a) h
          rw [hP0, hS1, zero_add]
        · have hLHS : (uEq k r d).coeff idx = 0 := by
            simp only [uEq]; exact if_neg (not_or.mpr ⟨h1, h2⟩)
          rw [hLHS]
          have hP0 : ∑ p ∈ pairs, (uEqPairTerm k r d p.1 p.2).coeff idx = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            simp only [uEqPairTerm]
            rw [if_neg]; intro hc
            exact h1 ⟨p.1, p.2, hp_lt, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
          have hS0 : ∑ c : Fin r, (uEqSingleTerm k r d c).coeff idx = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            simp only [uEqSingleTerm]
            rw [if_neg]; intro hc
            exact h2 ⟨c, hc.1, hc.2⟩
          rw [hP0, hS0, add_zero]
    change SiteTensor.mk (fun _ => d + 1) (uEq k r d).coeff =
           SiteTensor.mk (fun _ => d + 1) (sumSameDims (fun _ => d + 1) Ts).coeff
    congr 1
    funext idx
    exact hcoeff idx
  rw [heq_tensor]
  refine le_trans (spectralPoint_sumSameDims_le F (fun _ => d + 1) Ts hdims) ?_
  simp only [Ts, List.map_append, List.sum_append, List.map_map]
  have h1 :
      (List.map (F.toFun ∘ fun p : Fin r × Fin r => uEqPairTerm k r d p.1 p.2) pairList).sum ≤
      ∑ p ∈ pairs, F (wireTensor k p.1 p.2 (d - 1)) := by
    have hsumR : ∑ p ∈ pairs, F (wireTensor k p.1 p.2 (d - 1)) =
        (pairList.map fun p => F (wireTensor k p.1 p.2 (d - 1))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change _ = ((pairList : Multiset (Fin r × Fin r)).map _).sum
      rw [Finset.coe_toList pairs]; rfl
    rw [hsumR]
    change (pairList.map fun p => F (uEqPairTerm k r d p.1 p.2)).sum ≤
           (pairList.map fun p => F (wireTensor k p.1 p.2 (d - 1))).sum
    refine List.sum_le_sum fun p hp => ?_
    have hpmem : p ∈ pairs := Finset.mem_toList.mp hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpmem).2
    exact F.mono (uEqPairTerm_restrict_wire k hr hd (ne_of_lt hlt))
  have h2 :
      (List.map (F.toFun ∘ fun a : Fin r => uEqSingleTerm k r d a) singleList).sum ≤ (r : ℝ) := by
    have hle : (List.map (F.toFun ∘ fun a : Fin r => uEqSingleTerm k r d a) singleList).sum ≤
        (singleList.map fun _ => (1 : ℝ)).sum := by
      refine List.sum_le_sum fun a _ => ?_
      change F (uEqSingleTerm k r d a) ≤ 1
      rw [← F.map_one]
      exact F.mono (uEqSingleTerm_restrict_one k a)
    have hcard : (singleList.map fun _ => (1 : ℝ)).sum = (r : ℝ) := by
      simp [singleList]
    linarith
  linarith

/-- **Unbounded Linear `r / 2` Separation Theorem (Beyond ALL `2^(r-1) - 1` Bipartite Cuts!)**:
For ANY `r ≥ 3`, `d ≥ 2`, ANY field `k`, and ANY Strassen spectral point `F` realizing the
`r`-star tree metric (`δ = r`, `H(E_{ab}(2)) = 2` for `a ≠ b`, `H(Δ_univ(2)) = r`):
1. Every nontrivial bipartite cut gives identical rank `d + 1` for `U_eq(r, d)` and `Δ_univ(d + 1)`.
2. `H(Δ_univ(d + 1)) = r * log₂ (d + 1)`.
3. `H(U_eq(r, d)) ≤ 2 * log₂ (d - 1) + r * log₂ (r * (r + 1) / 2)`.
Thus the ratio `H(GHZ_r) / H(U_eq) → r / 2` grows linearly and without bound in `r`! -/
theorem uEq_starTree_linear_separation {r d : ℕ} (hr : 3 ≤ r) (hd : 2 ≤ d)
    (F : SpectralPoint k (Fin r))
    (hwire : ∀ a b : Fin r, a ≠ b → scaledPrice F r (wireTensor k a b 2) = 2)
    (hghz : scaledPrice F r (ghzTensor k Finset.univ 2) = r) :
    scaledPrice F r (ghzTensor k Finset.univ (d + 1)) = (r : ℝ) * Real.logb 2 (d + 1 : ℕ) ∧
    scaledPrice F r (uEq k r d) ≤
      2 * Real.logb 2 (d - 1 : ℕ) + (r : ℝ) * Real.logb 2 ((r : ℝ) * ((r : ℝ) + 1) / 2) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hdm1_ge1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
  constructor
  · unfold scaledPrice
    rw [F.price_ghzTensor_eq Finset.univ (by omega)]
    have h1 : F.ghzPrice Finset.univ = 1 := by
      unfold scaledPrice at hghz
      unfold SpectralPoint.ghzPrice
      nlinarith
    rw [h1, one_mul]
  · -- Each pair wire `a < b` has `F(E_{ab}(d - 1)) = (d - 1)^(2 / r)`!
    have hwire_val : ∀ a b : Fin r, a ≠ b →
        F (wireTensor k a b (d - 1)) = ((d - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (r : ℝ)) := by
      intro a b hab
      have hw := hwire a b hab
      have hp : F.price (wireTensor k a b (d - 1)) =
          ((2 : ℝ) / (r : ℝ)) * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
        unfold wireTensor
        rw [F.price_ghzTensor_eq {a, b} (by omega)]
        have hd2 : F.ghzPrice {a, b} = (2 : ℝ) / (r : ℝ) := by
          unfold scaledPrice wireTensor at hw
          unfold SpectralPoint.ghzPrice
          field_simp at hw ⊢
          linarith
        rw [hd2]
      have hFpos : 0 < F (wireTensor k a b (d - 1)) :=
        F.pos_of_not_isZero (ghzTensor_not_isZero {a, b} (by omega))
      rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hFpos]
      unfold SpectralPoint.price at hp
      rw [hp, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hdm1_pos]
    let pairs : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.1 < p.2)
    have hcard_pairs : (pairs.card : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      -- Count pairs `(a, b)` with `a < b` via `2 * card(a < b) + card(a = b) = r^2`
      have hsymm : pairs.card = (Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      have hdiag : (Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2)).card = r := by
        have hbij : (Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2)).card =
            (Finset.univ : Finset (Fin r)).card := by
          refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
          · intro a _; exact ⟨(a, a), by simp, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have htot :
          pairs.card + (Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1)).card +
          (Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2)).card = r * r := by
        have hdisj1 : Disjoint pairs (Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1)) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact absurd (lt_trans hp1 hp2) (lt_irrefl _)
        have hdisj2 : Disjoint (pairs ∪ Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1))
            (Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2)) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          rcases hp1 with h | h <;> exact ne_of_lt h (by first | exact hp2 | exact hp2.symm)
        have hunion : (pairs ∪ Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1)) ∪
            Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2) = Finset.univ := by
          ext p; simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases lt_trichotomy p.1 p.2 with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
            hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hnat : 2 * pairs.card + r = r * r := by omega
      have hcast : (2 : ℝ) * (pairs.card : ℝ) + (r : ℝ) = (r : ℝ) * (r : ℝ) := by exact_mod_cast hnat
      linarith
    have hF_le : F (uEq k r d) ≤
        ((r : ℝ) * ((r : ℝ) + 1) / 2) * ((d - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (r : ℝ)) := by
      have h1 := uEq_spectral_le k (by omega) hd F
      have hsum_eq :
          ∑ p ∈ pairs, F (wireTensor k p.1 p.2 (d - 1)) =
          (pairs.card : ℝ) * ((d - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (r : ℝ)) := by
        have hconst : ∀ p ∈ pairs,
            F (wireTensor k p.1 p.2 (d - 1)) = ((d - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (r : ℝ)) :=
          fun p hp => hwire_val p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq, hcard_pairs] at h1
      have hpow_ge1 : 1 ≤ ((d - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (r : ℝ)) :=
        Real.one_le_rpow hdm1_ge1 (div_nonneg (by norm_num) (le_of_lt hr_pos))
      nlinarith
    have hFpos : 0 < F (uEq k r d) := F.pos_of_not_isZero (uEq_not_isZero k (by omega) (by omega))
    have hcoeff_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) / 2 := by nlinarith
    have hpow_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (r : ℝ)) :=
      Real.rpow_pos_of_pos hdm1_pos _
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hFpos hF_le
    rw [Real.logb_mul (ne_of_gt hcoeff_pos) (ne_of_gt hpow_pos),
        Real.logb_rpow_eq_mul_logb_of_pos hdm1_pos] at hlog
    unfold scaledPrice SpectralPoint.price
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hr_pos)
    have hcancel : (r : ℝ) * ((2 : ℝ) / (r : ℝ) * Real.logb 2 ((d - 1 : ℕ) : ℝ)) =
        2 * Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
      field_simp
    linarith

end UEqTensor

end HyperbolicTensorSpectrum
