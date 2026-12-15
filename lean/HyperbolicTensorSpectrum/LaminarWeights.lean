import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Explicit Integer Incidence Weights Separating Boundary Labels

This module gives an explicit, constructive, characteristic-free proof of the integer
filtration-weight existence lemma used in the Laminar Small-Rank Obstruction Lemma
(Lemma 7.2):

Given a finite site set `J` and finitely many hyperedges `S : Fin H → Finset J` with label
cardinalities `q : Fin H → ℕ`, we construct explicit integer weights
`incidenceWeight S q α j z : ℤ` such that:
1. `j ∉ S α → incidenceWeight S q α j z = 0`.
2. Every hyperedge has total weight `0` for every label:
   `∑ j : J, incidenceWeight S q α j z = 0`.
3. For EVERY subset `A : Finset J`, the total node weight
   `nodeWeight S q A z = ∑ α, ∑ j ∈ A, incidenceWeight S q α j (z α)`
   depends ONLY on the labels of hyperedges crossing `A` (`(A ∩ S α).Nonempty ∧ (S α \ A).Nonempty`)
   and is **strictly injective** on boundary-label tuples!

Unlike non-constructive hyperplane-avoidance arguments, our construction uses the canonical
zero-sum vector `(+1, ..., +1, -(|S|-1))` on each hyperedge combined with a balanced radix `R`
expansion, requiring zero algebraic geometry and zero field assumptions.
-/

open scoped BigOperators

namespace HyperbolicTensorSpectrum

namespace LaminarWeights

/-- Balanced radix uniqueness: if `R ≥ 2` and `∀ i, |e i| < R` and `∑ i : Fin n, e i * R^i = 0`,
then `e = 0`. -/
theorem balanced_radix_eq_zero {n : ℕ} {R : ℤ} (hR : 2 ≤ R) {e : Fin n → ℤ}
    (hbound : ∀ i : Fin n, |e i| < R)
    (hsum : ∑ i : Fin n, e i * R ^ i.val = 0) :
    ∀ i : Fin n, e i = 0 := by
  induction n with
  | zero =>
    intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hpull : ∑ x : Fin n, e x.succ * (R * R ^ x.val) =
        R * ∑ x : Fin n, e x.succ * R ^ x.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull] at hsum
    have hdvd : R ∣ e 0 := by
      refine ⟨-(∑ x : Fin n, e x.succ * R ^ x.val), ?_⟩
      linarith
    have he0 : e 0 = 0 := by
      rcases hdvd with ⟨k, hk⟩
      have hb0 := hbound 0
      rw [hk, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < R)] at hb0
      have hk0 : |k| = 0 := by
        have hlt : |k| < 1 := by nlinarith
        have hnn : 0 ≤ |k| := abs_nonneg k
        omega
      have hkzero : k = 0 := abs_eq_zero.mp hk0
      rw [hkzero, mul_zero] at hk
      exact hk
    rw [he0, zero_add] at hsum
    have htail : ∑ x : Fin n, e x.succ * R ^ x.val = 0 := by
      rcases mul_eq_zero.mp hsum with hR0 | h0
      · linarith
      · exact h0
    have hrest := ih (fun x => hbound x.succ) htail
    intro i
    refine Fin.cases he0 hrest i

/-- Predicate asserting that subset `A` strictly splits (crosses) hyperedge `S`. -/
def Crosses {J : Type*} [DecidableEq J] (A S : Finset J) : Prop :=
  (A ∩ S).Nonempty ∧ (S \ A).Nonempty

/-- Canonical zero-sum integer coefficient vector on a finite set `S`:
if `S` is nonempty, picks a canonical element `m₀ ∈ S` and assigns `-(|S| - 1)` to `m₀`,
`+1` to every other element of `S`, and `0` outside `S`. -/
noncomputable def zeroSumCoeff {J : Type*} [DecidableEq J] (S : Finset J) (j : J) : ℤ :=
  if hS : S.Nonempty then
    if j ∈ S then
      if j = hS.choose then -((S.card : ℤ) - 1) else 1
    else 0
  else 0

theorem zeroSumCoeff_of_not_mem {J : Type*} [DecidableEq J] {S : Finset J} {j : J}
    (hj : j ∉ S) : zeroSumCoeff S j = 0 := by
  unfold zeroSumCoeff
  by_cases hS : S.Nonempty <;> simp [hS, hj]

theorem sum_zeroSumCoeff {J : Type*} [Fintype J] [DecidableEq J] (S : Finset J) :
    ∑ j : J, zeroSumCoeff S j = 0 := by
  have hsub : ∑ j : J, zeroSumCoeff S j = ∑ j ∈ S, zeroSumCoeff S j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => zeroSumCoeff_of_not_mem hj
  rw [hsub]
  by_cases hS : S.Nonempty
  · let m₀ := hS.choose
    have hm₀ : m₀ ∈ S := hS.choose_spec
    rw [← Finset.add_sum_erase S _ hm₀]
    have h1 : zeroSumCoeff S m₀ = -((S.card : ℤ) - 1) := by
      simp [zeroSumCoeff, hS, hm₀, m₀]
    have h2 : ∑ j ∈ S.erase m₀, zeroSumCoeff S j = (S.card : ℤ) - 1 := by
      have hconst : ∀ j ∈ S.erase m₀, zeroSumCoeff S j = 1 := fun j hj => by
        have hne : j ≠ m₀ := (Finset.mem_erase.mp hj).1
        have hmem : j ∈ S := (Finset.mem_erase.mp hj).2
        simp [zeroSumCoeff, hS, hmem, hne, m₀]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hm₀]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
      omega
    rw [h1, h2]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

/-- Partial sum of `zeroSumCoeff S` over `A` is strictly bounded in absolute value by `S.card`
and is nonzero IF AND ONLY IF `A` crosses `S`! -/
theorem sum_zeroSumCoeff_subset_spec {J : Type*} [DecidableEq J] (A S : Finset J) :
    |∑ j ∈ A, zeroSumCoeff S j| ≤ (S.card : ℤ) ∧
    ((∑ j ∈ A, zeroSumCoeff S j ≠ 0) ↔ Crosses A S) := by
  have hrestrict : ∑ j ∈ A, zeroSumCoeff S j = ∑ j ∈ A ∩ S, zeroSumCoeff S j := by
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := A) (s₂ := S))]
    intro j hjA hjAS
    have hjS : j ∉ S := fun h => hjAS (Finset.mem_inter.mpr ⟨hjA, h⟩)
    exact zeroSumCoeff_of_not_mem hjS
  rw [hrestrict]
  by_cases hS : S.Nonempty
  · let m₀ := hS.choose
    have hm₀ : m₀ ∈ S := hS.choose_spec
    by_cases hmA : m₀ ∈ A ∩ S
    · -- `m₀ ∈ A ∩ S`: sum equals `(|A ∩ S| - 1) - (|S| - 1) = |A ∩ S| - |S| = -|S \ A|`
      rw [← Finset.add_sum_erase (A ∩ S) _ hmA]
      have h1 : zeroSumCoeff S m₀ = -((S.card : ℤ) - 1) := by
        simp [zeroSumCoeff, hS, hm₀, m₀]
      have h2 : ∑ j ∈ (A ∩ S).erase m₀, zeroSumCoeff S j = ((A ∩ S).card : ℤ) - 1 := by
        have hconst : ∀ j ∈ (A ∩ S).erase m₀, zeroSumCoeff S j = 1 := fun j hj => by
          have hne : j ≠ m₀ := (Finset.mem_erase.mp hj).1
          have hmem : j ∈ S := (Finset.mem_inter.mp (Finset.mem_erase.mp hj).2).2
          simp [zeroSumCoeff, hS, hmem, hne, m₀]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem hmA]
        have hpos : 1 ≤ (A ∩ S).card := Finset.card_pos.mpr ⟨m₀, hmA⟩
        omega
      have hval : zeroSumCoeff S m₀ + ∑ j ∈ (A ∩ S).erase m₀, zeroSumCoeff S j =
          ((A ∩ S).card : ℤ) - (S.card : ℤ) := by
        rw [h1, h2]; ring
      rw [hval]
      have hle : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      have hsplit : (A ∩ S).card + (S \ A).card = S.card := by
        have h := Finset.card_sdiff_add_card_inter S A
        rw [Finset.inter_comm] at h
        omega
      constructor
      · rw [abs_le]; constructor <;> omega
      · constructor
        · intro hne
          refine ⟨⟨m₀, hmA⟩, Finset.card_pos.mp (by omega)⟩
        · rintro ⟨_, hdiff⟩
          have hpos := Finset.card_pos.mpr hdiff
          omega
    · -- `m₀ ∉ A ∩ S`: sum equals `|A ∩ S|`
      have hconst : ∀ j ∈ A ∩ S, zeroSumCoeff S j = 1 := fun j hj => by
        have hne : j ≠ m₀ := fun h => hmA (h ▸ hj)
        have hmem : j ∈ S := (Finset.mem_inter.mp hj).2
        simp [zeroSumCoeff, hS, hmem, hne, m₀]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      have hm_diff : m₀ ∈ S \ A := by
        rw [Finset.mem_sdiff]
        exact ⟨hm₀, fun hA => hmA (Finset.mem_inter.mpr ⟨hA, hm₀⟩)⟩
      constructor
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hle
      · constructor
        · intro hne
          refine ⟨Finset.card_pos.mp (by omega), ⟨m₀, hm_diff⟩⟩
        · rintro ⟨hinter, _⟩
          have hpos := Finset.card_pos.mpr hinter
          omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [Crosses]

/-- The radix `R` chosen strictly larger than `2 * (|J| + 1) * (∑ α, q α + 1)`. -/
def weightRadix {J : Type*} [Fintype J] {H : ℕ} (q : Fin H → ℕ) : ℤ :=
  2 * ((Fintype.card J : ℤ) + 1) * ((∑ α : Fin H, (q α : ℤ)) + 1) + 2

theorem two_le_weightRadix {J : Type*} [Fintype J] {H : ℕ} (q : Fin H → ℕ) :
    2 ≤ weightRadix (J := J) q := by
  unfold weightRadix
  have h1 : (0 : ℤ) ≤ Fintype.card J := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ ∑ α : Fin H, (q α : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  nlinarith

/-- Explicit integer incidence weight at hyperedge `α`, site `j`, and label `z : Fin (q α)`. -/
noncomputable def incidenceWeight {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
    (S : Fin H → Finset J) (q : Fin H → ℕ) (α : Fin H) (j : J) (z : Fin (q α)) : ℤ :=
  ((z.val : ℤ) + 1) * zeroSumCoeff (S α) j * (weightRadix (J := J) q) ^ α.val

theorem incidenceWeight_of_not_mem {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
    (S : Fin H → Finset J) (q : Fin H → ℕ) (α : Fin H) {j : J} (hj : j ∉ S α) (z : Fin (q α)) :
    incidenceWeight S q α j z = 0 := by
  simp [incidenceWeight, zeroSumCoeff_of_not_mem hj]

theorem sum_incidenceWeight_eq_zero {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
    (S : Fin H → Finset J) (q : Fin H → ℕ) (α : Fin H) (z : Fin (q α)) :
    ∑ j : J, incidenceWeight S q α j z = 0 := by
  unfold incidenceWeight
  have hfact :
      ∑ j : J, ((z.val : ℤ) + 1) * zeroSumCoeff (S α) j * (weightRadix (J := J) q) ^ α.val =
      ((z.val : ℤ) + 1) * (weightRadix (J := J) q) ^ α.val * ∑ j : J, zeroSumCoeff (S α) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfact, sum_zeroSumCoeff, mul_zero]

/-- Total weight of a label assignment `z` on a site subset `A ⊆ J`. -/
noncomputable def nodeWeight {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
    (S : Fin H → Finset J) (q : Fin H → ℕ) (A : Finset J) (z : ∀ α : Fin H, Fin (q α)) : ℤ :=
  ∑ α : Fin H, ∑ j ∈ A, incidenceWeight S q α j (z α)

theorem nodeWeight_univ_eq_zero {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
    (S : Fin H → Finset J) (q : Fin H → ℕ) (z : ∀ α : Fin H, Fin (q α)) :
    nodeWeight S q Finset.univ z = 0 := by
  unfold nodeWeight
  refine Finset.sum_eq_zero fun α _ => sum_incidenceWeight_eq_zero S q α (z α)

/-- **Main Boundary-Label Separation Theorem**:
For EVERY subset `A ⊆ J` and any two label assignments `z, z'`,
`nodeWeight S q A z = nodeWeight S q A z'` IF AND ONLY IF `z` and `z'` agree on every
hyperedge `α` crossing `A`! -/
theorem nodeWeight_eq_iff_agree_crossing {J : Type*} [Fintype J] [DecidableEq J] {H : ℕ}
    (S : Fin H → Finset J) (q : Fin H → ℕ) (A : Finset J)
    (z z' : ∀ α : Fin H, Fin (q α)) :
    nodeWeight S q A z = nodeWeight S q A z' ↔
      ∀ α : Fin H, Crosses A (S α) → z α = z' α := by
  have hrewrite : ∀ w : ∀ α : Fin H, Fin (q α),
      nodeWeight S q A w =
      ∑ α : Fin H, (((w α).val : ℤ) + 1) * (∑ j ∈ A, zeroSumCoeff (S α) j) *
        (weightRadix (J := J) q) ^ α.val := by
    intro w
    unfold nodeWeight incidenceWeight
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hrewrite z, hrewrite z']
  constructor
  · intro heq
    have hdiff : ∑ α : Fin H,
        ((((z α).val : ℤ) - ((z' α).val : ℤ)) * (∑ j ∈ A, zeroSumCoeff (S α) j)) *
          (weightRadix (J := J) q) ^ α.val = 0 := by
      have hsub :
          (∑ α : Fin H, (((z α).val : ℤ) + 1) * (∑ j ∈ A, zeroSumCoeff (S α) j) *
            (weightRadix (J := J) q) ^ α.val) -
          (∑ α : Fin H, (((z' α).val : ℤ) + 1) * (∑ j ∈ A, zeroSumCoeff (S α) j) *
            (weightRadix (J := J) q) ^ α.val) = 0 := sub_eq_zero.mpr heq
      rw [← Finset.sum_sub_distrib] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hbound : ∀ α : Fin H,
        |(((z α).val : ℤ) - ((z' α).val : ℤ)) * (∑ j ∈ A, zeroSumCoeff (S α) j)| <
          weightRadix (J := J) q := by
      intro α
      rw [abs_mul]
      have hz1 : ((z α).val : ℤ) < (q α : ℤ) := by exact_mod_cast (z α).isLt
      have hz2 : ((z' α).val : ℤ) < (q α : ℤ) := by exact_mod_cast (z' α).isLt
      have hdz : |((z α).val : ℤ) - ((z' α).val : ℤ)| ≤ (q α : ℤ) := by
        rw [abs_le]; constructor <;> omega
      have hq_le : (q α : ℤ) ≤ ∑ β : Fin H, (q β : ℤ) :=
        Finset.single_le_sum (f := fun β : Fin H => (q β : ℤ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ α)
      have hs_le : |∑ j ∈ A, zeroSumCoeff (S α) j| ≤ (Fintype.card J : ℤ) := by
        have h1 := (sum_zeroSumCoeff_subset_spec A (S α)).1
        have h2 : ((S α).card : ℤ) ≤ (Fintype.card J : ℤ) := by
          exact_mod_cast Finset.card_le_univ (S α)
        exact le_trans h1 h2
      have hsum_nn : (0 : ℤ) ≤ ∑ β : Fin H, (q β : ℤ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hcard_nn : (0 : ℤ) ≤ (Fintype.card J : ℤ) := Nat.cast_nonneg _
      unfold weightRadix
      have hprod : |((z α).val : ℤ) - ((z' α).val : ℤ)| * |∑ j ∈ A, zeroSumCoeff (S α) j| ≤
          (∑ β : Fin H, (q β : ℤ)) * (Fintype.card J : ℤ) :=
        mul_le_mul (le_trans hdz hq_le) hs_le (abs_nonneg _) hsum_nn
      nlinarith
    have hzero := balanced_radix_eq_zero (two_le_weightRadix q) hbound hdiff
    intro α hcross
    have hα := hzero α
    have hs_ne : ∑ j ∈ A, zeroSumCoeff (S α) j ≠ 0 :=
      (sum_zeroSumCoeff_subset_spec A (S α)).2.mpr hcross
    rcases mul_eq_zero.mp hα with hz_eq | hs0
    · apply Fin.ext
      omega
    · exact absurd hs0 hs_ne
  · intro hagree
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hcross : Crosses A (S α)
    · rw [hagree α hcross]
    · have hs0 : ∑ j ∈ A, zeroSumCoeff (S α) j = 0 := by
        by_contra hne
        exact hcross ((sum_zeroSumCoeff_subset_spec A (S α)).2.mp hne)
      rw [hs0, mul_zero, zero_mul, mul_zero, zero_mul]

end LaminarWeights

end HyperbolicTensorSpectrum
