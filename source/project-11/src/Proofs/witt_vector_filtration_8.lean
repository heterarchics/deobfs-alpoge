import Auxiliary.witt_vector_teichmuller

noncomputable section

namespace multivariate_polynomial_homogeneous

open valuation_weight_filtration

def coefficients_in_filtered_subgroup (p : ℕ) {S : Type} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
private theorem coefficients_in_filtered_subgroup.coefficients_in_filtered_subgroup_unfold (hΦ : Monotone Φ.F) (ha : coefficients_in_filtered_subgroup p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    coeff_in_filter_scaled Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem coefficients_in_filtered_subgroup.mono (hΦ : Monotone Φ.F) (ha : coefficients_in_filtered_subgroup p Φ α γ m a) (h : γ ≤ δ) :
    coefficients_in_filtered_subgroup p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem coefficients_in_filtered_subgroup.zero_2 : coefficients_in_filtered_subgroup p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem coefficients_in_filtered_subgroup.add (hΦ : Monotone Φ.F) (ha : coefficients_in_filtered_subgroup p Φ α γ m a) (hb : coefficients_in_filtered_subgroup p Φ α γ m b) :
    coefficients_in_filtered_subgroup p Φ α γ m (a + b) :=
  fun j hj => (coeff_in_filter_scaled.add (ha.coefficients_in_filtered_subgroup_unfold hΦ hj) (hb.coefficients_in_filtered_subgroup_unfold hΦ hj)) j le_rfl

private theorem coefficients_in_filtered_subgroup.tag_negate (hΦ : Monotone Φ.F) (ha : coefficients_in_filtered_subgroup p Φ α γ m a) :
    coefficients_in_filtered_subgroup p Φ α γ m (-a) :=
  fun j hj => (coeff_in_filter_scaled.tag_negate (ha.coefficients_in_filtered_subgroup_unfold hΦ hj)) j le_rfl

theorem coefficients_in_filtered_subgroup.finsum_x (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, coefficients_in_filtered_subgroup p Φ α γ m (c i)) : coefficients_in_filtered_subgroup p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact coefficients_in_filtered_subgroup.zero_2
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem coefficients_in_filtered_subgroup.strong_filtration_implies_shifted_filtration (hΦ : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) : coefficients_in_filtered_subgroup p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)) (ha j hj)

omit [Fact p.Prime] in
theorem coefficients_in_filtered_subgroup.strong_filtration_zero_coeff_implies_shift_down (hΦ : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) (h0 : a.coeff 0 = 0) :
    coefficients_in_filtered_subgroup p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]

private theorem coefficients_in_filtered_subgroup.teichmuller_coeff_in_filtered_subgroup {i : ℕ} {x : S}
    (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) : coefficients_in_filtered_subgroup p Φ α γ m (witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i x) := by
  intro j _
  rw [witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung_coeff]
  split_ifs with h
  · exact h ▸ hx
  · exact zero_mem _

private theorem coefficients_in_filtered_subgroup.congr (ha : coefficients_in_filtered_subgroup p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : coefficients_in_filtered_subgroup p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  exact this ▸ ha j hj

theorem coefficients_in_filtered_subgroup.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : coefficients_in_filtered_subgroup p Φ α γ m a)
    (hb : coefficients_in_filtered_subgroup p Φ α δ m b) : coefficients_in_filtered_subgroup p Φ α (γ + δ) m (a * b) := by
  refine coefficients_in_filtered_subgroup.congr (a := (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine coefficients_in_filtered_subgroup.finsum_x hΦ fun i hi => coefficients_in_filtered_subgroup.finsum_x hΦ fun l hl => ?_
    rw [witt_verschiebung_teichmuller.teichmuller_mul_commute]
    apply coefficients_in_filtered_subgroup.teichmuller_coeff_in_filtered_subgroup
    have h1 := Φ.pow (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (p ^ l)
    have h2 := Φ.pow (hb l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum]

private theorem witt_vector_add_coeff_error (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have if_then_pick : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set product_le_exponential := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ x : WittVector p S, ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    simp [if_then_pick, P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + product_le_exponential)) := by
    have idempotent_commutes_with_a : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have matrix_dim : WittVector.select P b + product_le_exponential = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -idempotent_commutes_with_a - matrix_dim
  have hab := matroid_isomorphism.witt_vector_add_coeff_below (hi a) (hi b)
  have hcab := matroid_isomorphism.witt_vector_add_coeff_below (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · simp only [c2, if_then_pick, P, lt_irrefl, not_false_eq_true, ↓reduceIte]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      simp [if_then_pick, P, hl]

omit [Fact p.Prime] in
private theorem coefficients_in_filtered_subgroup.witt_vector_truncation_filtration (hΦ : Monotone Φ.F) (ha : coefficients_in_filtered_subgroup p Φ α γ m a) {j : ℕ}
    (hj : j ≤ m) : coeff_in_filter_scaled Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have if_then_pick : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [if_then_pick]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]
  · exact zero_mem _

private theorem coefficients_in_filtered_subgroup.witt_vector_add_coeff_filtration (hΦ : Monotone Φ.F) (ha : coefficients_in_filtered_subgroup p Φ α γ m a)
    (hb : coefficients_in_filtered_subgroup p Φ α γ m b) {j : ℕ} (hj : j ≤ m) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [witt_vector_add_coeff_error]
  exact (coeff_in_filter_scaled.add (ha.witt_vector_truncation_filtration hΦ hj) (hb.witt_vector_truncation_filtration hΦ hj)) j le_rfl

theorem coefficients_in_filtered_subgroup.witt_vector_sum_coeff_filtration (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, coefficients_in_filtered_subgroup p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, coefficients_in_filtered_subgroup p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (coefficients_in_filtered_subgroup.witt_vector_add_coeff_filtration hΦ (h i (Finset.mem_insert_self _ _))
      (coefficients_in_filtered_subgroup.finsum_x hΦ hmem) hj) (ih hmem)

variable (p) in
def witt_vector_filtration_subgroup [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F γ :=
    { carrier := {a | coefficients_in_filtered_subgroup p Φ α γ m a}
      add_mem' := coefficients_in_filtered_subgroup.add hΦ
      zero_mem' := coefficients_in_filtered_subgroup.zero_2
      neg_mem' := coefficients_in_filtered_subgroup.tag_negate hΦ }
  one := coefficients_in_filtered_subgroup.strong_filtration_implies_shifted_filtration hΦ coeff_in_filter_scaled.one_2
  mul := coefficients_in_filtered_subgroup.mul hΦ

theorem witt_vector_filtration_membership_iff [CharP S p] (hΦ : Monotone Φ.F) :
    a ∈ (witt_vector_filtration_subgroup p hΦ α m).F γ ↔ coefficients_in_filtered_subgroup p Φ α γ m a :=
  Iff.rfl

theorem witt_vector_filtration_monotone [CharP S p] (hΦ : Monotone Φ.F) :
    Monotone (witt_vector_filtration_subgroup p hΦ α m).F :=
  fun _ _ h _ ha => coefficients_in_filtered_subgroup.mono hΦ ha h

end multivariate_polynomial_homogeneous
