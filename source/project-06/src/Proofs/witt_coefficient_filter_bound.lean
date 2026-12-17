module
public import Proofs.witt_filtration_graded
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem witt_coefficient_filter_condition.witt_vector_shifted_index_bound (hΦ : Monotone Φ.F) (ha : witt_coefficient_filter_condition p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    coeff_in_filter_scaled Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem witt_coefficient_filter_condition.mono (hΦ : Monotone Φ.F) (ha : witt_coefficient_filter_condition p Φ α γ m a) (h : γ ≤ δ) : witt_coefficient_filter_condition p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem witt_coefficient_filter_condition.zero_2 : witt_coefficient_filter_condition p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem witt_coefficient_filter_condition.add (hΦ : Monotone Φ.F) (ha : witt_coefficient_filter_condition p Φ α γ m a) (hb : witt_coefficient_filter_condition p Φ α γ m b) :
    witt_coefficient_filter_condition p Φ α γ m (a + b) :=
  fun j hj => (coeff_in_filter_scaled.add (ha.witt_vector_shifted_index_bound hΦ hj) (hb.witt_vector_shifted_index_bound hΦ hj)) j le_rfl

theorem witt_coefficient_filter_condition.tag_negate (hΦ : Monotone Φ.F) (ha : witt_coefficient_filter_condition p Φ α γ m a) : witt_coefficient_filter_condition p Φ α γ m (-a) :=
  fun j hj => (coeff_in_filter_scaled.tag_negate (ha.witt_vector_shifted_index_bound hΦ hj)) j le_rfl

theorem witt_coefficient_filter_condition.eval_finset_sum_valuation_height_bounds_5 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, witt_coefficient_filter_condition p Φ α γ m (c i)) : witt_coefficient_filter_condition p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact witt_coefficient_filter_condition.zero_2
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem witt_coefficient_filter_condition.witt_vector_implies (hΦ : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) : witt_coefficient_filter_condition p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem witt_coefficient_filter_condition.witt_vector_bound_shift_down (hΦ : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) (h0 : a.coeff 0 = 0) :
    witt_coefficient_filter_condition p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem witt_coefficient_filter_condition.witt_vector_iterated_verschiebung {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    witt_coefficient_filter_condition p Φ α γ m (witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i x) := by
  intro j _
  rw [witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung_coeff]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem witt_coefficient_filter_condition.congr (ha : witt_coefficient_filter_condition p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : witt_coefficient_filter_condition p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem witt_coefficient_filter_condition.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : witt_coefficient_filter_condition p Φ α γ m a) (hb : witt_coefficient_filter_condition p Φ α δ m b) :
    witt_coefficient_filter_condition p Φ α (γ + δ) m (a * b) := by
  refine witt_coefficient_filter_condition.congr (a := (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine witt_coefficient_filter_condition.eval_finset_sum_valuation_height_bounds_5 hΦ fun i hi => witt_coefficient_filter_condition.eval_finset_sum_valuation_height_bounds_5 hΦ fun l hl => ?_
    rw [witt_verschiebung_teichmuller.teichmuller_mul_commute]
    apply witt_coefficient_filter_condition.witt_vector_iterated_verschiebung
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum]

def witt_filtration_subgroup (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | witt_coefficient_filter_condition p Φ α γ m a}
  add_mem' ha hb := witt_coefficient_filter_condition.add hΦ ha hb
  zero_mem' := witt_coefficient_filter_condition.zero_2
  neg_mem' ha := witt_coefficient_filter_condition.tag_negate hΦ ha

def witt_filtration_filter [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F γ := witt_filtration_subgroup hΦ α γ m
  one := by
    show witt_coefficient_filter_condition p Φ α 0 m 1
    exact witt_coefficient_filter_condition.witt_vector_implies hΦ coeff_in_filter_scaled.one_2
  mul {x y u v} hu boolean_component_weight := by
    show witt_coefficient_filter_condition p Φ α (x + y) m (u * v)
    exact witt_coefficient_filter_condition.mul hΦ hu boolean_component_weight

theorem witt_coeff_add_correction (j : ℕ) (a b : WittVector p S) :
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
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [if_then_pick]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + product_le_exponential)) := by
    have idempotent_commutes_with_a : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have matrix_dim : WittVector.select P b + product_le_exponential = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -idempotent_commutes_with_a - matrix_dim
  have hab := matroid_isomorphism.witt_vector_add_coeff_below (hi a) (hi b)
  have hcab := matroid_isomorphism.witt_vector_add_coeff_below (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [if_then_pick]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [if_then_pick]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [if_then_pick]; simp [P]
    have h3 : product_le_exponential.coeff j = b.coeff j := by rw [if_then_pick]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [if_then_pick]
      simp [P, hl]

omit [Fact p.Prime] in
theorem witt_coefficient_filter_condition.witt_truncation_valuation (hΦ : Monotone Φ.F) (ha : witt_coefficient_filter_condition p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    coeff_in_filter_scaled Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have if_then_pick : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [if_then_pick]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem witt_coefficient_filter_condition.witt_add_coeff_in_ideal (hΦ : Monotone Φ.F) (ha : witt_coefficient_filter_condition p Φ α γ m a) (hb : witt_coefficient_filter_condition p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [witt_coeff_add_correction]
  exact (coeff_in_filter_scaled.add (ha.witt_truncation_valuation hΦ hj) (hb.witt_truncation_valuation hΦ hj)) j le_rfl

theorem witt_coefficient_filter_condition.witt_finsum_coeff_in_ideal (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, witt_coefficient_filter_condition p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, witt_coefficient_filter_condition p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (witt_coefficient_filter_condition.witt_add_coeff_in_ideal hΦ (h i (Finset.mem_insert_self _ _)) (witt_coefficient_filter_condition.eval_finset_sum_valuation_height_bounds_5 hΦ hmem) hj)
      (ih hmem)

end bounded_height_framework.height_bound_implications.bounded_pole_structure

theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_main_result : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_filtration_transfer_statement p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨witt_filtration_filter hΦ α m, fun γ δ h a ha => witt_coefficient_filter_condition.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨witt_coefficient_filter_condition.witt_vector_implies hΦ ha, fun h0 => witt_coefficient_filter_condition.witt_vector_bound_shift_down hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => witt_coefficient_filter_condition.witt_finsum_coeff_in_ideal hΦ t c hc hjm⟩
