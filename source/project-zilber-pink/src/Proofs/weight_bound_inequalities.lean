module

public import Proofs.nonvanishing_config_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J hensel_lift_structure T T' : Type} [Fintype J] [Fintype hensel_lift_structure] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} (good_point_structure_analytic_rigidity_jet_transfer : dependent_function_type J hensel_lift_structure T x w) (etale_and_subring : hensel_lift_structure ↪ T) (em : structure_special_element_closure_congruence x ↪ Fin w)
  (e : (Option (is_real_vector x) ⊕ decomposition_data_weight_decomposition_proximity x) ⊕ T ↪ T')

def weight_nonvanishing_condition_weighted_index_constructions : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ hensel_lift_structure) → F), mf_truncation (fun j k => c (j, k)) →
  ∀ z y, good_point_structure_analytic_rigidity_jet_transfer κ (Sum.elim (Sum.elim c z) y) * e7_structure y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * count_matching_bool_pairs y b

lemma weight_bound_via_false_branch {c : J → Bool ⊕ hensel_lift_structure → F} {π : J → J} (h : structure_involution_properties c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {good_point_structure_analytic_rigidity_jet_transfer} {c : J → Bool ⊕ hensel_lift_structure → F} {m : J → structure_special_element_closure_congruence x → F} {Y : decomposition_data_weight_decomposition_proximity x → indexed_product_type J T x w → F}
  {f₁ f₂ : Bool × filtration_structure_filtration_weight_decomposition J x → F}
lemma structure_valid_config.sum_weight_bound_m (h : structure_valid_config good_point_structure_analytic_rigidity_jet_transfer c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [wt_sum_swap]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, boolean_component_weight, wt_sum_swap (I := J), h.one, wt_split_bool_sum]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => weight_bound_via_false_branch (involution_from_condition c h.prime_divisor_valuation_one) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma structure_valid_config.sum_weight_bound_Y (h5 : weight_nonvanishing_condition_weighted_index_constructions good_point_structure_analytic_rigidity_jet_transfer) (h : structure_valid_config good_point_structure_analytic_rigidity_jet_transfer c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, bool_weight_sum_decomposition]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (invariant_family_equivalence (L := Unit) (involution_from_condition c h.prime_divisor_valuation_one) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [wt_prod_fubini]; exact (sum_congr rfl fun j _ => wt_sum_swap _).trans sum_comm

lemma weight_decomposition_z (z : three_way_index_sum_type J hensel_lift_structure T x w → F) : wt (fun j => threshold_count etale_and_subring em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [wt_eq_sum_mul, wt_prod_fubini, wt_prod_fubini, Fintype.sum_option]; rfl

lemma main_weight_inequality_weighted_index_constructions_3 (h1 : nonzero_eval_subtype A) (h5 : weight_nonvanishing_condition_weighted_index_constructions good_point_structure_analytic_rigidity_jet_transfer) {N : ℕ} (hN : card J ≤ N) {z : three_way_index_sum_type J hensel_lift_structure T x w → F}
    (h : bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer z * e7_structure (threshold_count etale_and_subring em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, power_param x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => threshold_count etale_and_subring em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := nonvanishing_implies_valid_config _ etale_and_subring em e h1 h
  have delta_x_expansion_sum := L.sum_weight_bound_m
  have delta_eq_difference := L.sum_weight_bound_Y h5
  have ha := power_bounds fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have w_is_grade_zero : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at delta_x_expansion_sum delta_eq_difference ha hN
  rw [weight_decomposition_z]; push_cast
  simp only [power_param, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at delta_x_expansion_sum delta_eq_difference p ⊢
  nlinarith [mul_le_mul_of_nonneg_right delta_x_expansion_sum w_is_grade_zero,
    mul_le_mul_of_nonneg_right delta_eq_difference (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha w_is_grade_zero, mul_le_mul_of_nonneg_right hN w_is_grade_zero,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) w_is_grade_zero,
    mul_nonneg w_is_grade_zero p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) w_is_grade_zero) p]
end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
