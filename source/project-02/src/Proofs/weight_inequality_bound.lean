module

public import Proofs.weighted_index_consistency

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J coproduct_type T T' : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} (full_reduction_construction : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

def weight_nonvanishing_condition_weighted_index_constructions : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F), mf_truncation (fun j k => c (j, k)) →
  ∀ z y, full_reduction_construction κ (Sum.elim (Sum.elim c z) y) * pair_type_of_A_F y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * count_matching_pairs_circuit_complexity_encoding y b

lemma weight_bound_via_symmetry {c : J → Bool ⊕ coproduct_type → F} {π : J → J} (h : involution_pairing_property c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k' : ∀ a b : F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have : #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => not_one_iff_zero.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega

variable {full_reduction_construction} {c : J → Bool ⊕ coproduct_type → F} {m : J → nested_sum_type_x x → F} {Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F} {f₁ f₂ : Bool × weight_support_and_adic_conditions J x → F}
lemma consistency_structure.sum_weight_upper_bound (h : consistency_structure full_reduction_construction c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a : ∑ j, frame_derivative_formula (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [frame_derivative_formula, h.one, weight_bool_pair_factorization, mul_sum]
    rw [wt_curried_sum_swap fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => weight_bound_via_symmetry (involution_exists c h.prime_divisor_valuation_one) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← wt_curried_sum_swap fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)

lemma consistency_structure.sum_weight_bound_f2 (h5 : weight_nonvanishing_condition_weighted_index_constructions full_reduction_construction) (h : consistency_structure full_reduction_construction c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, weight_two_tuple_equals_sum_over_trace, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (equivalence_via_pi_map_for_m (L := Unit) (involution_exists c h.prime_divisor_valuation_one) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [wt_eq_sum_indicator, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega

lemma weight_decomposition_lemma (z : three_way_index_sum_type J coproduct_type T x w → F) : wt (fun j => threshold_count cylinder_indicator em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [wt_sum_additivity, wt_prod_fubini, wt_prod_fubini, Fintype.sum_option]
  rfl

lemma main_weight_inequality_weighted_index_constructions_2 (h1 : nonzero_eval_subtype A) (h5 : weight_nonvanishing_condition_weighted_index_constructions full_reduction_construction) {N : ℕ} (hN : card J ≤ N) {z : three_way_index_sum_type J coproduct_type T x w → F}
    (h : bounded_element_submodule A full_reduction_construction z * pair_type_of_A_F (threshold_count cylinder_indicator em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, modified_energy_functional x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => threshold_count cylinder_indicator em e z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) + wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := nonvanishing_implies_consistency full_reduction_construction cylinder_indicator em e h1 h
  have exponential_size_bound := L.sum_weight_upper_bound
  have product_le_exponential := L.sum_weight_bound_f2 h5
  have card_le_two_pow_threshold := weight_bound_from_phi_gap fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have complex_expression_le_bound : ((x + 2) * (N * w / (2 * (x + 2))) : ℝ) = N * w / 2 := by field_simp
  rw [weight_decomposition_lemma, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    modified_energy_functional x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), complex_expression_le_bound, sum_add_distrib (M := ℕ)]
  simp only [modified_energy_functional, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at exponential_size_bound product_le_exponential card_le_two_pow_threshold hN
  push_cast
  have kronecker_delta_index : (0 : ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right exponential_size_bound kronecker_delta_index, mul_le_mul_of_nonneg_right card_le_two_pow_threshold kronecker_delta_index, mul_le_mul_of_nonneg_right hN kronecker_delta_index,
    mul_le_mul_of_nonneg_left product_le_exponential (show (0 : ℝ) ≤ (x + 2) * w by positivity),
    (by positivity : (0 : ℝ) ≤ x * w * n₁), (by positivity : (0 : ℝ) ≤ w * n₁), (by positivity : (0 : ℝ) ≤ N * w)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
