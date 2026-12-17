module

public import Proofs.dyadic_decoding_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.sub_base_case

variable {l a index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a + 1)) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F)
variable {R X Λ C T source_index_type U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype source_index_type] [Fintype U]
  {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → polynomial_function l) → valuation_and_derivative_properties}

lemma expressibility_via_state_transition_bound (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ)
    (g : Option (Option T) → F) :
    expressible_with_equality_constraint s fun κ (_ : Unit) => g (st v i κ) :=
  (computable_with_card_bound.ite_choice (hst v i) (hst v) (fun _ => none) fun o _ => g o).le hs fun _ => rfl

lemma simulatability_of_composed_step_state (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → polynomial_function l) → valuation_and_derivative_properties) → Option Λ)
    (g : ((Λ → polynomial_function l) → valuation_and_derivative_properties) → Option (Option (Option T)) → F) :
    expressible_with_equality_constraint s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  (computable_with_card_bound.ite_choice (base_result_concludes_main_package v c) (hst v) sl g).le hs fun _ => rfl

lemma simulatability_of_branching_step_op (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool)
    (j : C ⊕ Λ) :
    expressible_with_equality_constraint s fun κ (_ : Unit) => of_submodule (state_operation_predicate (st · · κ) (op · · κ) v b j) := by
  cases b <;> rcases j with c | i
  · exact simulatability_of_composed_step_state hst base_result_concludes_main_package hs v c (fun _ => none) fun w _ => of_submodule (w ≠ 1)
  · exact expressibility_via_state_transition_bound hst hs v i fun o => of_submodule (o ≠ none)
  · exact simulatability_of_composed_step_state hst base_result_concludes_main_package hs v c (fun _ => none) fun _ _ => of_submodule ((none : Option T) ≠ none)
  · exact expressibility_via_state_transition_bound hst hs v i fun o => of_submodule (o.join ≠ none)

lemma simulatability_of_sum_elimination_step_op (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (field_extension_bound_from_seven_hypotheses : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : index_type_sum_product index_degree l (a + 1) J ⊕ U) :
    expressible_with_equality_constraint s fun κ (_ : Unit) =>
      Sum.elim (evaluate_component_dyadic_decoding e cd (st v · κ) (op v · κ) cl j) (field_extension_bound_from_seven_hypotheses (state_join_map (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with ((k | p | p) | u)
  · exact simulatability_of_composed_step_state hst base_result_concludes_main_package hs v c (fun _ => none) fun w _ => extract_cd_coefficients e cd w k
  · exact simulatability_of_composed_step_state hst base_result_concludes_main_package hs v c (fun _ => none) fun w _ => decomposition_shift_map e cd w p
  · exact simulatability_of_composed_step_state hst base_result_concludes_main_package hs v c (fun w => extract_option_map e cd w p.1)
      fun w o => cl (if o = some none then none else extract_option_map e cd w p.1) p.2
  · exact simulatability_of_composed_step_state hst base_result_concludes_main_package hs v c (fun _ => none) fun _ _ => field_extension_bound_from_seven_hypotheses none u
  iterate 2 exact expressibility_via_state_transition_bound hst hs v i fun _ => 0
  · exact expressibility_via_state_transition_bound hst hs v i fun _ => cl (some i) p.2
  · exact expressibility_via_state_transition_bound hst hs v i fun o => field_extension_bound_from_seven_hypotheses o.join u

lemma cardinality_bound_sigma_product [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card source_index_type * 2 ^ M ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (reduction_coordinate_height_dichotomy : card S + card U ≤ q) :
    card ((Σ j, denominator_valuation_bound source_index_type J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (source_index_type × ((sigma_index_type J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ sigma_pair_index_type J M × U)) *
        (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h2 : 2 ≤ q := Fact.out
  have h_ineq_12 : 2 ^ J < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have left_kernel_of_one_minus_eps : J + 1 ≤ q := by have : J < 2 ^ J := Nat.lt_two_pow_self; omega
  have hP : card (sigma_index_type J M) ≤ (J + 1) * 2 ^ M := by
    simpa using Finset.sum_le_card_nsmul univ (fun j : Fin (J + 1) => 2 ^ (M - j)) _
      fun j _ => Nat.pow_le_pow_right two_pos (Nat.sub_le M j)
  have hS : card (sigma_pair_index_type J M) ≤ card (sigma_index_type J M) * q := by
    simpa using Finset.sum_le_card_nsmul univ (fun p : sigma_index_type J M => 2 ^ p.1.1) q fun p _ =>
      ((Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2)).trans h_ineq_12.le)
  have h_intro_param_2 : card source_index_type * card (sigma_index_type J M) ≤ N * q ^ 1 := by
    nlinarith [Nat.mul_le_mul_left (card source_index_type) hP, Nat.mul_le_mul h3 left_kernel_of_one_minus_eps]
  have : card source_index_type * card (sigma_pair_index_type J M) ≤ N * q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (card source_index_type) hS, Nat.mul_le_mul_right q h_intro_param_2]
  have : 16 * 2 ^ 1 ≤ q ^ 5 := (Nat.pow_le_pow_left h2 5).trans' (by norm_num)
  have e : card (Σ j, denominator_valuation_bound source_index_type J M j) = card source_index_type * card (sigma_index_type J M) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  simp only [e, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  rw [Nat.mul_add (card source_index_type), ← mul_assoc (card source_index_type), ← mul_assoc (card source_index_type)]
  nb

lemma simulatability_main_composite (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c))
    (left_kernel_of_one_minus_eps : J = m + 1) (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {field_extension_bound_from_seven_hypotheses : Option T → U → F} (hd : field_extension_bound_from_seven_hypotheses none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M)
    (h3 : card source_index_type * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (reduction_coordinate_height_dichotomy : card (index_type_sum_product index_degree l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (z_sub_x_ne_zero : 10 ^ 5 ≤ q)
    (h_sub_ne_zero : 2 * N ≤ 2 ^ σ) (eval_sum_result : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    expressible_with_equality_constraint (N * q ^ 1020) fun κ (y : source_index_type × (node_data_type J M γ index_degree l (a + 1) ⊕ sigma_pair_index_type J M × U)) =>
      y.2.elim (eval_lookup_function_definition e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z => field_extension_bound_from_seven_hypotheses (decode_pair_dyadic_decoding γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have q_bracket_ne_zero : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  haveI : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have h_ineq_12 : 2 ^ J = 2 * 2 ^ m := by rw [left_kernel_of_one_minus_eps, pow_succ, mul_comm]
  have integrality_iff_real_cast : 2 ^ m < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [Nat.mul_le_mul integrality_iff_real_cast.le integrality_iff_real_cast.le, Nat.mul_le_mul_right (q * q) z_sub_x_ne_zero])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have rules_z := main_computational_existence (q := q ^ 10) _ _
    (simulatability_of_branching_step_op hst base_result_concludes_main_package hs)
    (simulatability_of_sum_elimination_step_op e cd hst base_result_concludes_main_package hs cl
      field_extension_bound_from_seven_hypotheses)
    (denominator_valuation_bound source_index_type J M) hγ (by simp; omega)
    (fun j : Fin (J + 1) => by
      simpa using
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3)
    h4 (h5.trans q_bracket_ne_zero) (by rw [Fintype.card_sum]; omega)
      (h7.trans q_bracket_ne_zero) (z_sub_x_ne_zero.trans q_bracket_ne_zero)
      h_sub_ne_zero eval_sum_result
  let r : source_index_type × (node_data_type J M γ index_degree l (a + 1) ⊕ sigma_pair_index_type J M × U) →
      (Σ j, denominator_valuation_bound source_index_type J M j) × Bool × Fin (2 ^ J * γ + 1) × (index_type_sum_product index_degree l (a + 1) J ⊕ U) := fun y =>
    y.2.elim (fun t => (⟨t.1.1, y.1, t.1.2⟩, t.2.1, t.2.2.1, .inl t.2.2.2))
      fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)
  refine (expressible_with_equality_constraint.comp rules_z (expressible_with_equality_constraint.function_from_p fun y => expressible_with_equality_constraint.bounded_select_finite (κ := Unit) (fun _ => r y) fun w => w ())).le
    (cardinality_bound_sigma_product hγ h3 h5 reduction_coordinate_height_dichotomy) fun κ => funext fun ⟨j, y⟩ => ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [r, eval_lookup_function_definition, decode_pair_dyadic_decoding, option_valued_construction, Sum.elim_inl, Sum.elim_inr, fin_of_nat_identity hγ _ true] <;>
    cases lookup_via_enumeration γ (state_operation_predicate (st · · κ) (op · · κ)) (denominator_valuation_bound source_index_type J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp [hd]
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases find_first_satisfying (state_operation_predicate (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp [hd]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
