module

public import Proofs.dyadic_decoding_bijection

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {l a index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a + 1)) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F)
variable {R X Λ C T source_index_type U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype source_index_type] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → boolean_formula l) → nnreal_weighted_index}

lemma state_preservation_under_index (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    transcendental_extension_class_valuation_derivation_degree s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).if_then_pick (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma state_preservation_under_operation (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → boolean_formula l) → nnreal_weighted_index) → Option Λ) (g : ((Λ → boolean_formula l) → nnreal_weighted_index) → Option (Option (Option T)) → F) :
    transcendental_extension_class_valuation_derivation_degree s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((base_result_concludes_main_package v c).if_then_pick (hst v) sl g).le hs fun _ => rfl

lemma state_preservation_under_sum_injection (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    transcendental_extension_class_valuation_derivation_degree s fun κ (_ : Unit) => is_unit_of_is_unit_submodule (state_operation_predicate (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact state_preservation_under_operation hst base_result_concludes_main_package hs v c (fun _ => none) fun u _ => is_unit_of_is_unit_submodule (u ≠ 1)
  · exact state_preservation_under_index hst hs v i fun u => is_unit_of_is_unit_submodule (u ≠ none)
  · exact state_preservation_under_operation hst base_result_concludes_main_package hs v c (fun _ => none) fun _ _ => is_unit_of_is_unit_submodule ((none : Option T) ≠ none)
  · exact state_preservation_under_index hst hs v i fun u => is_unit_of_is_unit_submodule (u.join ≠ none)

lemma state_preservation_with_embedding (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (field_extension_bound_from_seven_hypotheses : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : index_type_sum_product index_degree l (a + 1) J ⊕ U) :
    transcendental_extension_class_valuation_derivation_degree s fun κ (_ : Unit) => Sum.elim (evaluate_component_dyadic_decoding e cd (st v · κ) (op v · κ) cl j) (field_extension_bound_from_seven_hypotheses (state_join_map (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact state_preservation_under_operation hst base_result_concludes_main_package hs v c (fun _ => none) fun u _ => extract_cd_coefficients e cd u k
  · exact state_preservation_under_operation hst base_result_concludes_main_package hs v c (fun _ => none) fun u _ => extract_sh_data e cd u k
  · exact state_preservation_under_operation hst base_result_concludes_main_package hs v c (extract_option_map e cd · k.1) fun u o => cl (if o = some none then none else extract_option_map e cd u k.1) k.2
  · exact state_preservation_under_operation hst base_result_concludes_main_package hs v c (fun _ => none) fun _ _ => field_extension_bound_from_seven_hypotheses none k
  · exact state_preservation_under_index hst hs v i fun _ => 0
  · exact state_preservation_under_index hst hs v i fun _ => 0
  · exact state_preservation_under_index hst hs v i fun _ => cl (some i) k.2
  · exact state_preservation_under_index hst hs v i fun u => field_extension_bound_from_seven_hypotheses u.join k

lemma cardinality_bound_for_construction [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card source_index_type * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (reduction_coordinate_height_dichotomy : card S + card U ≤ q) :
    card ((Σ j, rule_entry source_index_type J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (source_index_type × ((sigma_index_type J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ sigma_pair_index_type J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have le_mul_pow := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card source_index_type * card (sigma_index_type J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using pow_two_mono_sorting_network_permutation_bounds (by omega)).trans
      (by simp))
  have c2 : card (sigma_pair_index_type J M) ≤ card (sigma_index_type J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (pow_two_mono_sorting_network_permutation_bounds (by omega)).trans (by omega : 2 ^ J ≤ q)
  have matrix_divisibility_implies_subspace_preservation : card source_index_type * card (sigma_pair_index_type J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mul_le_mul_pow_add c1 (le_one_pow le_rfl))
  have four_element_fin_vector : card (Σ j, rule_entry source_index_type J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have shifted_cl_index := le_refl (N * q ^ (10 * 100))
  have main_result_89 : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have main_classification_result : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card source_index_type),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card source_index_type), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card source_index_type * card (sigma_index_type J M) = A, card source_index_type * card (sigma_pair_index_type J M) = B,
    card (Σ j, rule_entry source_index_type J M j) = D at *
  nb

lemma encoding_existence_lemma (hst : ∀ v i, computable_with_card_bound m (2 ^ m) (st v i)) (base_result_concludes_main_package : ∀ v c, computable_with_card_bound m (2 ^ m) (op v c)) (left_kernel_of_one_minus_eps : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {field_extension_bound_from_seven_hypotheses : Option T → U → F}
    (hd : field_extension_bound_from_seven_hypotheses none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card source_index_type * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (reduction_coordinate_height_dichotomy : card (index_type_sum_product index_degree l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (z_sub_x_ne_zero : 10 ^ 5 ≤ q)
    (h_sub_ne_zero : 2 * N ≤ 2 ^ σ) (eval_sum_result : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    transcendental_extension_class_valuation_derivation_degree (N * q ^ 1020) fun κ (y : source_index_type × (node_data_type J M γ index_degree l (a + 1) ⊕ sigma_pair_index_type J M × U)) =>
      y.2.elim (eval_left_branch e cd γ (st · · κ) (op · · κ) cl y.1) fun z => field_extension_bound_from_seven_hypotheses (decode_pair_dyadic_decoding γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have h_j_is_prime : 2 ^ J = 2 ^ m * 2 := by rw [left_kernel_of_one_minus_eps, pow_succ]
  have h_recurrence_step : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have le_mul_pow := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have morphism_evaluation_at_points : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (pow_le_pow_of_le_sorting_network_permutation_bounds (by omega))
  have rules_z := hash_family_separation_lemma (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => state_operation_predicate (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (evaluate_component_dyadic_decoding e cd (st v · κ) (op v · κ) cl j) (field_extension_bound_from_seven_hypotheses (state_join_map (st v · κ) j)))
    (state_preservation_under_sum_injection hst base_result_concludes_main_package morphism_evaluation_at_points) (state_preservation_with_embedding e cd hst base_result_concludes_main_package morphism_evaluation_at_points cl field_extension_bound_from_seven_hypotheses) (rule_entry source_index_type J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((cardinality_scaling hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h_sub_ne_zero eval_sum_result
  refine (rules_z.comp (transcendental_extension_class_valuation_derivation_degree.function_from_p fun y => transcendental_extension_class_valuation_derivation_degree.bounded_select_finite (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (cardinality_bound_for_construction hγ h3 h5 reduction_coordinate_height_dichotomy) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [eval_left_branch, option_valued_construction, Sum.elim_inl]
    cases decode_dyadic_level γ (state_operation_predicate (st · · κ) (op · · κ)) (rule_entry source_index_type J M) _
    · rfl
    · simp only [Option.elim_some]
      cases find_first_satisfying (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [decode_pair_dyadic_decoding, option_valued_construction, Sum.elim_inr, fin_cast_identity hγ _ true]
    cases decode_dyadic_level γ (state_operation_predicate (st · · κ) (op · · κ)) (rule_entry source_index_type J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases find_first_satisfying (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
