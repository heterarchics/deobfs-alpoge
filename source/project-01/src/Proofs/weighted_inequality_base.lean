import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds
import Proofs.measure_total_variation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework_2.E (integer_valued_function realizes_L entropy_decomposition_matrix_word_quotient_entropy_2)
open bounded_height_framework_2.G (partition_block dimension_parameters)

private theorem weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 {β : Type} [Fintype β] {V : β → integer_valued_function} {w : β → ℝ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (h : entropy_decomposition_matrix_word_quotient_entropy_2 V w I) : realizes_L V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self_zero])⟩

private theorem lower_bound_on_convex_combination {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.growth_rate_param ≤ z α) (l : σ × K.C) : K.growth_rate_param ≤ K.shifted_value z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ weight_complement K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.root_in_subfield.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem implication_d_instance : implication_d := by
  intro filtration_from_base prop_k_axiom prop_f_sieve_bilinear power_two_le_n A n ι _ _ K dep τ h_log_height_5 h_degree_cond
  obtain ⟨restated_encoding_approximation_entropy_2, -, -, -, -, -, -, opaque_property_e_holds, approximation_sum_combination_encoding_approximation_entropy, -⟩ := bounded_height_framework_2.E.all_axioms_conjunction_holds
  have f_is_additive := filtration_from_base K dep τ h_log_height_5.num h_degree_cond
  obtain ⟨h_opaque_property, I₁, -, poly_degree_bound⟩ := opaque_property_e_holds (∅ : Finset pair_index_type_entropy_decomposition_determinant) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl))
  obtain ⟨h_disjoint, I₂, hdisj, h_disj_property⟩ := opaque_property_e_holds I₁ (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr))
  have approx_sum_combo := approximation_sum_combination_encoding_approximation_entropy h_opaque_property (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl)) 0 0 h_disjoint (fun _ _ => 0)
    (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_disj_property hdisj (by intro b x y h; rfl) poly_degree_bound.1
    (weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 poly_degree_bound) (fun _ => le_rfl) (by simp [entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x])
  set Z : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → integer_valued_function := Sum.elim h_opaque_property h_disjoint ∘ Equiv.sumProdDistrib _ _ _ with morphism_evaluation_at_points
  have h_trans_basis_3 : realizes_L Z (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep)) 0 := by
    have := restated_encoding_approximation_entropy_2 _ _ _ approx_sum_combo (Equiv.sumProdDistrib (index_pair_type_sieve_bilinear_intersection_axioms K dep) (dimension_parameters dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [morphism_evaluation_at_points]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have trans_basis_struct_2 : realizes_L (Z ∘ Prod.map Sum.inl id) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl)) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis_3 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have transcendence_basis_structure : realizes_L (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ)) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis_3 ⟨Prod.map (lift_to_extended_index K dep τ) id, f_is_additive.fin3_embedding_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := prop_k_axiom K h_log_height_5 (Z ∘ Prod.map Sum.inl id) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl) (coefficient_inl K dep τ)
    trans_basis_struct_2 (fun x => (f_is_additive.size (.inl x)).1) f_is_additive.card.2.1 f_is_additive.sum.1
  obtain ⟨yp, y_exists, hyp, -⟩ := prop_k_axiom K h_log_height_5 Z (weight_function_sieve_bilinear_intersection_axioms K dep) (coefficient_with_base K dep τ) h_trans_basis_3
    (fun x => (f_is_additive.size x).1) f_is_additive.card.1 f_is_additive.sum.2.1
  have h_size_bound_4 : ∀ α : dimension_parameters dep, K.size_bound_class (has_int_sieve_bilinear_intersection_axioms_2.int α) ((weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) α) := fun α => by
    rw [← f_is_additive.kind.2 α]
    exact (f_is_additive.size _).1
  choose Θ hΘ using fun ω => prop_k_axiom K h_log_height_5 (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ)
    (coefficient_true_branch K dep τ ω) transcendence_basis_structure h_size_bound_4 f_is_additive.card.2.2 (f_is_additive.sum.2.2 ω)
  have ha0 : ∀ x : extended_index_type_sieve_bilinear_intersection_axioms K dep × Fin n, x.1 ∉ Set.range Sum.inl → coefficient_zero_on_inr K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have def_y_prime : K.circuit_decomposition_def Z (K.row_at_label _) (coefficient_zero_on_inr K dep τ) y₀ (K.scaled_lambda 60) 100 1 :=
    prop_f_sieve_bilinear K h_log_height_5.num Sum.inl Z _ _ _ _ _ _ h_trans_basis_3.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ f_is_additive.card.1
  obtain ⟨U, h, hU⟩ := power_two_le_n K h_log_height_5.num Z (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep)) (K.row_at_label _) (coefficient_zero_on_inr K dep τ) y₀ h_trans_basis_3
    (lower_bound_on_convex_combination h_log_height_5.num fun x => (f_is_additive.size x).2) hcard def_y_prime
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjoint_spans_preserved := hdisj
    depends_on_inl := fun x c => poly_degree_bound.1 (x, c)
    depends_on_z := fun x c => h_disj_property.1 (x, c)
    indexed_family_indep := h_trans_basis_3
    transcendence_basis := transcendence_basis_structure
    lie_algebra_data := hy₀
    lie_algebra_data_3 := def_y_prime
    det_power_times_gamma := ⟨y_exists, hyp⟩
    lie_algebra_data_field := fun ω => (hΘ ω).2.1
    lie_algebra_bound := fun ω => prop_f_sieve_bilinear K h_log_height_5.num (lift_to_extended_index K dep τ) Z _ _ _ _ _ _ h_trans_basis_3.1 f_is_additive.fin3_embedding_injective
      f_is_additive.kind.2 (f_is_additive.coeff_extended_eq_true ω).1 (f_is_additive.coeff_extended_eq_true ω).2 (hΘ ω).2.1
    power_two_le_n := hU }⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
