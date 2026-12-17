import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2
import Proofs.measure_total_variation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block is_norm_on_R2)

theorem weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 {β : Type} [Fintype β] {V : β → integer_valued_function} {w : β → ℝ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (h : injective_avoidance_condition V w I) : transcendence_basis_structure V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self_zero])⟩

theorem main_theorem_58 : implication_d := by
  intro trivial_opaque_structure_instance filtration_from_base prop_d_main_chain A d n ι _ _ K dep τ h_log_height_5 h_degree_cond
  obtain ⟨restated_encoding_approximation_entropy_2, restated_encoding_approximation_entropy_3, -, -, -, -, -, opaque_property_e_holds, approximation_sum_combination_encoding_approximation_entropy, -⟩ := trivial_opaque_structure_instance.var
  have f_is_additive := filtration_from_base K dep τ h_log_height_5.num h_degree_cond
  have valuation_subalgebra_mul_closed := prop_d_main_chain K h_log_height_5.num (extended_index_type_sieve_bilinear_intersection_axioms K dep)
  obtain ⟨h_opaque_property_2, I₁, -, poly_degree_bound⟩ := opaque_property_e_holds (∅ : Finset pair_index_type_entropy_decomposition_determinant) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl)
  obtain ⟨h_disjoint, I₂, hdisj, h_disj_property⟩ := opaque_property_e_holds I₁ (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr)
  have approx_sum_combo := approximation_sum_combination_encoding_approximation_entropy h_opaque_property_2 (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl) 0 0 h_disjoint (fun _ _ => 0) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ h_disj_property hdisj (by intro b x y h; rfl) poly_degree_bound.1 (weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 poly_degree_bound)
    (fun _ => le_rfl) (by simp [probability_x])
  have h_trans_basis : transcendence_basis_structure (Sum.elim h_opaque_property_2 h_disjoint) (weight_function_sieve_bilinear_intersection_axioms K dep) 0 := by
    convert approx_sum_combo using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have trans_basis_struct_2 : transcendence_basis_structure (Sum.elim h_opaque_property_2 h_disjoint ∘ Sum.inl) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis ⟨Sum.inl, Sum.inl_injective⟩
  have transcendence_basis_structure_2 : transcendence_basis_structure (Sum.elim h_opaque_property_2 h_disjoint ∘ lift_to_extended_index K dep τ) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis ⟨lift_to_extended_index K dep τ, f_is_additive.fin3_embedding_injective⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h_log_height_5.conjugation_and_level_bound (Sum.elim h_opaque_property_2 h_disjoint ∘ Sum.inl) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl) (coefficient_inl K dep τ)
    (fun x => ⟨(f_is_additive.size (.inl x)).1, restated_encoding_approximation_entropy_3 _ _ _ trans_basis_struct_2 x⟩) f_is_additive.card.2.1 f_is_additive.sum.1
  obtain ⟨yp, y_exists, hyp, -⟩ := h_log_height_5.conjugation_and_level_bound (Sum.elim h_opaque_property_2 h_disjoint) (weight_function_sieve_bilinear_intersection_axioms K dep) (coefficient_with_base K dep τ)
    (fun x => ⟨(f_is_additive.size x).1, restated_encoding_approximation_entropy_3 _ _ _ h_trans_basis x⟩) f_is_additive.card.1 f_is_additive.sum.2.1
  choose Θ hΘ using fun ω => h_log_height_5.conjugation_and_level_bound (Sum.elim h_opaque_property_2 h_disjoint ∘ lift_to_extended_index K dep τ) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ)
    (coefficient_true_branch K dep τ ω) (fun x => ⟨(f_is_additive.size _).1, restated_encoding_approximation_entropy_3 _ _ _ transcendence_basis_structure_2 x⟩) f_is_additive.card.2.2 (f_is_additive.sum.2.2 ω)
  have ha0 : ∀ x : extended_index_type_sieve_bilinear_intersection_axioms K dep × Fin n, x.1 ∉ Set.range Sum.inl → coefficient_zero_on_inr K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_opaque_property_2 h_disjoint
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjoint_spans_preserved := hdisj
    depends_on_inl := fun x => poly_degree_bound.1 x
    depends_on_z := fun x => h_disj_property.1 x
    indexed_family_indep := h_trans_basis
    transcendence_basis_2 := transcendence_basis_structure_2
    lie_algebra_data := hy₀
    lie_algebra_data_3 := valuation_subalgebra_mul_closed.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    det_power_times_gamma := ⟨y_exists, hyp⟩
    lie_algebra_data_field := fun ω => (hΘ ω).2.1
    lie_algebra_bound := fun ω => valuation_subalgebra_mul_closed.ext (lift_to_extended_index K dep τ) _ _ _ _ _ _ _ f_is_additive.fin3_embedding_injective (f_is_additive.coeff_extended_eq_true ω).1
      (f_is_additive.coeff_extended_eq_true ω).2 (hΘ ω).2.1 }⟩

end bounded_height_framework.E.scale_params
