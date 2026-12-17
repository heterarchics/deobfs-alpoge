import Proofs.roth_theorem_height_bound
import Proofs.wronskian_degree_bounds

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds
open Fintype (card)

theorem trivial_implication_to_integer_specialization : integer_data_specialization_preservation := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, exists_orthogonal_nilpotent_element, hreg, _⟩ ⟨E, _, _, t₀, h_total_degree_bound_6, h_extra_8, h_extra_bound_8⟩
  set box_theta_transform : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with mat_vec_eq_delta
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ box_theta_transform =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [mat_vec_eq_delta, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (surjectivity_iff_matrix 𝒮 h_extra_8 _).1 h_extra_bound_8
  have hE : poly_eval_via_split_hom (algebraMap ℚ E ∘ box_theta_transform) t₀ h_total_degree_bound_6 (determinant_matrix_poly 𝒮 J) ≠ 0 := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions E]
    exact (jacobian_det_submatrix_identity 𝒮 _ (fun b k => (z b k : E)) t₀ h_total_degree_bound_6 J).trans_ne left_kernel_of_one_minus_eps
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have zero_locus_subset : poly_eval_via_split_hom (algebraMap ℚ K ∘ box_theta_transform) t ϑ W' = 0 := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions K, evaluation_invariant_under_inl_rename]
    exact hreg.1
  have h_separable_cond : integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ box_theta_transform) t ϑ W' := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions K]
    exact monic_preserved_under_inl_rename z 𝒮.monic exists_orthogonal_nilpotent_element
  have h_w_le_lift : poly_eval_via_split_hom (algebraMap ℚ E ∘ box_theta_transform) t₀ h_total_degree_bound_6 W' = 0 := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions E, evaluation_invariant_under_inl_rename]
    exact h_extra_8.1
  have hK := nonvanishing_transfer_across_fields_wronskian_degree_bounds box_theta_transform (determinant_matrix_poly 𝒮 J) (𝒮.monic.map _) hT zero_locus_subset h_separable_cond h_w_le_lift hE
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions K] at hK
  exact (surjectivity_iff_matrix 𝒮 hreg _).2 ⟨J, (jacobian_det_submatrix_identity 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end bounded_height_framework_2.V.height_bound_roth_theorem
