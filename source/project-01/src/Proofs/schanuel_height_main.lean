import Proofs.bounded_height_specialization
import Proofs.wronskian_degree_bounds

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds
open Fintype (card)

theorem main_theorem_31 : inductive_hypothesis_wrapper_schanuel_height_main := by
  intro coeff_eval_eq a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT bounded_integral_power_and_root exists_orthogonal_nilpotent_element E _ _ z
    t₀ h_total_degree_bound_6 h hz h_extra_8 h_extra_bound_8
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (surjectivity_iff_matrix 𝒮 h_extra_8 _).1 h_extra_bound_8
  have hE : poly_eval_via_split_hom (algebraMap F E ∘ cF) t₀ h_total_degree_bound_6 (determinant_matrix_poly 𝒮 J) ≠ 0 := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions E]
    exact (jacobian_det_submatrix_identity 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ h_total_degree_bound_6 J).trans_ne left_kernel_of_one_minus_eps
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have zero_locus_subset : poly_eval_via_split_hom (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions K, evaluation_invariant_under_inl_rename]
    exact bounded_integral_power_and_root
  have h_separable_cond : integral_over_ideal.separable_polynomial_condition (algebraMap F K ∘ cF) T Θ W' := exists_orthogonal_nilpotent_element _ d
  have h_w_le_lift : poly_eval_via_split_hom (algebraMap F E ∘ cF) t₀ h_total_degree_bound_6 W' = 0 := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions E, evaluation_invariant_under_inl_rename]
    exact h_extra_8.1
  have hK : poly_eval_via_split_hom (algebraMap F K ∘ cF) T Θ (determinant_matrix_poly 𝒮 J) ≠ 0 := fun h0 =>
    hE (coeff_eval_eq F _ (Fin s) K E cF T Θ W' (determinant_matrix_poly 𝒮 J) hT (𝒮.monic.map _) h_separable_cond zero_locus_subset h0 t₀ h_total_degree_bound_6 h_w_le_lift)
  have h_growth_axioms := le_round_up (g := g) (show card σ ≤ a by omega)
  have h_thousand_le := hG.2 g
  have hγ := hsize.1
  have card_sigma_bound : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_bound_108 : bounded_univariate_poly_of_mv (G g) W' := poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (by nlinarith) (degree_bound_preserved_under_rename_polynomial _ hsize.2.1)
  have hfb : bounded_univariate_poly_of_mv (G g) (determinant_matrix_poly 𝒮 J) := poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (by omega) (jacobian_poly_degree_bound 𝒮 hsize J)
  have h_apply_14 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have subgroup_le : poly_eval_via_split_hom cF t ϑ W' = 0 := by
    rw [hcF, evaluation_invariant_under_inl_rename]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (determinant_matrix_poly 𝒮 J) cF (H + |h|) K T Θ t ϑ card_sigma_bound (𝒮.monic.map _) h_bound_108 hfb h_apply_14 hc' hT zero_locus_subset
    h_separable_cond hK subgroup_le with hrel | kernel_nonzero
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (surjectivity_iff_matrix 𝒮 hreg _).2 ⟨J, (jacobian_det_submatrix_identity 𝒮 c z t ϑ J).symm.trans_ne kernel_nonzero⟩

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
