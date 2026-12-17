module

public import Proofs.minor_divisibility_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B T : Type} [CommRing B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem tensor_product_of_basis_elements (β : Fin F.order → F.base_type) :
    ∏ i, (base_change_pole_unit F B T (β i) : T ⊗[B] normalized_weyl_element B F.coord) =
      (1 : T) ⊗ₜ[B] graded_component_map_valuation_ring_division_transfer B F.coord F.origin F.order
        ⟨finsupp_single_sum F.coord β, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ := by
  have h : graded_component_map_valuation_ring_division_transfer B F.coord F.origin F.order
      ⟨finsupp_single_sum F.coord β, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ =
        ∏ i, (ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin (β i) : normalized_weyl_element B F.coord) := by
    apply Subtype.ext
    simp [graded_component_map_valuation_ring_division_transfer, ratio_is_unit, finsupp_single_sum, Finset.prod_div_distrib]
  rw [h, ← Algebra.TensorProduct.includeRight_apply, map_prod]
  rfl

theorem main_theorem_11 : prior_hypotheses_implies_linear_independence := by
  intro group_convolution_form h_point_eq R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ cone_satisfaction_2 h_log_height_4 hp_prime_exists A _ x ht_result
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := π.exists_point A (x.comp (algebraMap B T))
    obtain ⟨e', coroot_commutes_with_other_e⟩ :=
      h_point_eq B K F.base_type T A F.coord F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin x e cone_satisfaction_2.2.1 he
    have eventually_near_zero : 𝒟.adjoin_subalgebra 𝒟.origin = ratio_subalgebra_descent_data_frobenius_lifting T (base_change_pole_unit F B T) F.origin := by
      rw [h_log_height_4.2.2.2.1, h_log_height_4.2.2.2.2.2.1]
    refine ⟨e'.comp (Subalgebra.equivOfEq _ _ eventually_near_zero : _ →+* _), fun w => ?_⟩
    simpa using coroot_commutes_with_other_e w
  · obtain ⟨β, hβ⟩ := π.independent A (x.comp (algebraMap B T)) ht_result
    refine ⟨β, ?_⟩
    convert hβ using 1
    funext b ⟨E, j, l⟩
    exact congrArg x (group_convolution_form R K g F B T π 𝒟 μ h_log_height_4 hp_prime_exists _ _
      ((hp_prime_exists.1 (β b)).trans (tensor_product_of_basis_elements (β b))) E j l)

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
