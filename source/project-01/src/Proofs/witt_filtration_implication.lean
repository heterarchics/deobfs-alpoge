import Proofs.witt_vector_filtration_18

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

theorem five_hypotheses_implication_chain_witt_vector_valuation_filtration_3 : existence_of_degree_bounded_polynomials → coefficient_membership_submodule_witt_vector_valuation_filtration_3_2 → coefficient_membership_ideal_product_witt_vector_valuation_filtration_3_2 →
    extended_coefficient_membership_witt_vector_valuation_filtration_3_2 → vanishing_under_unit_condition_witt_vector_valuation_filtration_3_2 → ax_hth_extended_step := by
  intro hC hL hO hR bounded_analytic p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    h_homogeneous_in_set hxv hu h_last_component_16 hI hA
  by_cases main_approximation_existence_e7_padic_matrix_and_dense_action : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have h_log_height_nonneg_2 := bounded_analytic p m t k K S σ ν ρ Q x main_approximation_existence_e7_padic_matrix_and_dense_action h_homogeneous_in_set (IsUnit.of_mul_eq_one _ ha')
    subst h_log_height_nonneg_2
    have h0 : edge_point p m x v (0 : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) = 0 := by simp [edge_point]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have t_le_k : t ≤ k := Nat.le_of_not_lt main_approximation_existence_e7_padic_matrix_and_dense_action
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk t_le_k hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        h_last_component_16 hI')
      (fun I' hI' h_const_apply => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ h_homogeneous_in_set
        (fun l => (hxv l).1) hu hg hI' h_const_apply) hI hA

end bounded_height_framework_2.witt_vector_valuation_filtration
