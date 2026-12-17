import Proofs.orbit_growth_bounds
import Proofs.lie_subalgebra_fiber_membership
import Proofs.diagonalization_degree_one

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.galois_root_adjoin
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure

theorem vanishing_iff_original (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) : good_params_divisible_by_three_diophantine_approximation_bounds_8 := fun g => theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g)
    (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (brumerkraemer_bound a d weighted_matrix_sum al g))) fun M M0 ⟨⟨c, h_main_conditions, h_mu_property⟩, weighted_matrix_sum, a0⟩ block_matrix_type r B κ _ θ 𝒯 b => by
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c h_main_conditions h_mu_property
  obtain ⟨⟨hl_bound, product_height⟩, -⟩ := a.b.exists_reduction_family_2 g r M c h_main_conditions h_mu_property
  obtain ⟨𝒟, -⟩ := good_triples_height.siegel_parabolic_covering.diagonalization_with_degree_one a.l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated product_height
  obtain ⟨b_element, monomial_to_poly⟩ := (weighted_matrix_sum r ⊥ 𝒟 block_matrix_type B κ θ 𝒯 b).1
  refine ⟨⟨M0, block_matrix_type, ⟨c, h_main_conditions, h_mu_property⟩, 𝒯, b⟩, ⟨b_element, monomial_to_poly⟩, fun x m z m' => ⟨fun ⟨s, s0, e⟩ => ?_, ?_⟩, a0 r ⊥ 𝒟 block_matrix_type B κ θ 𝒯 b⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 (monomial_to_poly.ne z m')
    obtain ⟨n1, shift_two⟩ := mul_ne_zero_iff.1 n
    obtain ⟨degree_triple, square_cubic_bound⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((congrFun e k).symm.trans_ne n))
    obtain ⟨γ, u, e1⟩ := graded_alg_hom_iterated.sep _ m.1 _ m'.1 ⟨_, div_ne_zero (mul_ne_zero s0 square_cubic_bound) shift_two, funext fun i =>
      (eq_div_of_mul_eq shift_two (congrFun e (i, k.2))).trans (by simp only [slice_by_index, Pi.smul_apply, smul_eq_mul]; ring)⟩
    obtain ⟨δ, v, e2⟩ := (b.sep _ m.2 _ m'.2).1 ⟨_, div_ne_zero (mul_ne_zero s0 degree_triple) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [slice_by_index, Pi.smul_apply, smul_eq_mul]; ring)⟩
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e1 e2⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    obtain ⟨s, s0, e⟩ := ((graded_alg_hom_iterated.mem γ).1 u).2 _ m.1
    obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
end diophantine_approximation_bounds_7.galois_root_adjoin
