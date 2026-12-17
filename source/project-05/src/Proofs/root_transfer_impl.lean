module
public import Proofs.aeval_tower_extension
public import Proofs.galois_valuation_approximation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

open bounded_dependence_approximation chart_compatible_derivations galois_valuation_approximation_2 in
theorem polynomial_root_transfer_implication : bounded_dependence_approximation := by
  intro G G' left_kernel_of_one_minus_eps hT all_evals_vanish h_holomorphic_inv h_param_scheme S g θ hA L _ _ _ _ δ h_proof_var b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, morphism_evaluation_at_points, h_eval_at_points, h_mem_z, hn, cont_diff_composed, hV, trans_basis_struct, hfh, hfe, h_factor_four, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hinv⟩ :=
    existence_of_extension_field_with_structure left_kernel_of_one_minus_eps.1 hT all_evals_vanish h_holomorphic_inv h_param_scheme S hA hδ hH he h0
  have h_pow_le_pow_6 : G^[5] g + 15 ≤ G^[20] g := by
    have := left_kernel_of_one_minus_eps.1.iterate_growth_bound_growing_function_iteration_bounds 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := iterate_triple_bound left_kernel_of_one_minus_eps.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', cont_diff_composed.trans (iterate_bound_under_domination left_kernel_of_one_minus_eps h5), hV.mono (iterate_bound_under_domination left_kernel_of_one_minus_eps hbound), trans_basis_struct, hfe,
    fun p x hx hxo h_contradiction => ?_⟩
  have prime_int_p : Z.structure_equivalence_under_substitution S.E p := by
    have : p ∈ S.frobenius_twisted_vector Z := by rw [h_mem_z]; trivial
    exact this
  obtain ⟨J, hJ1, -, modular_estimates⟩ := existence_of_additive_subgroup_pair S morphism_evaluation_at_points h_eval_at_points hx hxo prime_int_p
  obtain ⟨p', hp', h_prime_witness⟩ := hJ1 Φ f h_factor_four o he.1 h_contradiction
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_nearby => ?_⟩
  · have divisibility_prop := pair_in_ideal_from_vanishing hJ1 morphism_evaluation_at_points hx he.1 hxo
    have := J.sub_mem h_prime_witness (J.nsmul_mem divisibility_prop n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact divisibility_implies_add_subgroup_membership hH nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (modular_estimates _ _ this)
  · obtain ⟨σ, map_homogeneous_eq, h_phi_4⟩ := hinv s hs
    obtain ⟨w', h_compat_6, h_add_const_compat⟩ := add_constant_preserves_compatibility S morphism_evaluation_at_points h_eval_at_points hx hxo prime_int_p s
    have continuous_within_at := map_homogeneous_bind_compatibility S morphism_evaluation_at_points (σ : Ω →ₐ[S.E] Ω) (by rw [map_homogeneous_eq]; exact h_compat_6) hfh h_factor_four
    rw [h_phi_4] at continuous_within_at
    obtain ⟨v, boolean_component_weight, hvy⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hy h_add_const_compat
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => eval_bind_smul_homogeneous hvy (hfh l)
    obtain ⟨q, hq, h_mem_15⟩ := hJ1 Φ _ continuous_within_at o he.1 (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact mul_ne_zero (pow_ne_zero _ boolean_component_weight) h_nearby)
    have h0q := J.sub_mem h_mem_15 h_prime_witness
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (triviality_from_base_field S (modular_estimates _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N boolean_component_weight))
    have h_sum_elim_eq_2 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [homogeneous_form_eval_diophantine_approximation_main_2, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N boolean_component_weight)]
    rw [← hqp, h_sum_elim_eq_2]
    exact hq'

end valuation_height_bounds_4.derivation_height_main
