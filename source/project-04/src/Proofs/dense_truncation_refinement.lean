module
public import Proofs.tower_lift_interpolation
import all Proofs.tower_lift_interpolation
import Proofs.zmod_gauss_sum_reduction
import Proofs.lift_convex_combination_bound

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.approximation_data_height_comparison_framework
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

open lift_reduction_interpolation in
theorem exists_sup_shift [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (T : step_finite_decomposition D η l) (n : ℕ) :
    ∃ T' : algebraic_cocycle_data D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq of_target using T.step
  have hG := T.good
  have hf := fun j => (O j).lift_one_one_map h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (lift_one_plus (T.G j)).up n
    q j := (T.q j).up n
    S_G_at_zero_is_zero E := by rw [T.zero]
    S_G_is j hj := up_preserves_property_lift_interpolation_and_zmod_reduction_2 hj (hG j).Z_equiv
    cocycle_well_defined j hj E E' := up_congruence_mod_p_pow hj _
    S_G_unit_scaling_invariant j hj β E := up_preserves_unit_scaling_invariance_lift_interpolation_and_zmod_reduction_2 hj (hG j).unit β
    g_monotone_in_gamma j j' := T.le_pow_two_mono h
    g_bounded_by_lambda_W j hj := up_preserves_le_lift_interpolation_and_zmod_reduction_3 hj (hG j).Z_equiv.eqv ((hG j).G_le_W h)
    S_G_dense_approximation_value j hj E hE := ⟨((hG j).G_up_n_properties h hj).2.2.2.2.1 E hE, (hG j).rep_norm_squared h (exponential_sum_preserved_under_reduction hj hE)⟩
    S_G_relation j hj := ((hG j).G_up_n_properties h hj).2.2.2.2.2
    shifted_proper_analytic j hj L L' hL := by simpa only [one_smul] using lift_congruence_invariance h (hG j) hj (hG' j) hL
    lifted_G_satisfies_condition j hj := up_preserves_property_lift_interpolation_and_zmod_reduction_2 hj (hf j).Z_equiv
    lifted_G_le_W j hj := up_preserves_le_lift_interpolation_and_zmod_reduction_3 hj (hf j).Z_equiv.eqv ((hG j).lifted_G_le_W h)
    norm_sq_eq_log_p j hj E hE := ((hG j).lifted_G_inner_product_and_norm h (exponential_sum_preserved_under_reduction hj hE)).2
    h_cocycle_well_def j hj E E' := up_congruence_mod_p_pow hj _
    lifted_G_le_itself j hj := lift_reduction_interpolation.le_pow_two_mono hj ((hG j).lifted_G_le_itself h)
    lifted_G_additive_shift j hj L L' hL := by simpa only [one_smul] using lift_congruence_invariance h (hG j) hj (hf j) hL
    cocycle_le j hj := lift_reduction_interpolation.le_pow_two_mono hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    h_eqv_measurable j hj := up_preserves_property_lift_interpolation_and_zmod_reduction_2 hj (hq j).Z_equiv
    q_congruence j hj E E' := up_congruence_mod_p_pow hj _
    unit_of_q_unit j hj β E := up_preserves_unit_scaling_invariance_lift_interpolation_and_zmod_reduction_2 hj (fun β _ => (hq j).mem_and_inv_mem_implies_reduction_nonzero h (hG j) β) β
    q_le_self j hj := lift_reduction_interpolation.le_pow_two_mono hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    q_satisfies_indexed_norm_entropy_fiber_3 j hj := up_preserves_le_scalar_bound hj (hq j).Z_equiv.eqv (hq j).le
    cocycle_norm_bound j hj E hE := lift_norm_bound h (hG j) (hq j) hj.le (exponential_sum_preserved_under_reduction hj hE)
    cocycle_action j hj L L' := lift_congruence_invariance h (hG j) hj (hq j)
    lift_interpolation_properties j hj α := lift_interpolation_properties h (hG j) hj (hG' j)
    lift_interpolation_inner_product j hj α hα α' hα' E := lift_interpolation_inner_product h (hG j) hj (hG' j) hα hα'
    lift_interpolation_congruence j hj α hα L L' := lift_interpolation_congruence h (hG j) hj (hG' j) hα
    lift_output_integrality j hj α hα E E' := lift_output_integrality h (hG j) hj (hG' j) (hq j) hα
    lift_sum_decomposition j hj x hx E₁ E₂ := lift_sum_decomposition h (hG j) hj (hG' j) (hq j) hx
    lift_q_distance_bound j hj ρ hρ := lift_q_distance_bound h (hG j) hj (hq j) hρ (of_target j ρ hρ)
    cocycle_shift_bound j hj c ϱ h_kernel_cond E E' := up_preserves_scaled_shift_bound h (hG j) hj h_kernel_cond
    lift_sum_approximation_bound j hj α hα C E₁ E₂ s := lift_sum_approximation_bound h (hG j) hj (hG' j) hα C s
    lift_sum_phi_distance_bound j hj C E₁ E₂ s := lift_sum_phi_distance_bound h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.approximation_data_height_comparison_framework
