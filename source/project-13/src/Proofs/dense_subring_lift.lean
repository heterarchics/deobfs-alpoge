import Proofs.shifted_submodule_measure
import Proofs.convex_comb_norm_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space probabilistic_independence_bounds

private def dense_subring_structure_construction {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    {n : ℕ} {η l : ℝ}
    (T : algebraic_cocycle_data D n η l) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : tower_data_probabilistic_independence_bounds W n l η where
  G := T.G
  q := T.q
  f := T.f
  S_G_at_zero_is_zero E _ := T.S_G_at_zero_is_zero E
  S_G_is := T.S_G_is
  h_le_refl j hj := T.g_monotone_in_gamma j j le_rfl hj
  g_negation_symmetry j hj E hE := by simpa using T.S_G_unit_scaling_invariant j hj (-1) E hE
  cocycle_well_defined j hj E E' _ _ := T.cocycle_well_defined j hj E E'
  g_monotone_in_gamma := T.g_bounded_by_lambda_W
  norm_moment_bound j hj E hE := ⟨(T.S_G_dense_approximation_value j hj E hE).2, canonical_submodule_pair.T_G_in_set T (by linarith [h.prime_bound]) hj hE⟩
  lift_interpolation_properties j hj α hα := by
    simpa only [canonical_submodule_pair.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  tower_eval_le_scaled j hj α hα := by
    simpa only [canonical_submodule_pair.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  convex_comb_T_G_bounds _ hj _ hα _ hE := canonical_submodule_pair.convex_comb_T_G_bounds T hj h hα hE
  h_eqv_measurable := T.h_eqv_measurable
  q_satisfies_indexed_norm_entropy_fiber_3 := T.q_satisfies_indexed_norm_entropy_fiber_3
  cocycle_norm_bound := T.cocycle_norm_bound
  lifted_G_satisfies_condition := T.lifted_G_satisfies_condition
  f_eval_valuation_le_one := T.lifted_G_le_W
  norm_sq_eq_log_p := T.norm_sq_eq_log_p
  moment_bound j hj E₁ E₂ hE := (T.lift_output_integrality j hj 1 le_rfl E₁ E₂ hE).2.2.2
  p_div_congruence j hj _ _ _ _ hE hs := canonical_submodule_pair.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_congruence (y := modular_function_space.mul (upper_endpoint_nnreal η l) (T.G j))
      (T.cocycle_action j hj) hE hs
  truncated_statement_p7 _ hj _ hr _ _ hE := canonical_submodule_pair.truncated_statement_p7 T hj hE h.prime_bound hr
  h_nonpositive_field j hj ρ hρ E hE := ⟨(T.lift_q_distance_bound j hj ρ hρ).1.top_and_satisfy E hE,
      (T.lift_q_distance_bound j hj ρ hρ).2 E hE⟩
  prob_indep_bound_4 j hj ϱ h_kernel_cond E E' hE := by
    have line : probabilistic_independence_bounds.span_scaled_element E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [probabilistic_independence_bounds.span_scaled_element, Int.cast_natCast]
    exact line ▸ T.cocycle_shift_bound j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_kernel_cond) E E' hE
  truncated_statement_alpha_bound _ hj _ _ s _ _ _ hk hc hα hα₁ hE := canonical_submodule_pair.truncated_statement_alpha_bound T hj hE hk hc h hα hα₁ s
  distance_approximation_bound_convolution_shift_and_tower_norm_bounds _ hj _ _ s _ _ hk hc hE := canonical_submodule_pair.distance_approximation_bound_convolution_shift_and_tower_norm_bounds T hj hE hk hc s

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def lifted_structure_exists {l : ℝ} (S : dense_embedding_data W n l η) : Prop :=
  ∃ (D : dense_data_structure S.W) (L : step_finite_decomposition D η l), ∀ j, S.T.G j = (L.G j).up n

end bounded_height_framework.E.lattice_approximation_construction
