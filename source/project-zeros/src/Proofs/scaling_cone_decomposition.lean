module
public import Proofs.measure_convolution_construction
public import Proofs.cone_sequence_construction
public import Proofs.finite_product_relation
public import Proofs.cone_eval_mod_p
public import Proofs.cone_construction_properties
public import Proofs.cone_decomposition_validity
public import Proofs.cone_measure_pairing
public import Proofs.weighted_measure_properties
public import Proofs.projection_integrability_pairing
public import Proofs.low_filtration_height
public import Proofs.constructed_object_bounds
public import Proofs.finset_sum_pair_ops
public import Proofs.zmod_coeff_map_surjective
public import Proofs.antipodal_normed_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem scaling_identity_on_open_set (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) :
    cone_with_integer_shift S 1 (constant_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) 0 = (r : ℝ≥0) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
  have hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) :=
    additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have mem_v : constant_scalar_cone_sequence r 1 (combined_subspace U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) := by
    funext i k μ
    simp only [constant_scalar_cone_sequence, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hT : all_satisfy_predicate 1 (constant_scalar_cone_sequence r 1 (combined_subspace U)) := by
    rw [mem_v]
    intro i
    exact additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions _ hst
  have hcg : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by
    simpa using additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent (p := p) hUI (1 : ℝ≥0)
  have e1 : cone_with_integer_shift S 1 (constant_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) 0 = additive_combinatorics_sieve.Cone.cone_module_from_family S 1 (constant_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) :=
    cone_eval_constant_poly S hT (fun _ => rfl) construction_cone_separation_and_measure_2 (some 0)
  rw [e1, mem_v, additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S (fun _ => hst) _ construction_cone_separation_and_measure_2]
  congr 1
  rw [low_filtration_decomposition.low_eq_constant_vector, S.constructed_object_factors_through_evaluation h_theta_param_2.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure.g_function_construction
  refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun l => ?_)
  rw [scaled_grid_lattice.identity_coeff_at_index]
  exact (additive_combinatorics_sieve.Cone.cone_measurable_function_identity S (additive_combinatorics_sieve.measurable_weighted_measure_properties.measurable_of_measurable_set hUo.measurableSet)
    ⟨p, additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_le_p hW hUI⟩ le_rfl
    (low_filtration_decomposition.v_d_is_independent_set (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0))) hcg)

theorem shift_pt_simp (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (v : option_int_type) :
    (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v ⊞₂ cone_with_integer_shift S 1 (constant_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) 0) ⊞₂
        (3 * ((r : ℝ≥0) / 2)) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) = def_height_bounds_and_constructions_3 S U lam ι r v := by
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) :=
    (S.triple_property_of_approximation h_theta_param_2 0 (r + 1)).1
  have h_28 := modular_pair_constructions.relation_composition_modular_pair_constructions h_le_two_s_minus_t.symm (open_set_relation_iteration S hW hUo hUI h_theta_param_2 (r := r) (ι := ι) v)
  rw [scaling_identity_on_open_set S hW hUo hUI h_theta_param_2]
  unfold def_height_bounds_and_constructions_3
  set Z := S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) with one_point_weighted_sum_probabilistic_independence_bounds
  set N := S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) with hN
  set A := cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v with hA
  set c : ℝ≥0 := 3 * ((r : ℝ≥0) / 2) with h_c_def_4
  have threshold_bound_4 : Z ⊞₂ N = 0 := h_le_two_s_minus_t
  have nonvanishing_period : N ⊞₂ Z = 0 := h_le_two_s_minus_t.symm
  have prime_int_p : valid_params_probabilistic_independence_bounds N Z Z := (xor_zero_implies_opposite_elements threshold_bound_4).symm
  have e1 : A ⊞₂ (r : ℝ≥0) • Z ⊞₂ c • N = A ⊞₂ ((r : ℝ≥0) • Z ⊞₂ c • N) :=
    valid_params_probabilistic_independence_bounds.associativity_x (antipodal_smul nonvanishing_period c) (h_28.relation_smul_left c) ((prime_int_p.smul _).relation_smul_left c)
  have hc : (r : ℝ≥0) / 2 + r = c := by
    rw [h_c_def_4]
    exact NNReal.eq (by push_cast; ring)
  have e2 : (r : ℝ≥0) • Z ⊞₂ c • N = ((r : ℝ≥0) / 2) • N := by
    have h := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility nonvanishing_period (relation_at_zero N Z) ((r : ℝ≥0) / 2) (r : ℝ≥0)).2
    simp only [midpoint_zero_left] at h
    rw [hc] at h
    rw [op_commutativity]
    exact h
  rw [e1, e2]

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
