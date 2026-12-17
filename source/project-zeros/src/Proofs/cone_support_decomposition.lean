module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.finite_product_relation
public import Proofs.cone_sequence_construction
public import Proofs.cone_eval_mod_p
public import Proofs.cone_decomposition_validity
public import Proofs.cone_measure_pairing
public import Proofs.projection_integrability_pairing
public import Proofs.cone_parallel_hyperplane
public import Proofs.low_filtration_height
public import Proofs.constructed_object_bounds
public import Proofs.finset_sum_pair_ops
public import Proofs.zmod_coeff_map_surjective
public import Proofs.gaussian_factor_summation
public import Proofs.antipodal_normed_cone
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → option_int_type}

private theorem cone_support_scalar_mul (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    additive_combinatorics_sieve.Cone.truncate_at_j 1 (t • γ) = t • additive_combinatorics_sieve.Cone.truncate_at_j 1 γ := by
  funext j μ
  simp only [additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp

private theorem cone_localization_identity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S 1 (fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) =
      S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
  have hcg : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by
    simpa using additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent (p := p) hUI (1 : ℝ≥0)
  rw [low_filtration_decomposition.low_eq_constant_vector, S.constructed_object_factors_through_evaluation h_theta_param_2.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure.g_function_construction
  refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun l => ?_)
  rw [scaled_grid_lattice.identity_coeff_at_index]
  exact (additive_combinatorics_sieve.Cone.cone_measurable_function_identity S (additive_combinatorics_sieve.measurable_weighted_measure_properties.measurable_of_measurable_set hUo.measurableSet)
    ⟨p, additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_le_p hW hUI⟩ le_rfl
    (low_filtration_decomposition.v_d_is_independent_set (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0))) hcg)

private theorem cone_decomposition_linearity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    {T : mono_data r} (a b : ℝ≥0)
    (hT : T = a • decreasing_scalar_cone_sequence r 1 (combined_subspace U) + fun _ => additive_combinatorics_sieve.Cone.truncate_at_j 1 (b • combined_subspace U)) (u : option_int_type) :
    cone_family_by_option_int S 1 T (embedding_zmod_evaluation ι r) u =
      a • cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) u ⊞₂ b • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
  have hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) :=
    additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2
  have hUT : all_satisfy_predicate 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) := cone_separation_and_measure.open_subset_x hW hUo hUI
  have hC : all_satisfy_predicate 1 (fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) := fun _ => hst
  have h_18 : all_satisfy_predicate 1 (a • decreasing_scalar_cone_sequence r 1 (combined_subspace U)) := fun i => additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions a (hUT i)
  have hb : (fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (b • combined_subspace U)) =
      b • fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) := by
    funext i
    rw [cone_support_scalar_mul]
    rfl
  have h_ball_bound_3 : all_satisfy_predicate 1 (b • fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) :=
    fun i => additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions b (hC i)
  rw [hT, hb, cone_eval_additive S h_18 h_ball_bound_3 one_point_weighted_sum_probabilistic_independence_bounds, linear_in_first_arg S hUT a one_point_weighted_sum_probabilistic_independence_bounds, linear_in_first_arg S hC b one_point_weighted_sum_probabilistic_independence_bounds,
    cone_eval_constant_poly S hC (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds, cone_localization_identity S hW hUo hUI h_theta_param_2]

theorem fiber_sum_decomposition_cone_pairing_nonnegativity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0)
    {x : OnePoint (ZMod p) → W.M.F} (hx : ∀ v ∈ N, triple_collinearity (construction_cone_evaluation_bounds_3 S U lam ι r ℓ) (x v))
    (hxl : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (x v))
    (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (a v • combined_subspace U)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (b v • combined_subspace U)))
        (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ x v) s =
      cone_family_by_option_int S 1 (cone_indicator_family r U (limiting_density N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (embedding_zmod_evaluation ι r) (ℓ (stabilization_map_probabilistic_independence_bounds_3 N a s)) ⊞₂
        fibonacci_map_zmod_p p N x s := by
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) :=
    (S.triple_property_of_approximation h_theta_param_2 0 (r + 1)).1
  have threshold_bound_4 : S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) ⊞₂ S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) = 0 := h_le_two_s_minus_t
  have nonvanishing_period : S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) ⊞₂ S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) = 0 := by
    rw [inner_product_identities.op_commutativity]; exact threshold_bound_4
  have hP : ∀ u : option_int_type, normed_smul_metric_space.valid_params_probabilistic_independence_bounds (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1))
      (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) u) := fun u =>
    (modular_pair_constructions.relation_composition_modular_pair_constructions h_le_two_s_minus_t.symm (cone_separation_and_measure.open_set_relation_iteration S hW hUo hUI h_theta_param_2 (r := r) (ι := ι) u)).symm
  have existence_special_eigenvector : ∀ u : option_int_type, normed_smul_metric_space.valid_params_probabilistic_independence_bounds (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1))
      (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) :=
    fun u => valid_params_probabilistic_independence_bounds.box threshold_bound_4 (hP u) ((xor_zero_implies_opposite_elements nonvanishing_period).symm.smul _)
  have hUT : ∀ u : option_int_type, cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) u =
      (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) ⊞₂
        ((r : ℝ≥0) / 2) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) :=
    fun u => (valid_params_probabilistic_independence_bounds.of_stab (antipodal_smul nonvanishing_period _) ((hP u).symm.relation_smul_left _)).symm
  have hxp : ∀ v ∈ N, normed_smul_metric_space.valid_params_probabilistic_independence_bounds (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) (x v) :=
    fun v boolean_component_weight => (modular_pair_constructions.relation_composition_modular_pair_constructions h_le_two_s_minus_t.symm (hxl v boolean_component_weight)).symm
  have hmul : ∀ (t c : ℝ≥0) (u : option_int_type),
      t • cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) u ⊞₂ c • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) =
        t • (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) ⊞₂
          (t * ((r : ℝ≥0) / 2) + c) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
    intro t c u
    conv_lhs => rw [hUT u]
    rw [inner_product_identities.smul_dist_add, smul_smul, inner_product_identities.op_smul_same_add]
  have hA : ∀ v ∈ N,
      cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (a v • combined_subspace U)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (b v • combined_subspace U))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂
          x v =
        (a v • (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) ⊞₂
          x v) ⊞₂ (a v * ((r : ℝ≥0) / 2) + b v) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
    intro v boolean_component_weight
    rw [cone_decomposition_linearity S hW hUo hUI h_theta_param_2 (T := linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (a v • combined_subspace U)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (b v • combined_subspace U)))
      (a v) (b v) ?_ (ℓ v), hmul]
    · exact lipschitz_homomorphism_fiber_function.step_commute_scalar h_le_two_s_minus_t ((existence_special_eigenvector _).smul _) (hxp v boolean_component_weight) _
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [linear_weight_family, decreasing_scalar_cone_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have distance_triangle_ineq : fibonacci_map_zmod_p p N (fun v => a v • (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂
        ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) ⊞₂ x v) s =
      limiting_density N a • (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ (stabilization_map_probabilistic_independence_bounds_3 N a s)) ⊞₂
        ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) ⊞₂ fibonacci_map_zmod_p p N x s := by
    have h := weighted_sum_decomposition_probabilistic_independence_bounds_3 p W.mass (constructed_object_satisfies_property_cone_evaluation_bounds_3 S hW hUo hUI h_theta_param_2 hℓ) N
      (fun u => x (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u)) (fun v boolean_component_weight => by simpa using hx v boolean_component_weight) a
      (fun u => a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u)) (fun v _ => by simp) s
    unfold fibonacci_map_zmod_p
    simp only [construction_cone_evaluation_bounds_3, lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at h
    exact h
  have hle : limiting_density N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
    calc limiting_density N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by
          gcongr
          exact density_upper_bound_probabilistic_independence_bounds N a
      _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self
  have hT : cone_family_by_option_int S 1 (cone_indicator_family r U (limiting_density N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (embedding_zmod_evaluation ι r)
      (ℓ (stabilization_map_probabilistic_independence_bounds_3 N a s)) =
        limiting_density N a • (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ (stabilization_map_probabilistic_independence_bounds_3 N a s)) ⊞₂
          ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) ⊞₂
        (∑ v ∈ N, (a v * ((r : ℝ≥0) / 2) + b v)) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
    rw [cone_decomposition_linearity S hW hUo hUI h_theta_param_2 (T := cone_indicator_family r U (limiting_density N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2)))
      (limiting_density N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) - limiting_density N a * (r : ℝ≥0) / 2) ?_ _, hmul]
    · congr 2
      have e : limiting_density N a * ((r : ℝ≥0) / 2) = limiting_density N a * (r : ℝ≥0) / 2 := by ring
      rw [e, add_tsub_cancel_of_le hle]
      exact Finset.sum_congr rfl fun v _ => by ring
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [cone_indicator_family, decreasing_scalar_cone_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
  rw [lipschitz_homomorphism_fiber_function.sum_congr_fun N s hA,
    additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion.cone_construction_add_smul h_le_two_s_minus_t (fun v boolean_component_weight => valid_params_probabilistic_independence_bounds.box threshold_bound_4 ((existence_special_eigenvector _).smul _) (hxp v boolean_component_weight))
      (fun v => a v * ((r : ℝ≥0) / 2) + b v) s, distance_triangle_ineq, hT,
    lipschitz_homomorphism_fiber_function.step_commute_scalar h_le_two_s_minus_t ((existence_special_eigenvector _).smul _) (lipschitz_homomorphism_fiber_function.relation_at N s h_le_two_s_minus_t hxp) _]

end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
