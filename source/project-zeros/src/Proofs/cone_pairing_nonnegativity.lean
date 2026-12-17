module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding

public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.cone_support_properties
public import Proofs.cone_support_decomposition
public import Proofs.weight_preserving_vanishing
public import Proofs.cone_eval_mod_p
public import Proofs.cone_separation_identity
public import Proofs.finite_product_relation
public import Proofs.pairing_nonnegativity
public import Proofs.weighted_sum_relations
public import Proofs.orthogonal_lift_decomposition
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.galois_descent_morphism
public import Proofs.perturbed_embedding_order
public import Proofs.product_mmf_pairing
public import Proofs.finset_sum_pair_ops
public import Proofs.antipodal_normed_cone
public import Proofs.cone_integral_weight

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}

private theorem nonneg_cone_pairing_nonnegativity (a b : mono_data r) : 0 ≤ cone_pairing_sum p 1 a b := by
  unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic inner_product_module_map_teichmuller
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun μ => ?_
  positivity

private theorem squared_eq_diag {a : mono_data r} (ha : all_satisfy_predicate 1 a) (ι : ℕ ↪ ℕ) (w : option_int_type) :
    norm_from_origin (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w) ^ 2 = cone_pairing_sum p 1 a a := by
  have hU : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2 (ι := ι)
  rw [← norm_sq_eq_sq_norm]
  exact cross_eval_same_residue S ha ha hU w

private theorem orthogonality_and_vanishing (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → option_int_type} (hℓ : ∀ v, (ℓ v).mk_word p = v)
    {a : mono_data r} (ha : all_satisfy_predicate 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : option_int_type) {y : W.M.F}
    (hy : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W y) :
    triple_collinearity (construction_cone_evaluation_bounds_3 S U lam ι r ℓ) (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w ⊞₂ y) ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)))
        (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w ⊞₂ y) := by
  refine ⟨?_, galois_descent_heights.between_add_closed (S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)).1.symm
    (weight_preserving_set_from_vanishing S hW hUo hUI h_theta_param_2 ha haU w) (weight_preserving_set_from_good_point S hW hUo hUI h_theta_param_2 hy)⟩
  have h1 := vanishing_coefficient_membership S (ι := ι) hW hUo hUI h_theta_param_2 hℓ ha haU w
  have h2 := neighborhood_membership S (ι := ι) (r := r) hW hUo hUI h_theta_param_2 hℓ hy
  have hT := constructed_object_satisfies_property_cone_evaluation_bounds_3 S (ι := ι) (r := r) hW hUo hUI h_theta_param_2 hℓ
  rw [one_point_lattice_measure_convolution.collinear_three_points_iff (p := p)] at h1 h2 ⊢
  have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    intro h
    exact zero_ne_one (OnePoint.coe_injective h)
  have h_coeff_zero : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have const_integrable : ((1 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  exact ⟨galois_descent_heights.between_add_closed (hT.top_relation _ _ height_zero_one_bound_2) h1.1 h2.1, galois_descent_heights.between_add_closed (hT.top_relation _ _ h_coeff_zero) h1.2.1 h2.2.1,
    galois_descent_heights.between_add_closed (hT.top_relation _ _ const_integrable) h1.2.2 h2.2.2⟩

private theorem nonneg_pair (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → option_int_type} (hℓ : ∀ v, (ℓ v).mk_word p = v) {a : mono_data r} (ha : all_satisfy_predicate 1 a)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) (w v : OnePoint (ZMod p)) :
    0 ≤ inner_product_form (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ w)) (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) (ℓ v)) := by
  have hU : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2 (ι := ι)
  have hUT := cone_separation_and_measure.open_subset_x (r := r) hW hUo hUI
  by_cases hwv : w = v
  · subst hwv
    rw [cross_eval_same_residue S hUT ha hU]
    exact nonneg_cone_pairing_nonnegativity _ _
  · have hc : option_int_type.mk_word p (ℓ v) ≠ option_int_type.mk_word p (ℓ w) := by rw [hℓ, hℓ]; exact Ne.symm hwv
    rw [cross_eval_distinct_mod_p S hUT ha cone_separation_and_measure.construction_cone_separation_and_measure_3.1                             bilinear_form_add_left_pointwise_product_bilinear_shift hU hc]
    exact nonneg_cone_pairing_nonnegativity _ _

private theorem row_update_pair (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → option_int_type} (hℓ : ∀ v, (ℓ v).mk_word p = v)
    (N : Finset (OnePoint (ZMod p))) {shift_erase : OnePoint (ZMod p) → mono_data r} (hr : ∀ v, all_satisfy_predicate 1 (shift_erase v))
    (ball_subset_x : ∀ v, ∀ i j, ∀ μ ∈ U, shift_erase v i j μ = 0) (hrf : ∀ v, modulus_growth_condition_sieve_constructions p (shift_erase v))
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W (y v))
    (δ σ : ℝ≥0) (w s : OnePoint (ZMod p)) :
    inner_product_form (cone_family_by_option_int S 1 (cone_indicator_family r U δ σ) (embedding_zmod_evaluation ι r) (ℓ w))
      (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) = 0 := by
  set x : OnePoint (ZMod p) → W.M.F := fun v => cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v with h_x_def
  set Y := fibonacci_map_zmod_p p N x s with h_y_def_4
  set canonical_lift_to_function := S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) with h_canonical_lift_def
  set h_product_ne_bot := S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) with h_def_5
  have hU : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2 (ι := ι)
  obtain ⟨h_le_two_s_minus_t, h_n_inl, struct_factor_bound_def⟩ := S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)
  have z_not_in_lattice : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (0 + 1)) ι (r + 1)) canonical_lift_to_function := low_filtration_decomposition.cone_membership_at_low_bound S h_theta_param_2.pf le_rfl
  have h_kappa_in_set : is_nonpositive_on_special_set canonical_lift_to_function := by
    rw [h_canonical_lift_def, low_filtration_decomposition.low_as_finset_sup S h_theta_param_2.pf]
    exact (low_filtration_decomposition.partial_sum_independence_and_support (fun l => low_filtration_decomposition.g_output_in_cone S h_theta_param_2.pf (low_filtration_decomposition.v_d_is_independent_set l)) (r + 1)).1
  have base_result_concludes_main_package : canonical_lift_to_function ⊞₂ h_product_ne_bot = 0 := h_le_two_s_minus_t
  have h_is_open : h_product_ne_bot ⊞₂ canonical_lift_to_function = 0 := by rw [op_commutativity]; exact base_result_concludes_main_package
  have h_pos_zero_two : ∀ v ∈ N, inner_product_form (x v) canonical_lift_to_function = 0 ∧ inner_product_form (x v) h_product_ne_bot = 0 := by
    intro v boolean_component_weight
    obtain ⟨-, h_y_pow_ne_zero, hyz⟩ := orthogonal_in_cone_inner_product_zero (modular_pair_constructions.symmetry_of_condition h_le_two_s_minus_t) ⟨h_n_inl, modular_pair_constructions.membership_iff_modular_pair_constructions.2 struct_factor_bound_def⟩
      ⟨h_kappa_in_set, modular_pair_constructions.membership_iff_modular_pair_constructions.2 z_not_in_lattice⟩ (hy v boolean_component_weight)
    have t1 := spectral_character_approximation.finsupp_weighted_constructions.quadratic_form_nonneg_lower_bound S (ι := ι) h_theta_param_2 (hr v) (ball_subset_x v) (ℓ v)
    have t2 := spectral_character_approximation.finsupp_weighted_constructions.nonneg_with_S S (ι := ι) h_theta_param_2 (hr v) (ball_subset_x v) (ℓ v)
    change 0 ≤ inner_product_form (cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v)) canonical_lift_to_function at t1
    change 0 ≤ inner_product_form (cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v)) h_product_ne_bot at t2
    have choice_2_aI1_n1_le_k0_2T := additive_pairing canonical_lift_to_function (cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v)) (y v)
    have choice_a_n1_bound := additive_pairing h_product_ne_bot (cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v)) (y v)
    have o := antipodal_inner_product_nonpos base_result_concludes_main_package (x v)
    rw [inner_symm_normed_cone_structure canonical_lift_to_function, inner_symm_normed_cone_structure canonical_lift_to_function, inner_symm_normed_cone_structure canonical_lift_to_function] at choice_2_aI1_n1_le_k0_2T
    rw [inner_symm_normed_cone_structure h_product_ne_bot, inner_symm_normed_cone_structure h_product_ne_bot, inner_symm_normed_cone_structure h_product_ne_bot] at choice_a_n1_bound
    rw [inner_symm_normed_cone_structure] at h_y_pow_ne_zero hyz
    constructor <;> linarith
  have yz_snd_ne_zero : inner_product_form Y canonical_lift_to_function = 0 := sc_teichmuller_lift.weight_vanishes_on_shifted_sum base_result_concludes_main_package h_pos_zero_two s
  have h_strict_witness : inner_product_form Y h_product_ne_bot = 0 := sc_teichmuller_lift.weight_vanishes_on_shifted_sum h_is_open (fun v boolean_component_weight => (h_pos_zero_two v boolean_component_weight).symm) s
  obtain ⟨w', hw'⟩ : ∃ w' : OnePoint (ZMod p), w' ≠ w := by
    by_cases hs : w = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, Ne.symm hs⟩
  have existence_special_eigenvector : ∀ u : OnePoint (ZMod p), ∀ v ∈ N, 0 ≤ inner_product_form (x v) (cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ u)) := by
    intro u v boolean_component_weight
    have e1 := nonneg_pair S hW hUo hUI ι hℓ (hr v) (hrf v) u v
    have e2 : inner_product_form (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ u)) (y v) = 0 :=
      inner_orthogonal_complement_zero (cone_eval_is_integral S (cone_separation_and_measure.open_subset_x hW hUo hUI) hU _) (cone_integral_properties.additive_combination_existence_cone_integral_properties S (cone_separation_and_measure.open_subset_x hW hUo hUI) ι _)
        (hy v boolean_component_weight)
    have choice_2_aI1_n1_le_k0_2T := additive_pairing (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ u)) (cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v)) (y v)
    have choice_a_n1_bound := additive_pairing (x v) (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ u)) (((r : ℝ≥0) / 2) • h_product_ne_bot)
    rw [inner_smul_right_normed_cone_structure, (h_pos_zero_two v boolean_component_weight).2, mul_zero] at choice_a_n1_bound
    rw [inner_symm_normed_cone_structure (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ u)) (x v)] at choice_2_aI1_n1_le_k0_2T
    change _ ≤ inner_product_form (x v) (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_product_ne_bot) at choice_a_n1_bound
    have : inner_product_form (x v) (cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ u)) =
        inner_product_form (x v) (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_product_ne_bot) := rfl
    linarith
  have aeval_gen_zero : option_int_type.mk_word p (ℓ w) ≠ option_int_type.mk_word p (ℓ w') := by rw [hℓ, hℓ]; exact Ne.symm hw'
  have embed_pair_zero : cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ w) ⊞₂ cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ w') = 0 :=
    cone_separation_and_measure.cone_separation_property_cone_separation_and_measure S hW hUo hUI h_theta_param_2 aeval_gen_zero
  have h_inner_product_zero_2 : inner_product_form Y (cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ w)) = 0 := by
    refine sc_teichmuller_lift.weight_vanishes_on_shifted_sum embed_pair_zero (fun v boolean_component_weight => ?_) s
    have a1 := existence_special_eigenvector w v boolean_component_weight
    have a2 := existence_special_eigenvector w' v boolean_component_weight
    have o := antipodal_inner_product_nonpos embed_pair_zero (x v)
    constructor <;> linarith
  have sieve_conditions : valid_params_probabilistic_independence_bounds h_product_ne_bot canonical_lift_to_function Y := by
    have hk := lifted_sum_preserves_relation (C := N) (z := x) (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t)
      (fun v boolean_component_weight => (orthogonality_and_vanishing S hW hUo hUI h_theta_param_2 ι hℓ (hr v) (ball_subset_x v) (ℓ v) (hy v boolean_component_weight)).2) s
    exact (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) Y).1 hk
  have par_eq_p : valid_params_probabilistic_independence_bounds h_product_ne_bot canonical_lift_to_function (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ w)) :=
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) _).1 (cone_separation_and_measure.open_set_relation_iteration S hW hUo hUI h_theta_param_2 (ℓ w))
  have inner_prod_zero : inner_product_form Y (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ w)) = 0 := by
    have h := valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul h_is_open ((r : ℝ≥0) / 2)) (par_eq_p.relation_smul_left _) (sieve_conditions.relation_smul_left _)
    have e : inner_product_form Y (cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ w)) =
        inner_product_form Y (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ w) ⊞₂ ((r : ℝ≥0) / 2) • h_product_ne_bot) := rfl
    rw [← e, h_inner_product_zero_2, inner_smul_right_normed_cone_structure, h_strict_witness, mul_zero, add_zero] at h
    exact h.symm
  rw [cone_integral_properties.split_formula S hW hUo hUI h_theta_param_2 ι δ σ (ℓ w), inner_symm_normed_cone_structure]
  have h := valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul base_result_concludes_main_package (σ - δ * (r : ℝ≥0) / 2)) ((par_eq_p.symm.smul δ).relation_smul_left _)
    (sieve_conditions.symm.relation_smul_left _)
  rw [h, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_prod_zero, yz_snd_ne_zero, mul_zero, mul_zero, add_zero]

theorem squared_bound_cone_pairing_nonnegativity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ open_interval_one_to_p p ∧ ∃ lam : ℝ≥0, valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace (U k)) lam)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p)))
    (a b : OnePoint (ZMod p) → κ → ℝ≥0) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v)
    {Δ : Type} {Z' : product_finite_type → Δ} (hZ' : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).is_compatible_with Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k)))
                     (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, b v k • combined_subspace (U k)))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k)))
        (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, b v k • combined_subspace (U k))) 0 + norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  classical
  have hUo : ∀ k, IsOpen (U k) ∧ U k ⊆ open_interval_one_to_p p := fun k => ⟨(hU k).1, (hU k).2.1⟩
  have hoff : ∀ v ∈ N, (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W (y v) := fun v boolean_component_weight => stabilizer_of_coloring.sqrt_2 (hy v boolean_component_weight) hZ'
  have h_t_upper : ∀ (c : κ → ℝ≥0) (T : Finset κ), Measurable (∑ k ∈ T, c k • combined_subspace (U k)) ∧
      ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, c k • combined_subspace (U k)) μ ≤ B := fun c T => cone_integral_properties.finite_sum_measurable_bounded U hUo c T
  have analytic_approx : ∀ (v : OnePoint (ZMod p)) (T : Finset κ),
      all_satisfy_predicate 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ T, a v k • combined_subspace (U k))) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ T, b v k • combined_subspace (U k)))) :=
    fun v T => cone_integral_properties.convex_combination_integrable (h_t_upper (a v) T).1 (h_t_upper (b v) T).1 (h_t_upper (a v) T).2 (h_t_upper (b v) T).2
  have key : ∀ T : Finset κ,
      norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ T, a v k • combined_subspace (U k)))
        (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ T, b v k • combined_subspace (U k)))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) ^ 2 =
      ∑ k ∈ T, cone_pairing_sum p 1 (cone_indicator_family r (U k) (limiting_density N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (cone_indicator_family r (U k) (limiting_density N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) +
        norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hU' : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2 (ι := ι)
      have e0 : ∀ v ∈ N, cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ (∅ : Finset κ), a v k • combined_subspace (U k)))
          (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ (∅ : Finset κ), b v k • combined_subspace (U k)))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v = y v := by
        intro v _
        have ht : linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ (∅ : Finset κ), a v k • combined_subspace (U k)))
            (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ (∅ : Finset κ), b v k • combined_subspace (U k))) =
            (0 : ℝ≥0) • linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ (∅ : Finset κ), a v k • combined_subspace (U k)))
              (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k ∈ (∅ : Finset κ), b v k • combined_subspace (U k))) := by
          funext i j μ
          simp [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j]
        rw [ht, linear_in_first_arg S (analytic_approx v ∅) 0 hU', normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_commutativity, op_zero_right]
      rw [sum_congr_fun e0 s]
      simp
    | insert k T hk ih =>
      obtain ⟨lam, h_theta_param_2⟩ := (hU k).2.2
      set shift_erase : OnePoint (ZMod p) → mono_data r := fun v => linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ j ∈ T, a v j • combined_subspace (U j)))
        (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ j ∈ T, b v j • combined_subspace (U j))) with h_prod_bound
      have hr : ∀ v, all_satisfy_predicate 1 (shift_erase v) := fun v => analytic_approx v T
      have ball_subset_x : ∀ v, ∀ i j, ∀ μ ∈ U k, shift_erase v i j μ = 0 := by
        intro v i j μ hμ
        simp only [h_prod_bound, linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j]
        split_ifs
        · simp only [Pi.add_apply, Pi.smul_apply, cone_integral_properties.disjoint_sum_vanishes_outside U hdisj (a v) hk μ hμ,
            cone_integral_properties.disjoint_sum_vanishes_outside U hdisj (b v) hk μ hμ, add_zero]
          exact smul_zero _
        · simp
      have hrf : ∀ v, modulus_growth_condition_sieve_constructions p (shift_erase v) := fun v => cone_integral_properties.omega_c_implies_r_property _ _
      set x : OnePoint (ZMod p) → W.M.F := fun v => cone_family_by_option_int S 1 (shift_erase v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v with hx
      have sieve_exists : ∀ v, all_satisfy_predicate 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (a v k • combined_subspace (U k))) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (b v k • combined_subspace (U k)))) := by
        intro v
        have h := analytic_approx v {k}
        simpa using h
      have e1 : ∀ v ∈ N, cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ j ∈ insert k T, a v j • combined_subspace (U j)))
          (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ j ∈ insert k T, b v j • combined_subspace (U j)))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v =
          cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ((fun v => a v k) v • combined_subspace (U k)))
            (additive_combinatorics_sieve.Cone.truncate_at_j 1 ((fun v => b v k) v • combined_subspace (U k)))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ x v := by
        intro v boolean_component_weight
        rw [Finset.sum_insert hk, Finset.sum_insert hk, cone_integral_properties.cone_integral_additivity]
        exact cone_integral_properties.block_2 S (sieve_exists v) (hr v) ι (ℓ v) (hoff v boolean_component_weight)
      have hkx : ∀ v ∈ N, triple_collinearity (construction_cone_evaluation_bounds_3 S (U k) lam ι r ℓ) (x v) := fun v boolean_component_weight =>
        (orthogonality_and_vanishing S hW (hU k).1 (hU k).2.1 h_theta_param_2 ι hℓ (hr v) (ball_subset_x v) (ℓ v) (hoff v boolean_component_weight)).1
      have exists_compatible_beta : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.weight_majorant_definition (combined_subspace (U k)) lam ι 0 (r + 1)) (S.canonical_lift_to_function (combined_subspace (U k)) ι (low p 0 (r + 1))) (x v) :=
        fun v boolean_component_weight => (orthogonality_and_vanishing S hW (hU k).1 (hU k).2.1 h_theta_param_2 ι hℓ (hr v) (ball_subset_x v) (ℓ v) (hoff v boolean_component_weight)).2
      rw [sum_congr_fun e1 s, fiber_sum_decomposition_cone_pairing_nonnegativity S hW (hU k).1 (hU k).2.1 h_theta_param_2 hℓ N (fun v => a v k) (fun v => b v k) hkx exists_compatible_beta s,
        norm_sq_expansion, row_update_pair S hW (hU k).1 (hU k).2.1 h_theta_param_2 ι hℓ N hr ball_subset_x hrf hoff _ _ _ s, ih,
        squared_eq_diag S (cone_integral_properties.satisfies_property_cone_integral_properties hW (hU k).1 (hU k).2.1 _ _) ι, Finset.sum_insert hk]
      ring
  have h := key Finset.univ
  have h2 := cone_integral_properties.cone_bound_on_disjoint_opens (r := r) U hUo hdisj N a b
  linarith

end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
