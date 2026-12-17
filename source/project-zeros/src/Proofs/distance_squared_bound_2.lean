module
public import Proofs.field_sieve_construction
public import Proofs.projection_contraction_props
public import Proofs.reduction_modulo_prime_power
public import Proofs.fiber_counting_field_sieve
public import Proofs.basis_unit_mod_prime_power
public import Proofs.sqrt_height_distance_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context}

theorem main_distance_squared_inequality {β : L ≃ₐ[ℚ] L} {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q b) (torsion_character_quotient_representation : w.field_sieve_data sc β exponent_bound a) {Z X : product_finite_type → vec_mod_q w.D q} {U₀ : product_finite_type → vec_mod_q w.D exponent_bound}
    (hZU : uniform_random_variable (shifted_pair Z U₀)) (hX : uniform_random_variable X) {τ₀ : ℝ} (h_tau_nonneg : 0 ≤ τ₀) (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (twist_diff_prob : probability_x (fun ω => w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) ≤ τ₀)
    {def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions wz : w.W.M.F} (hda : dist def_delta_applied_term (torsion_character_quotient_representation.Y U₀) ≤ sc.e)
    (approx_witness : dist wz (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) →
      dist (w.residual_map P (J.Y X)) (w.omega_is_good.parallel_set P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β U₀) →
      dist (w.residual_map P (torsion_character_quotient_representation.Y U₀)) (w.omega_is_good.parallel_set P sc.n a E) ≤ sc.e)
    (h3 : dist (w.residual_map P wz) (w.residual_map P def_delta_applied_term ⊞₂ w.residual_map P height_bound_from_derivations_weight_support_and_adic_conditions) ≤ sc.e)
    (h4 : dist (w.residual_map P height_bound_from_derivations_weight_support_and_adic_conditions) (kernel_quotient_path_construction (w.A.res P) Z) ≤ sc.e) :
    dist (w.residual_map P (J.Y X)) (w.residual_map P (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z)) ^ 2 ≤
      norm_from_origin (J.Y X) ^ 2 + norm_from_origin (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z) ^ 2 - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b a +
        2 * (sc.e * norm_from_origin (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z) +
          (7 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) * (norm_from_origin (J.Y X) + sc.e)) := by
  obtain ⟨h_mem_z, map_cast_mul, h_prob_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hZU
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := h_mem_z.1
  have hSp : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid hP
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.prime_lower_bound_2 P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P hP).1
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_diag _
  have hτ := sc.tau_positive_2
  have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hrd : ∀ a, w.sieve_map_definition P sc.n a = w.ring_hom_map P hSp sc.n a := fun a => w.sieve_map_unfold hSp sc.n a
  obtain ⟨combined_approximation_property_number_theoretic_transfer, h_eval_ne_prob⟩ := w.v_mod_p_reduction hSp (n := sc.n) (β := β) hX
  have h_log_bound_111 : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ combined_approximation_property_number_theoretic_transfer (w.twisted_module_map β X) := h_eval_ne_prob.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.ring_hom_map P hSp sc.n (w.basis_poly_term β j)) := by
    obtain ⟨j, hj⟩ := w.basis_unit_mod_prime_power hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_le_bound_2
    have he0 := sc.chain_edge_lengths_positive
    have hT := sc.sc_T_lower_bound
    have h_coeff_eq_5 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_coeff_eq_5 (by norm_num)
    have h_g3_fixed : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have tail_in_u : (0 : ℝ) < exponent_bound := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponent_bound)
  have pow_le_tau : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * exponent_bound := by
    have := torsion_character_quotient_representation.hat
    nlinarith
  have integrality_iff_real_cast : (P : ℕ) ^ sc.n ≤ exponent_bound := by
    have h_tau_exists : sc.τ ≤ 1 := by linarith
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ exponent_bound := by nlinarith
    exact_mod_cast this
  obtain ⟨max_poly_weight, h_max_poly_weight_2, h_max_poly_weight_3, h_max_poly_weight⟩ :=
    additive_combinatorics_sieve.Field.existence_good_evaluation_mod_m (w.basis_poly_term β) (w.ring_hom_map P hSp sc.n) hρ map_cast_mul one_point_weighted_sum_probabilistic_independence_bounds h_prob_bound_2.symm integrality_iff_real_cast
  have h_exceptional_density : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ max_poly_weight (w.twisted_module_map β U₀) := by
    refine ⟨h_max_poly_weight_2, ?_⟩
    simp only [hrd]
    refine h_max_poly_weight.trans ?_
    rw [div_le_iff₀ tail_in_u]
    exact pow_le_tau
  set κ : vec_mod_q w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.sieve_map_definition P sc.n (lift_vec_to_O (w.basis_poly_term β) c) with hκ
  have h_sum_elim_eq : measurable_wrt (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have vanishes_on_subfield : uniform_random_variable fun ω => max_poly_weight ω + κ (Z ω) := (sieve_projection_bounds.shift h_exceptional_density.1 h_max_poly_weight_3 h_sum_elim_eq).1
  have h_approx_cond_14 := w.omega_is_good.dist_convolution_bound P h7 torsion_character_quotient_representation.iterative_join torsion_character_quotient_representation.le_one one_point_weighted_sum_probabilistic_independence_bounds κ h_exceptional_density.1 h_max_poly_weight_3 h_log_bound_111.1 vanishes_on_subfield
  have eff_cartier_div : Loc fun ω => max_poly_weight ω + κ (Z ω) - combined_approximation_property_number_theoretic_transfer ω :=
    modular_update_probability.loc_pair_fst_snd (modular_update_probability.loc_pair_fst_snd h_exceptional_density.1.1 one_point_weighted_sum_probabilistic_independence_bounds fun u z => u + κ z) h_log_bound_111.1.1 fun u v => u - v
  have hpr : probability_x (fun ω => max_poly_weight ω + κ (Z ω) - combined_approximation_property_number_theoretic_transfer ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : probability_x (fun ω => max_poly_weight ω + κ (Z ω) - combined_approximation_property_number_theoretic_transfer ω ≠ 0) ≤ probability_x (fun ω => max_poly_weight ω ≠ w.sieve_map_definition P sc.n (w.twisted_module_map β U₀ ω)) +
        probability_x (fun ω => combined_approximation_property_number_theoretic_transfer ω ≠ w.sieve_map_definition P sc.n (w.twisted_module_map β X ω) ∨ w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) := by
      apply modular_update_probability.measure_subadditivity_union
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, main_construction_data_additive_combinatorics_sieve.twisted_module_map]
      abel
    have hC : probability_x (fun ω => combined_approximation_property_number_theoretic_transfer ω ≠ w.sieve_map_definition P sc.n (w.twisted_module_map β X ω) ∨ w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) ≤
        probability_x (fun ω => combined_approximation_property_number_theoretic_transfer ω ≠ w.sieve_map_definition P sc.n (w.twisted_module_map β X ω)) + probability_x (fun ω => w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) := by
      apply modular_update_probability.measure_subadditivity_union
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [h_exceptional_density.2, h_log_bound_111.2]
  have h_log_decomposition : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have h_extra_bound_2 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) h_diag
    have := sc.log_bound_34
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have third_component_4 := sqrt_height_bound eff_cartier_div hpr h_tau_nonneg h_tau0_nonneg hτ.le hτ1 h_log_decomposition
  set tuple_x : (w.A.res P).M.F := w.omega_is_good.parallel_set P sc.n b combined_approximation_property_number_theoretic_transfer
  set product_over_complement_vars : (w.A.res P).M.F := w.omega_is_good.parallel_set P sc.n a combined_approximation_property_number_theoretic_transfer ⊞₂ kernel_quotient_path_construction (w.A.res P) Z
  set param_bound : (w.A.res P).M.F := w.omega_is_good.parallel_set P sc.n a max_poly_weight
  have hG : weighted_integral_sum_additive_combinatorics_sieve sc.n b a ≤ inner_product_form tuple_x product_over_complement_vars :=
    w.omega_is_good.le_distance_with_convolution P h7 (by exact_mod_cast hlo) torsion_character_quotient_representation.iterative_join J.iterative_join torsion_character_quotient_representation.supp J.supp h_log_bound_111.1 one_point_weighted_sum_probabilistic_independence_bounds
  set u := w.residual_map P (J.Y X)
  set v := w.residual_map P (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z)
  have hu : dist u tuple_x ≤ sc.e := h1 combined_approximation_property_number_theoretic_transfer h_log_bound_111
  have boolean_component_weight : dist v product_over_complement_vars ≤ 7 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.residual_map P wz) ≤ 3 * sc.e := (w.projection_is_contraction_field_sieve_construction_3 P _ _).trans (by rw [dist_comm]; exact approx_witness)
    have d2 : dist (w.residual_map P def_delta_applied_term) (param_bound) ≤ 2 * sc.e := by
      have := (w.projection_is_contraction_field_sieve_construction_3 P def_delta_applied_term (torsion_character_quotient_representation.Y U₀)).trans hda
      have := h2 max_poly_weight h_exceptional_density
      linarith [dist_triangle (w.residual_map P def_delta_applied_term) (w.residual_map P (torsion_character_quotient_representation.Y U₀)) (param_bound)]
    have d3 : dist (w.residual_map P def_delta_applied_term ⊞₂ w.residual_map P height_bound_from_derivations_weight_support_and_adic_conditions) (param_bound ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) ≤ 3 * sc.e := by
      have := inner_product_identities.op_lipschitz (w.residual_map P def_delta_applied_term) (w.residual_map P height_bound_from_derivations_weight_support_and_adic_conditions) (param_bound) (kernel_quotient_path_construction (w.A.res P) Z)
      linarith
    have linear_combination_bounded_by_exponential : dist (param_bound ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) product_over_complement_vars ≤ 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T :=
      h_approx_cond_14.trans (by linarith [third_component_4])
    have t1 := dist_triangle v (w.residual_map P wz) (w.residual_map P def_delta_applied_term ⊞₂ w.residual_map P height_bound_from_derivations_weight_support_and_adic_conditions)
    have t2 := dist_triangle v (w.residual_map P def_delta_applied_term ⊞₂ w.residual_map P height_bound_from_derivations_weight_support_and_adic_conditions) (param_bound ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : dist v product_over_complement_vars ≤ dist v (param_bound ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) +
        dist (param_bound ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) product_over_complement_vars := dist_triangle _ _ _
    linarith
  have norm_sq_eq_3 : norm_from_origin u = norm_from_origin (J.Y X) := (w.projection_preserves_norm_and_component hSp _).2
  have norm_sq_le_bound : norm_from_origin v = norm_from_origin (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z) := (w.projection_preserves_norm_and_component hSp _).2
  have norm_bound_sum : norm_from_origin tuple_x ≤ norm_from_origin (J.Y X) + sc.e := by
    have := dist_triangle tuple_x u 0
    unfold norm_from_origin at norm_sq_eq_3 ⊢
    rw [dist_comm] at hu
    linarith
  have i_two_ge_one : inner_product_form tuple_x v - inner_product_form u v ≤ dist tuple_x u * norm_from_origin v := inner_lipschitz_in_second_arg tuple_x u v
  have alpha_plus_three_le_two_pow_i_two : inner_product_form product_over_complement_vars tuple_x - inner_product_form v tuple_x ≤ dist product_over_complement_vars v * norm_from_origin tuple_x := inner_lipschitz_in_second_arg product_over_complement_vars v tuple_x
  rw [inner_product_identities.inner_symm_normed_cone_structure product_over_complement_vars tuple_x, inner_product_identities.inner_symm_normed_cone_structure v tuple_x] at alpha_plus_three_le_two_pow_i_two
  have p1 : dist tuple_x u * norm_from_origin v ≤ sc.e * norm_from_origin (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z) := by
    rw [norm_sq_le_bound, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold norm_from_origin; exact dist_nonneg)
  have p2 : dist product_over_complement_vars v * norm_from_origin tuple_x ≤ (7 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) * (norm_from_origin (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul boolean_component_weight norm_bound_sum (by unfold norm_from_origin; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := product_over_complement_vars)])
  have hd : dist u v ^ 2 = norm_from_origin u ^ 2 + norm_from_origin v ^ 2 - 2 * inner_product_form u v := by unfold inner_product_form; ring
  rw [hd, norm_sq_eq_3, norm_sq_le_bound]
  linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
