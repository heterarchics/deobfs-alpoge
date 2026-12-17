module
public import Proofs.field_sieve_construction
public import Proofs.projection_module_properties
public import Proofs.reduction_mod_prime_power
public import Proofs.field_sieve_reduction_map
public import Proofs.basis_unit_mod_powers
public import Proofs.lipschitz_distance_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context}

theorem main_distance_squared_inequality {β : L ≃ₐ[ℚ] L} {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q b) (torsion_character_quotient_representation : w.field_sieve_data sc β exponent_bound a) {Z X : saturation_set → uniform_ball w.D q} {U₀ : saturation_set → uniform_ball w.D exponent_bound}
    (hZU : proper_analytic_action_data (pair_height_add Z U₀)) (hX : proper_analytic_action_data X) {τ₀ : ℝ} (h_tau_nonneg : 0 ≤ τ₀) (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (twist_diff_prob : probability_x (fun ω => w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) ≤ τ₀)
    {def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions wz : w.W.M.F} (hda : dist def_delta_applied_term (torsion_character_quotient_representation.Y U₀) ≤ sc.e)
    (approx_witness : dist wz (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) →
      dist (w.truncated_composition_in_kernel P (J.Y X)) (w.omega_is_good.span_membership_set P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β U₀) →
      dist (w.truncated_composition_in_kernel P (torsion_character_quotient_representation.Y U₀)) (w.omega_is_good.span_membership_set P sc.n a E) ≤ sc.e)
    (h3 : dist (w.truncated_composition_in_kernel P wz) (w.truncated_composition_in_kernel P def_delta_applied_term ⊞₂ w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) ≤ sc.e)
    (h4 : dist (w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) (gamma_condition (w.A.res P) Z) ≤ sc.e) :
    dist (w.truncated_composition_in_kernel P (J.Y X)) (w.truncated_composition_in_kernel P (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z)) ^ 2 ≤
      p_adic_norm_formula (J.Y X) ^ 2 + p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) ^ 2 - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b a +
        2 * (sc.e * p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) +
          (7 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) * (p_adic_norm_formula (J.Y X) + sc.e)) := by
  obtain ⟨h_mem_z_2, map_cast_mul, h_prob_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hZU
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := h_mem_z_2.1
  have hSp : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid hP
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.prime_lower_bound_2 P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P hP).1
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec_3 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_diag _
  have hτ := sc.tau_positive
  have log_height_nonneg_2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec_3
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hrd : ∀ a, w.gamma_existence_2 P sc.n a = w.ring_hom_map P hSp sc.n a := fun a => w.reduction_congruence_equiv hSp sc.n a
  obtain ⟨etale_mod_p_lifting, h_eval_ne_prob⟩ := w.v_mod_p_reduction hSp (n := sc.n) (β := β) hX
  have h_log_bound_41 : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ etale_mod_p_lifting (w.twisted_module_map β X) := h_eval_ne_prob.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.ring_hom_map P hSp sc.n (w.ext_galois_basis β j)) := by
    obtain ⟨j, hj⟩ := w.basis_unit_mod_prime_power hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_le_bound_2
    have he0 := sc.chain_edge_lengths_positive
    have hT := sc.sc_T_lower_bound
    have h_coeff_eq_15 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_coeff_eq_15 (by norm_num)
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
  obtain ⟨p_ring, h_max_poly_weight_2, h_max_poly_weight_3, h_max_poly_weight⟩ :=
    additive_combinatorics_sieve.Field.existence_good_evaluation_mod_m (w.ext_galois_basis β) (w.ring_hom_map P hSp sc.n) hρ map_cast_mul one_point_weighted_sum_probabilistic_independence_bounds h_prob_bound.symm integrality_iff_real_cast
  have h_exceptional_density : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ p_ring (w.twisted_module_map β U₀) := by
    refine ⟨h_max_poly_weight_2, ?_⟩
    simp only [hrd]
    refine h_max_poly_weight.trans ?_
    rw [div_le_iff₀ tail_in_u]
    exact pow_le_tau
  set κ : uniform_ball w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.gamma_existence_2 P sc.n (inv_apply_2 (w.ext_galois_basis β) c) with hκ
  have h_sum_elim_eq : measurable_wrt (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have vanishes_on_subfield : proper_analytic_action_data fun ω => p_ring ω + κ (Z ω) := (sieve_projection_bounds.shift h_exceptional_density.1 h_max_poly_weight_3 h_sum_elim_eq).1
  have h_approx_cond_3 := w.omega_is_good.dist_convolution_bound P h7 torsion_character_quotient_representation.iterative_join torsion_character_quotient_representation.le_one one_point_weighted_sum_probabilistic_independence_bounds κ h_exceptional_density.1 h_max_poly_weight_3 h_log_bound_41.1 vanishes_on_subfield
  have eff_cartier_div : Loc fun ω => p_ring ω + κ (Z ω) - etale_mod_p_lifting ω :=
    modular_update_probability.loc_pair_fst_snd (modular_update_probability.loc_pair_fst_snd h_exceptional_density.1.1 one_point_weighted_sum_probabilistic_independence_bounds fun u z => u + κ z) h_log_bound_41.1.1 fun u v => u - v
  have hpr : probability_x (fun ω => p_ring ω + κ (Z ω) - etale_mod_p_lifting ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : probability_x (fun ω => p_ring ω + κ (Z ω) - etale_mod_p_lifting ω ≠ 0) ≤ probability_x (fun ω => p_ring ω ≠ w.gamma_existence_2 P sc.n (w.twisted_module_map β U₀ ω)) +
        probability_x (fun ω => etale_mod_p_lifting ω ≠ w.gamma_existence_2 P sc.n (w.twisted_module_map β X ω) ∨ w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) := by
      apply modular_update_probability.measure_subadditivity_union
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, main_construction_data_additive_combinatorics_sieve.twisted_module_map]
      abel
    have hC : probability_x (fun ω => etale_mod_p_lifting ω ≠ w.gamma_existence_2 P sc.n (w.twisted_module_map β X ω) ∨ w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) ≤
        probability_x (fun ω => etale_mod_p_lifting ω ≠ w.gamma_existence_2 P sc.n (w.twisted_module_map β X ω)) + probability_x (fun ω => w.twisted_module_map β X ω ≠ w.twisted_module_map β Z ω + w.twisted_module_map β U₀ ω) := by
      apply modular_update_probability.measure_subadditivity_union
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [h_exceptional_density.2, h_log_bound_41.2]
  have h_log_decomposition : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have h_extra_bound : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) h_diag
    have := sc.log_bound_13
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have third_component_5 := sqrt_height_bound eff_cartier_div hpr h_tau_nonneg h_tau0_nonneg hτ.le hτ1 h_log_decomposition
  set tuple_x : (w.A.res P).M.F := w.omega_is_good.span_membership_set P sc.n b etale_mod_p_lifting
  set product_over_complement_vars : (w.A.res P).M.F := w.omega_is_good.span_membership_set P sc.n a etale_mod_p_lifting ⊞₂ gamma_condition (w.A.res P) Z
  set param_bound : (w.A.res P).M.F := w.omega_is_good.span_membership_set P sc.n a p_ring
  have hG : weighted_integral_sum_additive_combinatorics_sieve sc.n b a ≤ fin_sum_inclusion tuple_x product_over_complement_vars :=
    w.omega_is_good.le_distance_with_convolution P h7 (by exact_mod_cast hlo) torsion_character_quotient_representation.iterative_join J.iterative_join torsion_character_quotient_representation.supp J.supp h_log_bound_41.1 one_point_weighted_sum_probabilistic_independence_bounds
  set u := w.truncated_composition_in_kernel P (J.Y X)
  set v := w.truncated_composition_in_kernel P (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z)
  have hu : dist u tuple_x ≤ sc.e := h1 etale_mod_p_lifting h_log_bound_41
  have boolean_component_weight : dist v product_over_complement_vars ≤ 7 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.truncated_composition_in_kernel P wz) ≤ 3 * sc.e := (w.projection_is_contraction_field_sieve_construction_3 P _ _).trans (by rw [dist_comm]; exact approx_witness)
    have d2 : dist (w.truncated_composition_in_kernel P def_delta_applied_term) (param_bound) ≤ 2 * sc.e := by
      have := (w.projection_is_contraction_field_sieve_construction_3 P def_delta_applied_term (torsion_character_quotient_representation.Y U₀)).trans hda
      have := h2 p_ring h_exceptional_density
      linarith [dist_triangle (w.truncated_composition_in_kernel P def_delta_applied_term) (w.truncated_composition_in_kernel P (torsion_character_quotient_representation.Y U₀)) (param_bound)]
    have d3 : dist (w.truncated_composition_in_kernel P def_delta_applied_term ⊞₂ w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) (param_bound ⊞₂ gamma_condition (w.A.res P) Z) ≤ 3 * sc.e := by
      have := inner_product_identities.shift_preserves_distance_orthogonal_shift_algebra (w.truncated_composition_in_kernel P def_delta_applied_term) (w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) (param_bound) (gamma_condition (w.A.res P) Z)
      linarith
    have D4_vec_mul_injective : dist (param_bound ⊞₂ gamma_condition (w.A.res P) Z) product_over_complement_vars ≤ 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T :=
      h_approx_cond_3.trans (by linarith [third_component_5])
    have t1 := dist_triangle v (w.truncated_composition_in_kernel P wz) (w.truncated_composition_in_kernel P def_delta_applied_term ⊞₂ w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions)
    have t2 := dist_triangle v (w.truncated_composition_in_kernel P def_delta_applied_term ⊞₂ w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) (param_bound ⊞₂ gamma_condition (w.A.res P) Z)
    have sum_bounded_by_next_growth : dist v product_over_complement_vars ≤ dist v (param_bound ⊞₂ gamma_condition (w.A.res P) Z) +
        dist (param_bound ⊞₂ gamma_condition (w.A.res P) Z) product_over_complement_vars := dist_triangle _ _ _
    linarith
  have norm_sq_eq_4 : p_adic_norm_formula u = p_adic_norm_formula (J.Y X) := (w.projection_preserves_norm_and_component hSp _).2
  have norm_sq_le_bound : p_adic_norm_formula v = p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) := (w.projection_preserves_norm_and_component hSp _).2
  have norm_bound_sum : p_adic_norm_formula tuple_x ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have := dist_triangle tuple_x u 0
    unfold p_adic_norm_formula at norm_sq_eq_4 ⊢
    rw [dist_comm] at hu
    linarith
  have i_two_ge_one : fin_sum_inclusion tuple_x v - fin_sum_inclusion u v ≤ dist tuple_x u * p_adic_norm_formula v := inner_lipschitz_in_second_arg tuple_x u v
  have inv_gamma_mul_eq_one : fin_sum_inclusion product_over_complement_vars tuple_x - fin_sum_inclusion v tuple_x ≤ dist product_over_complement_vars v * p_adic_norm_formula tuple_x := inner_lipschitz_in_second_arg product_over_complement_vars v tuple_x
  rw [inner_product_identities.hermitian_trace_form_symmetric product_over_complement_vars tuple_x, inner_product_identities.hermitian_trace_form_symmetric v tuple_x] at inv_gamma_mul_eq_one
  have p1 : dist tuple_x u * p_adic_norm_formula v ≤ sc.e * p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) := by
    rw [norm_sq_le_bound, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold p_adic_norm_formula; exact dist_nonneg)
  have p2 : dist product_over_complement_vars v * p_adic_norm_formula tuple_x ≤ (7 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) * (p_adic_norm_formula (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul boolean_component_weight norm_bound_sum (by unfold p_adic_norm_formula; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := product_over_complement_vars)])
  have hd : dist u v ^ 2 = p_adic_norm_formula u ^ 2 + p_adic_norm_formula v ^ 2 - 2 * fin_sum_inclusion u v := by unfold fin_sum_inclusion; ring
  rw [hd, norm_sq_eq_4, norm_sq_le_bound]
  linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
