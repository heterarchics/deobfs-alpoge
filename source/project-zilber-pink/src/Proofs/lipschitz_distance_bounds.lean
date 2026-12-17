module
public import Proofs.zmod_reduction_fiber_bound
public import Proofs.convolution_distance_bounds
public import Proofs.entropy_dependence_restriction
public import Proofs.outer_measure_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem sqrt_height_bound {m : ℕ} [NeZero m] {D : saturation_set → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : probability_x (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (h_tau_nonneg : 0 ≤ τ₀) (h_tau0_nonneg : τ₀ ≤ 1 / 4) (g_nonzero_tau : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * τ) T := by
  unfold mutual_info_fano_fintype
  apply Real.sqrt_le_sqrt
  have hF := entropy_bound_by_cardinality hD (0 : ZMod m)
  rw [ZMod.card] at hF
  set t := probability_x fun ω => D ω ≠ 0 with ht
  have height_of_finite_family_nonneg : 0 ≤ t := modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 _
  have hm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have h_binomial_expansion : Real.binEntropy t ≤ Real.binEntropy (2 * τ₀ + 2 * τ) := by
    by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨height_of_finite_family_nonneg, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
    · rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨height_of_finite_family_nonneg, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
  have nonvanishing_log_representation : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := by
    have h1 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * Real.log m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h2 : (2 * τ₀ + 2 * τ) * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := mul_le_mul_of_nonneg_left hm (by linarith)
    linarith
  linarith

theorem inner_lipschitz_in_second_arg {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x x' y : X) :
    fin_sum_inclusion x y - fin_sum_inclusion x' y ≤ dist x x' * p_adic_norm_formula y := by
  have h := inner_product_identities.inner_mixed_difference_bound x x' y 0
  rw [inner_product_identities.inner_zero_right_normed_cone_structure_3, inner_product_identities.inner_zero_right_normed_cone_structure_3] at h
  unfold p_adic_norm_formula
  linarith

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

theorem main_construction_data_additive_combinatorics_sieve.main_distance_squared_inequality {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q b)
    (torsion_character_quotient_representation : w.field_sieve_data sc exponent_bound a) {Z X : saturation_set → ZMod q} {U₀ : saturation_set → ZMod exponent_bound} (hZU : proper_analytic_action_data (pair_height_add Z U₀)) (hX : proper_analytic_action_data X)
    {τ₀ : ℝ} (h_tau_nonneg : 0 ≤ τ₀) (h_tau0_nonneg : τ₀ ≤ 1 / 4) (twist_diff_prob : probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 Z ω + inv_apply_2 U₀ ω) ≤ τ₀)
    {def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions wz : w.A.M.F} (hda : dist def_delta_applied_term (torsion_character_quotient_representation.Y U₀) ≤ sc.e)
    (approx_witness : dist wz (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (inv_apply_2 X) →
      dist (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (inv_apply_2 U₀) →
      dist (w.A.field_map P (torsion_character_quotient_representation.Y U₀)) (w.span_membership_set P sc.n a E) ≤ sc.e)
    (h3 : dist (w.A.field_map P wz) (w.A.field_map P def_delta_applied_term ⊞₂ w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions) ≤ sc.e)
    (h4 : dist (w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions) (gamma_condition (w.A.res P) Z) ≤ sc.e) :
    dist (w.A.field_map P (J.Y X)) (w.A.field_map P (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z)) ^ 2 ≤
      p_adic_norm_formula (J.Y X) ^ 2 + p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ^ 2 - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b a +
        2 * (sc.e * p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) +
          (7 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) * (p_adic_norm_formula (J.Y X) + sc.e)) := by
  obtain ⟨h_mem_z_2, map_cast_mul, h_prob_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hZU
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := h_mem_z_2.1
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
  obtain ⟨etale_mod_p_lifting, h_eval_ne_prob⟩ := v_mod_p_reduction (m := (P : ℕ) ^ sc.n) hX
  have h_log_bound_41 : exceptional_set_density_prop sc.τ etale_mod_p_lifting (inv_apply_2 X) := h_eval_ne_prob.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  obtain ⟨p_ring, e_mul_u_eq_zero, h_max_poly_weight_3⟩ := exists_uniform_disagreeing (m := (P : ℕ) ^ sc.n) hZU
  have h_exceptional_density : exceptional_set_density_prop sc.τ p_ring (inv_apply_2 U₀) := e_mul_u_eq_zero.mono (by
    have hq : (0 : ℝ) < exponent_bound := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponent_bound)
    rw [div_le_iff₀ hq]
    have := torsion_character_quotient_representation.hat
    nlinarith)
  set κ : ZMod q → ZMod ((P : ℕ) ^ sc.n) := fun c => ((c.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hκ
  have h_sum_elim_eq : measurable_wrt (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have vanishes_on_subfield : proper_analytic_action_data fun ω => p_ring ω + κ (Z ω) := (sieve_projection_bounds.shift h_exceptional_density.1 h_max_poly_weight_3 h_sum_elim_eq).1
  have h_approx_cond_3 := w.dist_convolution_bound P h7 torsion_character_quotient_representation.iterative_join torsion_character_quotient_representation.le_one one_point_weighted_sum_probabilistic_independence_bounds κ h_exceptional_density.1 h_max_poly_weight_3 h_log_bound_41.1 vanishes_on_subfield
  have eff_cartier_div : Loc fun ω => p_ring ω + κ (Z ω) - etale_mod_p_lifting ω :=
    modular_update_probability.loc_pair_fst_snd (modular_update_probability.loc_pair_fst_snd h_exceptional_density.1.1 one_point_weighted_sum_probabilistic_independence_bounds fun u z => u + κ z) h_log_bound_41.1.1 fun u v => u - v
  have hpr : probability_x (fun ω => p_ring ω + κ (Z ω) - etale_mod_p_lifting ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : probability_x (fun ω => p_ring ω + κ (Z ω) - etale_mod_p_lifting ω ≠ 0) ≤ probability_x (fun ω => p_ring ω ≠ real_span_lie _ (inv_apply_2 U₀) ω) +
        probability_x (fun ω => etale_mod_p_lifting ω ≠ real_span_lie _ (inv_apply_2 X) ω ∨ inv_apply_2 X ω ≠ inv_apply_2 Z ω + inv_apply_2 U₀ ω) := by
      apply modular_update_probability.measure_subadditivity_union
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1]
      simp only [real_span_lie, hκ, inv_apply_2] at hC ⊢
      rw [hC.2]
      push_cast
      ring
    have hC : probability_x (fun ω => etale_mod_p_lifting ω ≠ real_span_lie _ (inv_apply_2 X) ω ∨ inv_apply_2 X ω ≠ inv_apply_2 Z ω + inv_apply_2 U₀ ω) ≤
        probability_x (fun ω => etale_mod_p_lifting ω ≠ real_span_lie _ (inv_apply_2 X) ω) + probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 Z ω + inv_apply_2 U₀ ω) := by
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
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_le_bound_2
    have he0 := sc.chain_edge_lengths_positive
    have hT := sc.sc_T_lower_bound
    have h_coeff_eq_15 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_coeff_eq_15 (by norm_num)
    have h_g3_fixed : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have third_component_5 := sqrt_height_bound eff_cartier_div hpr h_tau_nonneg h_tau0_nonneg hτ.le hτ1 h_log_decomposition
  set tuple_x := w.span_membership_set P sc.n b etale_mod_p_lifting
  set product_over_complement_vars := w.span_membership_set P sc.n a etale_mod_p_lifting ⊞₂ gamma_condition (w.A.res P) Z
  have hG : weighted_integral_sum_additive_combinatorics_sieve sc.n b a ≤ fin_sum_inclusion tuple_x product_over_complement_vars :=
    w.le_distance_with_convolution P h7 (by exact_mod_cast hlo) torsion_character_quotient_representation.iterative_join J.iterative_join torsion_character_quotient_representation.supp J.supp h_log_bound_41.1 one_point_weighted_sum_probabilistic_independence_bounds
  set u := w.A.field_map P (J.Y X)
  set v := w.A.field_map P (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z)
  have hu : dist u tuple_x ≤ sc.e := h1 etale_mod_p_lifting h_log_bound_41
  have boolean_component_weight : dist v product_over_complement_vars ≤ 7 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.A.field_map P wz) ≤ 3 * sc.e := (w.dist_nonexpanding_under P _ _).trans (by rw [dist_comm]; exact approx_witness)
    have d2 : dist (w.A.field_map P def_delta_applied_term) (w.span_membership_set P sc.n a p_ring) ≤ 2 * sc.e := by
      have := (w.dist_nonexpanding_under P def_delta_applied_term (torsion_character_quotient_representation.Y U₀)).trans hda
      have := h2 p_ring h_exceptional_density
      linarith [dist_triangle (w.A.field_map P def_delta_applied_term) (w.A.field_map P (torsion_character_quotient_representation.Y U₀)) (w.span_membership_set P sc.n a p_ring)]
    have d3 : dist (w.A.field_map P def_delta_applied_term ⊞₂ w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions) (w.span_membership_set P sc.n a p_ring ⊞₂ gamma_condition (w.A.res P) Z) ≤ 3 * sc.e := by
      have := inner_product_identities.shift_preserves_distance_orthogonal_shift_algebra (w.A.field_map P def_delta_applied_term) (w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions) (w.span_membership_set P sc.n a p_ring) (gamma_condition (w.A.res P) Z)
      linarith
    have D4_vec_mul_injective : dist (w.span_membership_set P sc.n a p_ring ⊞₂ gamma_condition (w.A.res P) Z) product_over_complement_vars ≤ 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
      linarith
    linarith [dist_triangle v (w.A.field_map P wz) (w.A.field_map P def_delta_applied_term ⊞₂ w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions),
      dist_triangle v (w.A.field_map P def_delta_applied_term ⊞₂ w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions) (w.span_membership_set P sc.n a p_ring ⊞₂ gamma_condition (w.A.res P) Z),
      dist_triangle v (w.span_membership_set P sc.n a p_ring ⊞₂ gamma_condition (w.A.res P) Z) product_over_complement_vars]
  have norm_sq_eq_4 : p_adic_norm_formula u = p_adic_norm_formula (J.Y X) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
  have norm_sq_le_bound : p_adic_norm_formula v = p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
  have norm_bound_sum : p_adic_norm_formula tuple_x ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have := dist_triangle tuple_x u 0
    unfold p_adic_norm_formula at norm_sq_eq_4 ⊢
    rw [dist_comm] at hu
    linarith
  have i_two_ge_one : fin_sum_inclusion tuple_x v - fin_sum_inclusion u v ≤ dist tuple_x u * p_adic_norm_formula v := inner_lipschitz_in_second_arg tuple_x u v
  have inv_gamma_mul_eq_one : fin_sum_inclusion product_over_complement_vars tuple_x - fin_sum_inclusion v tuple_x ≤ dist product_over_complement_vars v * p_adic_norm_formula tuple_x := inner_lipschitz_in_second_arg product_over_complement_vars v tuple_x
  rw [inner_product_identities.hermitian_trace_form_symmetric product_over_complement_vars tuple_x, inner_product_identities.hermitian_trace_form_symmetric v tuple_x] at inv_gamma_mul_eq_one
  have p1 : dist tuple_x u * p_adic_norm_formula v ≤ sc.e * p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
    rw [norm_sq_le_bound, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold p_adic_norm_formula; exact dist_nonneg)
  have p2 : dist product_over_complement_vars v * p_adic_norm_formula tuple_x ≤ (7 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) * (p_adic_norm_formula (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul boolean_component_weight norm_bound_sum (by unfold p_adic_norm_formula; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := product_over_complement_vars)])
  have hd : dist u v ^ 2 = p_adic_norm_formula u ^ 2 + p_adic_norm_formula v ^ 2 - 2 * fin_sum_inclusion u v := by unfold fin_sum_inclusion; ring
  rw [hd, norm_sq_eq_4, norm_sq_le_bound]
  linarith

end additive_combinatorics_sieve
