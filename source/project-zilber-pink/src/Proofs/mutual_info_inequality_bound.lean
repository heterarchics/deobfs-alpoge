module
public import Proofs.crt_measure_norm_bounds
public import Proofs.bilinear_form_lower_bound
public import Proofs.weighted_sum_distance_bounds
public import Proofs.lattice_point_counting
public import Proofs.orthogonality_transitivity
public import Proofs.galois_entropy_invariance

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

namespace mutual_info_inequality_bound

theorem monotone_in_second_arg_mutual_info_inequality_bound {τ L L' : ℝ} (hτ : 0 ≤ τ) (h_reg_cond : L ≤ L') : mutual_info_fano_fintype τ L ≤ mutual_info_fano_fintype τ L' := by
  unfold mutual_info_fano_fintype
  apply Real.sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left h_reg_cond hτ]

theorem main_inequality_bound_mutual_info_inequality_bound {T c D q Ω auxiliary_structure_analytic_functions_and_graded_rings h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (h_case : c ≤ T) (h_one_le_aux : 1 ≤ auxiliary_structure_analytic_functions_and_graded_rings)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (sym_implies : T ^ 50 * auxiliary_structure_analytic_functions_and_graded_rings ≤ Ω)
    (omega_bound_2 : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + auxiliary_structure_analytic_functions_and_graded_rings) / D + auxiliary_structure_analytic_functions_and_graded_rings / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have h_iterate_product_bound : 0 < T ^ 45 := pow_pos valuation_subring_integral 45
  have h_bound_78 : 0 < T ^ 40 := pow_pos valuation_subring_integral 40
  have scaled_lambda_le_2 : 0 < T ^ 50 := pow_pos valuation_subring_integral 50
  have h_omega_ne_zero : 0 < Ω := lt_of_lt_of_le (by positivity) sym_implies
  have zero_character_bounded_denominator : 0 < q := lt_of_lt_of_le (by have : 0 < h := lt_of_lt_of_le h_bound_78 hh; positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ zero_character_bounded_denominator, inv_mul_eq_div, le_div_iff₀ h_iterate_product_bound]
    have a : T * T ^ 45 ≤ T ^ 3 * h * T ^ 41 := by
      calc T * T ^ 45 = T ^ 46 := by ring
        _ ≤ T ^ 84 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
        _ = T ^ 3 * T ^ 40 * T ^ 41 := by ring
        _ ≤ T ^ 3 * h * T ^ 41 := by gcongr
    have b : T * D * T ^ 45 ≤ T ^ 3 * h * D * T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a hD0.le
      linarith [show T * D * T ^ 45 = T * T ^ 45 * D by ring, show T ^ 3 * h * D * T ^ 41 = T ^ 3 * h * T ^ 41 * D by ring]
    linarith
  have aux_funcs_le_omega : auxiliary_structure_analytic_functions_and_graded_rings ≤ Ω := by
    have : auxiliary_structure_analytic_functions_and_graded_rings ≤ T ^ 50 * auxiliary_structure_analytic_functions_and_graded_rings := le_mul_of_one_le_left (by linarith) (one_le_pow₀ analytic_approx_3)
    linarith
  have e2 : T * (Ω + auxiliary_structure_analytic_functions_and_graded_rings) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_iterate_product_bound]
    have a : T * (Ω + auxiliary_structure_analytic_functions_and_graded_rings) * T ^ 45 ≤ 2 * Ω * T ^ 46 := by
      have := mul_le_mul_of_nonneg_right (show Ω + auxiliary_structure_analytic_functions_and_graded_rings ≤ 2 * Ω by linarith) (pow_pos valuation_subring_integral 46).le
      linarith [show T * (Ω + auxiliary_structure_analytic_functions_and_graded_rings) * T ^ 45 = (Ω + auxiliary_structure_analytic_functions_and_graded_rings) * T ^ 46 by ring, show 2 * Ω * T ^ 46 = 2 * Ω * T ^ 46 by ring]
    have b : 2 * T ^ 46 ≤ T ^ 50 := by
      have : T ^ 50 = T ^ 4 * T ^ 46 := by ring
      have h4 : (2 : ℝ) ≤ T ^ 4 := by nlinarith [one_le_pow₀ (n := 3) analytic_approx_3, pow_succ T 3]
      nlinarith [pow_pos valuation_subring_integral 46]
    have c := mul_le_mul_of_nonneg_left b h_omega_ne_zero.le
    linarith [show Ω * (2 * T ^ 46) = 2 * Ω * T ^ 46 by ring]
  have g_inverse_lipschitz : auxiliary_structure_analytic_functions_and_graded_rings / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ h_omega_ne_zero, inv_mul_eq_div, le_div_iff₀ h_iterate_product_bound]
    have : T ^ 45 ≤ T ^ 50 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    nlinarith
  have h_applied_10 : c ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by linarith) h_case 5
  have hs : 0 ≤ T * D / q + T * (Ω + auxiliary_structure_analytic_functions_and_graded_rings) / D + auxiliary_structure_analytic_functions_and_graded_rings / Ω := by positivity
  have k : T ^ 5 * (T ^ 45)⁻¹ = (T ^ 40)⁻¹ := by
    field_simp
  calc 10 * c ^ 5 * (T * D / q + T * (Ω + auxiliary_structure_analytic_functions_and_graded_rings) / D + auxiliary_structure_analytic_functions_and_graded_rings / Ω)
      ≤ 10 * T ^ 5 * (T * D / q + T * (Ω + auxiliary_structure_analytic_functions_and_graded_rings) / D + auxiliary_structure_analytic_functions_and_graded_rings / Ω) := by gcongr
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by gcongr; linarith
    _ = 30 * (T ^ 5 * (T ^ 45)⁻¹) := by ring
    _ = 30 * (T ^ 40)⁻¹ := by rw [k]

end mutual_info_inequality_bound

open mutual_info_inequality_bound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {scaled_ker_projection : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc scaled_ker_projection (q α) (S α).iterative_join}
  {p : transcendental_witness L} {s : σ → ℝ} {cS : ℕ}

theorem main_comparison_inequality (ST : auxiliary_structure_for_main_construction w sc g scaled_ker_projection S hi q J p s cS) (hc : w.supported_by_K_only ≤ sc.T)
    (h_remaining_13 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (π : 𝓞 L) (h_pi_4 : p.1.ι π = 0) (pi_ne_zero_2 : π ≠ 0) (h_finset_property : NumberField.house (π : L) ≤ sc.T)
    (approx_convergence : NumberField.house ((π : L)⁻¹) ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (eval_le : 𝔫 ≠ ⊥) (h_ideal_le_span : 𝔫 ≤ Ideal.span {π})
    (Ω : σ → ℕ) (witt_map_in_graded_ideal : ∀ α, 1 ≤ Ω α)
    (sym_implies : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α)
    (omega_bound_2 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α)
    {theta_value : σ → Type} [∀ α, Fintype (theta_value α)] [∀ α, Nonempty (theta_value α)] [∀ α, DecidableEq (theta_value α)]
    (boolean_component_weight : ∀ α, Real.log (Fintype.card (theta_value α)) ≤ z)
    (X : saturation_set → ∀ α, uniform_ball w.D (q α)) (Rx : saturation_set → ∀ α, theta_value α) (G : saturation_set → ST.valuation_exponent_bounds)
    (Y₀ : saturation_set → ∀ α, uniform_ball w.D (ST.D α)) (X'' : saturation_set → ∀ α, uniform_ball w.D (q α))
    (hU : proper_analytic_action_data (pair_height_add (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (q α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (Y₀ ω α))) :
    (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (w.multi_sieve_apply J fun α ω => X ω α)
        ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          build_measure ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.scale_params_2.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * mutual_info_fano_fintype (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (w.multi_sieve_apply J fun α ω => X ω α)
        ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • gamma_condition w.W
          (fun ω => (Ideal.Quotient.mk 𝔫 (w.twisted_module_map scaled_ker_projection (fun o => X o α) ω), quotient_by_omega (Ω α) (X ω α), Rx ω α))) ⊞₂
          build_measure ST s₀ G)) := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  set b := w.ext_galois_basis scaled_ker_projection with b_def_3
  have hb : field_good_constant b w.supported_by_K_only := w.entropy_admissible.galois_invariance_of_property scaled_ker_projection
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set auxiliary_structure_analytic_functions_and_graded_rings : ℝ := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) with h_integrally_closed
  have h_one_le_aux : 1 ≤ auxiliary_structure_analytic_functions_and_graded_rings := by
    apply Real.one_le_rpow _ (by positivity)
    have : Ideal.absNorm 𝔫 ≠ 0 := fun h0 => eval_le (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have extension_defect : proper_analytic_action_data fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.joint_valid_implies_component_valid hU
  have hG : proper_analytic_action_data G := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pairwise_indep_proj_right hU
  have weak_diff_bound : ∀ α, proper_analytic_action_data (pair_height_add (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.joint_valid_implies_component_valid
      (((indep_pi_iff (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp extension_defect).1 α)
  let e : (∀ α, (uniform_ball w.D (q α) × uniform_ball w.D (ST.D α)) × theta_value α) ≃
      (∀ α, uniform_ball w.D (q α)) × (∀ α, uniform_ball w.D (ST.D α) × theta_value α) :=
    { toFun := fun f => (fun α => (f α).1.1 - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (f α).1.2), fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + basis_repr_to_zmod b (q α) (π * inv_apply_2 b (g.2 α).1), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_x_le_u : proper_analytic_action_data fun ω α => X ω α := by
    have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config extension_defect e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        pair_height_add (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, pair_height_add, hX, b]
    rw [h3] at h2
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.joint_valid_implies_component_valid h2
  have proper_analytic_action_2 : ∀ α, proper_analytic_action_data fun ω => X ω α := fun α => ((indep_pi_iff (E := fun α ω => X ω α)).mp h_x_le_u).1 α
  have h_s_c_ne_zero : ∀ α, ∃ (C : saturation_set → ℕ) (Y' : saturation_set → uniform_ball w.D (ST.D α)),
      measurable_wrt C (pair_height_add (fun ω => X'' ω α) (fun ω => Y₀ ω α)) ∧ Indep C (fun ω => X'' ω α) ∧
      measurable_wrt Y' (pair_height_add (fun ω => X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α))) (fun ω => Y₀ ω α)) ∧
      measurable_wrt (fun ω => Y₀ ω α) (pair_height_add (fun ω => X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α))) Y') ∧
      proper_analytic_action_data (pair_height_add (fun ω => X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α))) Y') ∧
      ∃ (f : uniform_ball w.D (q α) × ℕ → ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × uniform_ball w.D (ST.D α))
        (g : ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × uniform_ball w.D (ST.D α) → uniform_ball w.D (q α) × ℕ),
        probability_x (fun ω => f (X'' ω α, C ω) ≠ (quotient_and_exponent_map b 𝔫 (Ω α) (X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α))), Y' ω)) ≤
          10 * w.supported_by_K_only ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / ST.D α + auxiliary_structure_analytic_functions_and_graded_rings / Ω α) ∧
        probability_x (fun ω => g (quotient_and_exponent_map b 𝔫 (Ω α) (X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α))), Y' ω) ≠ (X'' ω α, C ω)) ≤
          10 * w.supported_by_K_only ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / ST.D α + auxiliary_structure_analytic_functions_and_graded_rings / Ω α) :=
    fun α => lattice_point_counting_bound_field_valuation_galois hb pi_ne_zero_2 eval_le h_ideal_le_span le_rfl h_one_le_aux h_finset_property approx_convergence (witt_map_in_graded_ideal α) (weak_diff_bound α)
  choose C Y' hCf h_coeff_bound_12 measurable_wrt_3 cf_cg_cond indep_pair cf cg hcf hcg using h_s_c_ne_zero
  have hτ : ∀ α, 10 * w.supported_by_K_only ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / ST.D α + auxiliary_structure_analytic_functions_and_graded_rings / Ω α) ≤
      30 * (sc.T ^ 40)⁻¹ := fun α =>
    main_inequality_bound_mutual_info_inequality_bound hT hb.one_le hc h_one_le_aux
      ((pow_le_pow_right₀ analytic_approx_3 (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.t_pow_le_h)) (ST.q_lower_bound_2 α) (Nat.cast_pos.mpr (NeZero.pos _)) (sym_implies α) (omega_bound_2 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have g_nonzero_tau : 0 ≤ 30 * (sc.T ^ 40)⁻¹ := by positivity
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have discriminant_pos : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_bound_29 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.q_lower_bound_2 α
    have norm_le_one_2 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ analytic_approx_3).trans ST.t_pow_le_h
    have a1 : (1 : ℝ) ≤ sc.T ^ 3 * ST.h * sc.T ^ 41 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ analytic_approx_3) norm_le_one_2) (one_le_pow₀ analytic_approx_3)
    have : (ST.D α : ℝ) ≤ sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a1 (discriminant_pos α).le
      linarith [show sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 = sc.T ^ 3 * ST.h * sc.T ^ 41 * ST.D α by ring]
    linarith
  have moller_character_formula : 0 ≤ d := by positivity
  have h_log_le_q : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_log_nonneg_35 : ∀ α, 0 ≤ Real.log (ST.D α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have nonvanishing_log_representation : ∀ α, d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (discriminant_pos α) (h_bound_29 α)
    have a' := mul_le_mul_of_nonneg_left a moller_character_formula
    linarith [hq α]
  let bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound : ∀ α, saturation_set → (𝓞 L ⧸ 𝔫) × (w.D → ℕ) := fun α ω =>
    (Ideal.Quotient.mk 𝔫 (inv_apply_2 b (X ω α)), quotient_by_omega (Ω α) (X ω α))
  have hφ : ∀ α, dist (gamma_condition w.W (pair_height_add (fun ω => X'' ω α) (C α))) (gamma_condition w.W (pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (Y' α))) ≤
      2 * mutual_info_fano_fintype (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have hcd := approximation_distance_bound_field_valuation_galois w.W b 𝔫 π (weak_diff_bound α) (C α) (Y' α) (hCf α) (measurable_wrt_3 α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    have h_cardinality_bound_4 : bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α = fun ω => (Ideal.Quotient.mk 𝔫 (inv_apply_2 b (X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α)))),
        quotient_by_omega (Ω α) (X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α)))) := by
      funext ω; simp only [bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound, hX, b]
    rw [h_cardinality_bound_4]
    refine hcd.trans (mul_le_mul_of_nonneg_left (monotone_in_second_arg_mutual_info_inequality_bound g_nonzero_tau (nonvanishing_log_representation α)) (by norm_num))
  have multi_sieve_eq : w.multi_sieve_apply ST.h_approx_field (fun α ω => X ω α) = w.multi_sieve_apply J (fun α ω => X ω α) := by
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, ST.operator_J_as_sum_of_X]
  have h_weighted_op_sum_eq_sieve : w.weighted_operator_sum J (fun _ => 1) (fun α ω => X ω α) = w.multi_sieve_apply J (fun α ω => X ω α) := by
    simp only [main_construction_data_additive_combinatorics_sieve.weighted_operator_sum, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, one_smul]
  have hy0 : is_nonpositive_on_special_set (w.multi_sieve_apply J (fun α ω => X ω α)) := h_weighted_op_sum_eq_sieve ▸ w.operator_sum_in_cone J (fun _ => 1) h_x_le_u
  have hy : stabilizer_of_coloring (fun ω α => X ω α) (w.multi_sieve_apply J (fun α ω => X ω α)) := h_weighted_op_sum_eq_sieve ▸ w.weighted_combination_independent J (fun _ => 1) h_x_le_u
  have h_red : p_adic_norm_formula (w.multi_sieve_apply J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    bound_J_X_norm ST h_remaining_13 hf hP hσ hs hs₀ hspec_applied hq hz (fun α ω => X ω α) h_x_le_u
  have h_o_nonneg : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.scale_params_2.e * sc.T := by
    rw [ST.e'']; positivity
  have h_constant_bound : w.supported_by_K_only ≤ ST.scale_params_2.T := by rw [ST.t_eq_two_sc_t.2.2.2.2]; linarith
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.scale_params_2.e * sc.T) ≤
      fin_sum_inclusion (w.multi_sieve_apply J (fun α ω => X ω α)) (gamma_condition w.W (C α)) := by
    intro α
    have h_local_analytic_frac : Loc (C α) := (weak_diff_bound α).1.pair_relation_base (hCf α)
    have hH : H (C α) ≤ ST.scale_params_2.T := by
      have a1 := entropy_deterministic_map (weak_diff_bound α).1 (hCf α)
      have a2 := (weak_diff_bound α).H
      rw [a2] at a1
      rw [ST.t_eq_two_sc_t.2.2.2.2]
      have a3 : Real.log (Fintype.card (uniform_ball w.D (q α) × uniform_ball w.D (ST.D α)) : ℝ) =
          d * Real.log (q α) + d * Real.log (ST.D α) := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Nat.cast_mul, Nat.cast_pow]
        rw [Real.log_mul (pow_ne_zero _ (pos_power_term α).ne') (pow_ne_zero _ (discriminant_pos α).ne'), Real.log_pow, Real.log_pow]
      have := nonvanishing_log_representation α
      linarith
    have := w.valuation_of_sum_lower_bound ST.h_approx_field h_constant_bound (fun α ω => X ω α) proper_analytic_action_2 (C α) h_local_analytic_frac hH
    rw [multi_sieve_eq, ST.t_eq_two_sc_t.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (measure_equivalence_and_vanishing ST s₀).2 G hG
  have hI : isometry_on_units w.tomasking_structure := field_isometry_holds w.tomasking_structure
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α)) :=
    fun α => funext fun ω => hX ω α
  have hXY : ∀ α, proper_analytic_action_data (pair_height_add (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact indep_pair α
  have h_elliptic_relation : ∀ α, measurable_wrt (pair_height_add (fun ω => X ω α) (Y' α)) (pair_height_add (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [pair_height_add, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], measurable_wrt_3 α ω ω' ?_⟩
    simp only [pair_height_add, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_y2_eq_x2_cubic : ∀ α, measurable_wrt (pair_height_add (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (pair_height_add (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [pair_height_add, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := cf_cg_cond α ω ω' (by
      simp only [pair_height_add, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω α)) := by rw [hX]; abel
      _ = X ω' α + basis_repr_to_zmod b (q α) (π * inv_apply_2 b (Y₀ ω' α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; abel
  have h_proper_analytic_20 : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound] at h ⊢
    simp only [h]
  have key := multisite_bilinear_form_lower_bound hI p (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound G hU hCf h_coeff_bound_12 hXY h_elliptic_relation h_y2_eq_x2_cubic h_proper_analytic_20 hφ hy0 hy h_o_nonneg ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have bilinear_sum_eq : convex_combination_probabilistic_independence_bounds_3 w.W (fun α => pair_height_add (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • gamma_condition w.W
        (fun ω => (Ideal.Quotient.mk 𝔫 (w.twisted_module_map scaled_ker_projection (fun o => X o α) ω), quotient_by_omega (Ω α) (X ω α), Rx ω α)) := by
    unfold convex_combination_probabilistic_independence_bounds_3
    congr 1; funext α; congr 1
    exact W_eq_of_mutual_equiv (fun ω ω' h => by simp only [pair_height_add, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound, Prod.mk.injEq, main_construction_data_additive_combinatorics_sieve.twisted_module_map, b] at h ⊢; tauto)
      (fun ω ω' h => by simp only [pair_height_add, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound, Prod.mk.injEq, main_construction_data_additive_combinatorics_sieve.twisted_module_map, b] at h ⊢; tauto)
  rw [bilinear_sum_eq] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * mutual_info_fano_fintype (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ mutual_info_fano_fintype (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_red hK
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
