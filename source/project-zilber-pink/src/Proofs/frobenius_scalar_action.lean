module
public import Proofs.diophantine_approximation_frame
public import Proofs.power_decay_inequality
public import Proofs.quadratic_form_increment
public import Proofs.swap_inequality_bound
public import Proofs.frobenius_operator_estimate
public import Proofs.norm_coverage_condition
public import Proofs.residual_pairing_preservation
public import Proofs.field_norm_log_identity
public import Proofs.frobenius_lift_properties
public import Proofs.power_t_error_bounds
public import Proofs.power_decay_estimates
public import Proofs.prime_power_norm

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_structure_main_existence_theorem

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

def iterated_map_element : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) (w.A.res p.1.P).M :=
  (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction (Λ := prime_field_construction p.1.P) (M := (w.A.res p.1.P).M))^[prime_ideal_conductor p - 1] S.D.def_height_bounds_and_constructions_2

namespace prime_power_norm_properties

include S in
theorem sc_T_lower_bound : 100 ≤ sc.T := by
  rw [S.T_eq]
  exact S.h_lower_bound_17.trans (le_self_pow₀ (by linarith [S.h_lower_bound_17]) (by norm_num))

include S in
theorem g_beta_lower_bound : 1 ≤ g.β := by
  obtain ⟨-, hW⟩ := S.D.jacobian_u_bound_exp
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := hW
  exact (one_le_pow₀ (by linarith [sc_T_lower_bound S])).trans h3

include S in
theorem p_bound_by_T : prime_power_exponent p ≤ sc.T := by
  obtain ⟨h1, h2⟩ := field_norm_log_identity.field_norm_log_identity_2 p
  rw [S.D.card_eq] at h2
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.D.c₀⟩
  have hP : 0 ≤ Real.log (prime_ideal_degree p : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)
  have : Real.log (prime_power_exponent p) ≤ Real.log (Fintype.card C) := by linarith
  exact ((Real.log_le_log_iff (by linarith) hC).mp this).trans S.D.card_le

theorem beta_pull_scaling (s : OnePoint (algebraic_closure_zmod p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    martingale_type_via_monotone_linear_growth.derivation_image s (r • z) S.iterated_map_element =
      prime_power_exponent p * martingale_type_via_monotone_linear_growth.derivation_image ((prime_field_construction p.1.P).up (prime_ideal_conductor p - 1) s) ((r / prime_power_norm p) • z) S.D.def_height_bounds_and_constructions_2 :=
  field_frobenius_lift_properties.frame_value_subtraction _ _ _ _ _

theorem frobenius_lift_formula (hτ : S.D.signed_divisors.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.signed_divisors.τ • a) ^ ((p.1.P : ℕ) ^ (prime_ideal_conductor p - 1)) = p.1.ι a) (v : C) :
    (prime_field_construction p.1.P).up (prime_ideal_conductor p - 1) (S.E.scaled_y0 v) = S.D.scaled_y0 v := by
  unfold field_construction_data_main_existence_theorem_3.scaled_y0
  rw [field_frobenius_lift_properties.frobenius_lift_formula, hQ, hτ, one_smul, S.term_mpxtrk]

theorem c0_maps_to_zero : S.D.scaled_y0 S.D.c₀ = ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
  unfold field_construction_data_main_existence_theorem_3.scaled_y0
  rw [S.D.ul_c0_eq_zero, _root_.smul_zero, map_zero]

end prime_power_norm_properties

theorem field_bound_with_norm_condition (hτ : S.D.signed_divisors.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.signed_divisors.τ • a) ^ ((p.1.P : ℕ) ^ (prime_ideal_conductor p - 1)) = p.1.ι a) (shifted_family : ℝ≥0)
    (effective_transfer_hyp : (shifted_family : ℝ) ≤ S.D.lo) (shifted_family_bound : (shifted_family : ℝ) ≤ g.β * S.r_val ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.good_zeta_condition S.iterated_map_element shifted_family (prime_power_exponent p * S.D.hi).toNNReal S.D.extended_sum_with_sigma S.D.def_height_bounds_and_constructions_5 := by
  have hT := prime_power_norm_properties.sc_T_lower_bound S
  have hβ := prime_power_norm_properties.g_beta_lower_bound S
  have h_q_plus_one_bound := prime_power_norm_properties.prime_power_norm_lower_bound p
  have pair_second_component := prime_power_norm_properties.p_bound_by_T S
  have h_log_height_nonneg_2 : 0 < prime_power_exponent p := by linarith
  have h_q_ne_bot : prime_power_exponent p ≠ 0 := h_log_height_nonneg_2.ne'
  have h_is_open_t := S.h_lower_bound_17
  have h_indep_family_2 := S.T_eq
  have ideal_le_lies_over : prime_power_exponent p * S.D.o ≤ S.epsilon_param := power_decay_estimates.power_decay_inequality_power_decay_estimates h_is_open_t h_indep_family_2 g.beta_pos_x h_log_height_nonneg_2.le pair_second_component
  have hx0 := norm_nonneg_normed_cone_structure_3 (w.field_map p (S.xs S.D.c₀))
  have hxs : p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 ≤ S.r_val ^ 6 := S.squared_eval_bound_valuation_bounds_existence_2
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    power_decay_estimates.log_linear_bound_power_decay_estimates hT (NumberField.house_nonneg _) (S.D.abs_le_mul_height_one v)
  have h_ratio_nonneg : 0 < S.D.hi := lt_of_lt_of_le g.beta_pos_x (S.D.lower_endpoint_bound.trans S.D.lo_le)
  have h_hi_nonneg : 0 ≤ prime_power_exponent p * S.D.hi := mul_nonneg h_log_height_nonneg_2.le h_ratio_nonneg.le
  have h_coe_to_nnreal : (((prime_power_exponent p * S.D.hi).toNNReal : ℝ≥0) : ℝ) = prime_power_exponent p * S.D.hi := Real.coe_toNNReal _ h_hi_nonneg
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.beta_pos_x.le) (zpow_nonneg (by linarith) _)
  refine ⟨field_frobenius_lift_properties.property_2 _ S.D.property_2, ?_, ?_, ?_, ?_, ?_⟩
  · have denominator_bound_bound_expression_positivity : p_adic_norm_formula S.iterated_map_element = p_adic_norm_formula S.D.def_height_bounds_and_constructions_2 := field_frobenius_lift_properties.eq_norm_x _ _
    obtain ⟨V₀, v_bound, hpr, hx⟩ := S.witt_congruence S.D.c₀
    have h1 := S.D.height_squared_inequality (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (hh _) V₀ v_bound hpr _ hx
    have h2 := power_decay_estimates.shifted_power_decay h_is_open_t h_indep_family_2 hx0 hxs
    rw [denominator_bound_bound_expression_positivity]
    show p_adic_norm_formula S.D.def_height_bounds_and_constructions_2 ^ 2 ≤ p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 + S.r_val ^ (-200 : ℤ)
    linarith
  · have def_adjoint_commutator : S.iterated_map_element.digit_weighted_with_piecewise_gamma = prime_power_exponent p * S.D.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma := field_frobenius_lift_properties.as_sup _ S.D.property_2
    have subfield_gen_le : S.E.is_eisenstein_conjugate S.E.Y = S.D.is_eisenstein_conjugate S.D.Y := congrArg (gamma_condition (w.A.res p.1.P)) S.Y_apply
    rw [subfield_gen_le, prime_power_norm_properties.beta_pull_scaling, def_adjoint_commutator, field_frobenius_lift_properties.frobenius_lift_fixes_infinity, h_coe_to_nnreal]
    set r : ℝ≥0 := (prime_power_exponent p * S.D.hi).toNNReal / prime_power_norm_properties.prime_power_norm p with hr'
    have hr : (r : ℝ) = S.D.hi := by
      rw [hr', NNReal.coe_div, prime_power_norm_properties.prime_power_norm_cast_eq, h_coe_to_nnreal]
      field_simp
    have h := S.D.lower_bound_scaled_distance r (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hr]; exact hhi) (by rw [hr])
      (by rw [hr]; exact S.D.upper_bound_epsilon_bound_formulas_2)
    rw [hr] at h
    have h' := mul_le_mul_of_nonneg_left h h_log_height_nonneg_2.le
    linarith
  · intro v
    have maps_to_approx : S.E.def_height_bounds_and_constructions_4 v = S.D.def_height_bounds_and_constructions_4 v := by simp only [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_4, S.X_eq, S.term_mpxtrk, S.Y_apply]
    have hF : S.E.is_eisenstein_conjugate (fun o => (S.E.def_height_bounds_and_constructions_4 v o, S.E.signed_divisors.T₀ o)) = S.D.is_eisenstein_conjugate (fun o => (S.D.def_height_bounds_and_constructions_4 v o, S.D.signed_divisors.T₀ o)) := by
      rw [maps_to_approx, S.theta_level_eq]
    rw [hF, prime_power_norm_properties.beta_pull_scaling, prime_power_norm_properties.frobenius_lift_formula S hτ hQ]
    set r : ℝ≥0 := shifted_family / prime_power_norm_properties.prime_power_norm p with hr'
    have hr : (r : ℝ) = shifted_family / prime_power_exponent p := by rw [hr', NNReal.coe_div, prime_power_norm_properties.prime_power_norm_cast_eq]
    have h := S.D.height_lower_bound_finite_v v r (by rw [hr]; exact (div_le_self (NNReal.coe_nonneg shifted_family) h_q_plus_one_bound).trans effective_transfer_hyp)
    have h' := mul_le_mul_of_nonneg_left h h_log_height_nonneg_2.le
    have e : prime_power_exponent p * ((r : ℝ) * S.D.extended_sum_with_sigma) = shifted_family * S.D.extended_sum_with_sigma := by rw [hr]; field_simp
    linarith
  · intro v
    obtain ⟨V, hV, hp, hxv⟩ := S.witt_congruence v
    rw [prime_power_norm_properties.beta_pull_scaling, prime_power_norm_properties.frobenius_lift_formula S hτ hQ]
    have hδ : (S.δ : ℝ) = S.r_val ^ (-40 : ℤ) := Real.coe_toNNReal _ (zpow_nonneg (by linarith) _)
    set r : ℝ≥0 := S.δ * shifted_family / prime_power_norm_properties.prime_power_norm p with hr'
    have hr : (r : ℝ) = S.r_val ^ (-40 : ℤ) * shifted_family / prime_power_exponent p := by
      rw [hr', NNReal.coe_div, prime_power_norm_properties.prime_power_norm_cast_eq, NNReal.coe_mul, hδ]
    have h_bound_78 : S.r_val ^ (-40 : ℤ) * shifted_family ≤ g.β := by
      have e : S.r_val ^ (-40 : ℤ) * S.r_val ^ 2 = S.r_val ^ (-38 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (by linarith))]
        norm_num
      have h_pow_mono_2 : S.r_val ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
      calc S.r_val ^ (-40 : ℤ) * shifted_family ≤ S.r_val ^ (-40 : ℤ) * (g.β * S.r_val ^ 2) :=
            mul_le_mul_of_nonneg_left shifted_family_bound (zpow_nonneg (by linarith) _)
        _ = g.β * (S.r_val ^ (-40 : ℤ) * S.r_val ^ 2) := by ring
        _ ≤ g.β * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left h_pow_mono_2 g.beta_pos_x.le
        _ = g.β := mul_one _
    have h_r_le_complexity : (r : ℝ) ≤ S.D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := by
      rw [hr, S.consistency_eq_beta]
      exact (div_le_self (mul_nonneg (zpow_nonneg (by linarith) _) (NNReal.coe_nonneg shifted_family)) h_q_plus_one_bound).trans h_bound_78
    have h := S.D.height_inequality_scaled (S.D.ul v) (S.D.off v) (hh v) v rfl V hV hp (S.xs v) hxv r h_r_le_complexity
    rw [S.eval_eq_at_base_valuation_bounds_existence_2 v] at h
    have h_sum_bound_4 := power_decay_estimates.combined_power_decay h_is_open_t h_indep_family_2 g.beta_pos_x (NNReal.coe_nonneg shifted_family) shifted_family_bound hx0 hxs
    have h' := mul_le_mul_of_nonneg_left h h_log_height_nonneg_2.le
    have key : prime_power_exponent p * ((r : ℝ) * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 -
        r * (p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        S.r_val ^ (-40 : ℤ) * shifted_family * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 -
        S.r_val ^ (-40 : ℤ) * shifted_family * ((p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) := by
      rw [hr]
      field_simp
    show ((S.δ * shifted_family : ℝ≥0) : ℝ) * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 - g.β * S.r_val ^ (-140 : ℤ) ≤
      prime_power_exponent p * martingale_type_via_monotone_linear_growth.derivation_image (S.D.scaled_y0 v) (r • w.field_map p (S.xs v)) S.D.def_height_bounds_and_constructions_2
    rw [NNReal.coe_mul, hδ]
    linarith
  · have equiv_prod_congr_e6 : fin_sum_inclusion S.iterated_map_element (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (prime_field_construction p.1.P) (w.field_map p (S.B.neg_2 w.W))) =
        fin_sum_inclusion S.D.def_height_bounds_and_constructions_2 (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (prime_field_construction p.1.P) (w.field_map p (S.B.neg_2 w.W))) := field_frobenius_lift_properties.frobenius_preserves_pairing _ _ _
    rw [equiv_prod_congr_e6, h_coe_to_nnreal]
    have h := S.D.height_lower_bound_via_basis S.B S.hB
    have h' := mul_le_mul_of_nonneg_left h h_hi_nonneg
    have beta_in_t : 0 < g.β * sc.T ^ 2 := mul_pos g.beta_pos_x (pow_pos (by linarith) 2)
    have h_bounded_poly : S.D.hi / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ S.D.upper_bound_epsilon_bound_formulas_2 beta_in_t.le
    have key : prime_power_exponent p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) ≤ prime_power_exponent p * S.D.o := by
      calc prime_power_exponent p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) = prime_power_exponent p * S.D.o * (S.D.hi / (g.β * sc.T ^ 2)) := by ring
        _ ≤ prime_power_exponent p * S.D.o * 1 := mul_le_mul_of_nonneg_left h_bounded_poly (mul_nonneg h_log_height_nonneg_2.le ho)
        _ = prime_power_exponent p * S.D.o := mul_one _
    linarith

theorem field_approximation_error_bound (hτ : S.D.signed_divisors.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.signed_divisors.τ • a) ^ ((p.1.P : ℕ) ^ (prime_ideal_conductor p - 1)) = p.1.ι a)
    (hη : S.r_val⁻¹ ≤ g.η) (eta_le_one_2 : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * prime_power_exponent p)
    (h_theta_le_bound : 1 ≤ Real.exp (-g.η) * S.D.lo * prime_power_exponent p) (h_eventually_5 : Real.exp (-g.η) * S.D.lo * prime_power_exponent p ≤ g.β * S.r_val ^ 3) :
    fin_sum_inclusion S.iterated_map_element S.E.def_height_bounds_and_constructions_2 ≤ fin_sum_inclusion (w.field_map p S.u') (S.Φ S.D.c₀) + S.r_val ^ (-31 : ℤ) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT := prime_power_norm_properties.sc_T_lower_bound S
  have hβ := prime_power_norm_properties.g_beta_lower_bound S
  have h_q_plus_one_bound := prime_power_norm_properties.prime_power_norm_lower_bound p
  have h_log_height_nonneg_2 : 0 < prime_power_exponent p := by linarith
  have h_q_ne_bot : prime_power_exponent p ≠ 0 := h_log_height_nonneg_2.ne'
  have h_is_open_t := S.h_lower_bound_17
  have h_indep_family_2 := S.T_eq
  have hlo : g.β ≤ S.D.lo := S.D.lower_endpoint_bound
  have h_cc_nonzero := g.h_eta_pos_3
  obtain ⟨t_exp_neg_eta, h_theta_eq⟩ : ∃ t : ℝ, t = Real.exp (-g.η) := ⟨_, rfl⟩
  rw [← h_theta_eq] at hθ h_theta_le_bound h_eventually_5
  have exp_pos_2 : 0 < t_exp_neg_eta := h_theta_eq ▸ Real.exp_pos _
  have theta_ne_zero : t_exp_neg_eta ≠ 0 := exp_pos_2.ne'
  have h_lt_one : t_exp_neg_eta < 1 := by
    have := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero, ← h_theta_eq] at this
  have third_le_w : 1 / 3 ≤ t_exp_neg_eta := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-1) ≤ t_exp_neg_eta := h_theta_eq ▸ Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) h3.le
    linarith
  have lo_times_exponent_nonneg : 0 ≤ S.D.lo * prime_power_exponent p := mul_nonneg (g.beta_pos_x.le.trans hlo) h_log_height_nonneg_2.le
  have h_exponent_bound : S.D.lo * prime_power_exponent p ≤ 3 * g.β * S.r_val ^ 3 := by
    have := mul_le_mul_of_nonneg_right third_le_w lo_times_exponent_nonneg
    linarith
  have h_quotient_prop : prime_power_exponent p ≤ 3 * S.r_val ^ 3 := by
    have : g.β * prime_power_exponent p ≤ g.β * (3 * S.r_val ^ 3) := by
      have := mul_le_mul_of_nonneg_right hlo h_log_height_nonneg_2.le
      linarith
    exact le_of_mul_le_mul_left this g.beta_pos_x
  obtain ⟨θ, h_continuous_theta⟩ : ∃ t : ℝ≥0, (t : ℝ) = t_exp_neg_eta := ⟨⟨t_exp_neg_eta, exp_pos_2.le⟩, rfl⟩
  obtain ⟨b, hbc⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨g.β, g.beta_pos_x.le⟩, rfl⟩
  obtain ⟨eta_T_extended, applied_result⟩ : ∃ t : ℝ≥0, (t : ℝ) = t_exp_neg_eta * S.D.lo * prime_power_exponent p :=
    ⟨⟨t_exp_neg_eta * S.D.lo * prime_power_exponent p, by have := mul_nonneg exp_pos_2.le lo_times_exponent_nonneg; linarith⟩, rfl⟩
  rw [← applied_result] at hθ h_theta_le_bound h_eventually_5
  have h_siegel_exists : 0 < θ := NNReal.coe_pos.mp (h_continuous_theta ▸ exp_pos_2)
  have h_theta_lt_one : θ < 1 := NNReal.coe_lt_coe.mp (by rw [h_continuous_theta, NNReal.coe_one]; exact h_lt_one)
  obtain ⟨ε, h_coeff_zero_8⟩ : ∃ e : ℝ≥0, e = (1 - θ) * b := ⟨_, rfl⟩
  have h_epsilon_bound_2 : (ε : ℝ) = (1 - t_exp_neg_eta) * g.β := by
    rw [h_coeff_zero_8, NNReal.coe_mul, NNReal.coe_sub h_theta_lt_one.le, NNReal.coe_one, h_continuous_theta, hbc]
  have h_m_le : g.β / (2 * S.r_val) ≤ (ε : ℝ) := by
    rw [h_epsilon_bound_2, h_theta_eq]
    exact exp_lower_bound_main_existence_theorem (by linarith) hη eta_le_one_2 g.beta_pos_x.le
  have epsilon_zero : (0 : ℝ) < ε := lt_of_lt_of_le (div_pos g.beta_pos_x (by linarith)) h_m_le
  have hε0 : 0 < ε := NNReal.coe_pos.mp epsilon_zero
  have e2_intertwining : ε / (1 - θ) = b := by
    rw [h_coeff_zero_8]
    exact mul_div_cancel_left₀ b (tsub_pos_of_lt h_theta_lt_one).ne'
  obtain ⟨V₀, v_bound, hpr, hx⟩ := S.witt_congruence S.D.c₀
  have hh := power_decay_estimates.log_linear_bound_power_decay_estimates hT (NumberField.house_nonneg _) (S.D.abs_le_mul_height_one S.D.c₀)
  have h_height_bound_30 := prime_power_norm_properties.c0_maps_to_zero S
  have h_norm_bound_42 := field_frobenius_lift_properties.scale_zero_id (P := p.1.P) (prime_ideal_conductor p - 1)
  have hbx : w.field_map p (S.fast_growth_property.top w.W) = S.D.is_eisenstein_conjugate S.D.signed_divisors.X := (residual_preserves_top w.tomasking_structure p S.fast_growth_property).trans S.hBX.top
  have h_bound_105 : S.E.is_eisenstein_conjugate S.E.signed_divisors.X = S.D.is_eisenstein_conjugate S.D.signed_divisors.X := congrArg (gamma_condition (w.A.res p.1.P)) S.X_eq
  have hx0 := norm_nonneg_normed_cone_structure_3 (w.field_map p (S.xs S.D.c₀))
  have hxs : p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 ≤ S.r_val ^ 6 := S.squared_eval_bound_valuation_bounds_existence_2
  have nonneg_2 : (0 : ℝ) ≤ S.r_val := by linarith
  have h_prod_ne_zero : p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ≤ S.r_val ^ 3 :=
    prime_power_norm_properties.val_group_sq_le_one_imp_le_one hx0 (pow_nonneg nonneg_2 3) (hxs.trans_eq (by ring))
  have hF0 := norm_nonneg_normed_cone_structure_3 (S.D.is_eisenstein_conjugate S.D.signed_divisors.X)
  have h_obtain_9 : p_adic_norm_formula (S.D.is_eisenstein_conjugate S.D.signed_divisors.X) ≤ S.r_val :=
    prime_power_norm_properties.val_group_sq_le_one_imp_le_one hF0 nonneg_2 (S.squared_measure_bound_X.trans (by nlinarith))
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.beta_pos_x.le) (zpow_nonneg (by linarith) _)
  have cast_expansion_eq : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  obtain ⟨tau_f_in_valuation_ring, equiv_left_ne_zero⟩ : ∃ o : ℝ, o = S.D.lo * prime_power_exponent p * S.delta_mul_preserves_relation + prime_power_exponent p * S.D.o +
      g.β * (p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ o : ℝ, o = (eta_T_extended : ℝ) * (S.D.base_sum_none + S.delta_mul_preserves_relation) := ⟨_, rfl⟩
  have h_mv_eval_eq : 0 ≤ g.β * (p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) :=
    mul_nonneg (mul_nonneg g.beta_pos_x.le (by linarith)) cast_expansion_eq
  have h_nonneg_product_36 : 0 ≤ S.D.lo * prime_power_exponent p * S.delta_mul_preserves_relation := mul_nonneg lo_times_exponent_nonneg S.delta_mul_preserves_relation_2
  have h_qo_nonneg := mul_nonneg h_log_height_nonneg_2.le ho
  have h1 : m / θ - tau_f_in_valuation_ring ≤ martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (θ⁻¹ • (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X)) S.iterated_map_element := by
    rw [_root_.smul_smul, prime_power_norm_properties.beta_pull_scaling, h_norm_bound_42]
    have hr : ((θ⁻¹ * eta_T_extended / prime_power_norm_properties.prime_power_norm p : ℝ≥0) : ℝ) = S.D.lo := by
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, prime_power_norm_properties.prime_power_norm_cast_eq, h_continuous_theta, applied_result, div_eq_iff h_q_ne_bot,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ theta_ne_zero, one_mul]
    have hc := S.D.ergodic_avg_zero _ hr.le
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_log_height_nonneg_2.le
    have em : m / (θ : ℝ) = S.D.lo * prime_power_exponent p * (S.D.base_sum_none + S.delta_mul_preserves_relation) := by
      rw [hm, applied_result, h_continuous_theta, div_eq_iff theta_ne_zero]
      ring
    rw [em, equiv_left_ne_zero]
    linarith
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 - tau_f_in_valuation_ring ≤
      martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) ((ε / (1 - θ)) • w.field_map p (S.xs S.D.c₀)) S.iterated_map_element := by
    rw [e2_intertwining, prime_power_norm_properties.beta_pull_scaling, h_norm_bound_42, ← h_height_bound_30, hbc]
    have hr : ((b / prime_power_norm_properties.prime_power_norm p : ℝ≥0) : ℝ) = g.β / prime_power_exponent p := by
      rw [NNReal.coe_div, prime_power_norm_properties.prime_power_norm_cast_eq, hbc]
    have h_r_le_complexity : ((b / prime_power_norm_properties.prime_power_norm p : ℝ≥0) : ℝ) ≤ S.D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := by
      rw [hr, S.consistency_eq_beta]
      exact div_le_self g.beta_pos_x.le h_q_plus_one_bound
    have hc := S.D.height_inequality_scaled (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ v_bound hpr (S.xs S.D.c₀) hx _ h_r_le_complexity
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_log_height_nonneg_2.le
    have key : prime_power_exponent p * (g.β / prime_power_exponent p * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 - g.β / prime_power_exponent p * (p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        g.β * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 - g.β * (p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
      field_simp
    rw [equiv_left_ne_zero]
    linarith
  have h3 : fin_sum_inclusion (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) (w.field_map p (S.xs S.D.c₀)) ≤ m := by
    rw [inner_smul_left_nnreal, hermitian_trace_form_symmetric, hm]
    exact mul_le_mul_of_nonneg_left S.bound_valuation_bounds_existence (NNReal.coe_nonneg eta_T_extended)
  have h4 : dist (S.iterated_map_element.box_sum_over_finite_set ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))) (w.field_map p (S.xs S.D.c₀)) ≤ S.D.tolerance_epsilon := by
    have e : S.iterated_map_element.box_sum_over_finite_set ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) = S.D.def_height_bounds_and_constructions_2.box_sum_over_finite_set ((prime_field_construction p.1.P).up (prime_ideal_conductor p - 1) ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))) := field_frobenius_lift_properties.box_sum_over_finite_set _ _ _
    rw [e, h_norm_bound_42, ← h_height_bound_30]
    exact S.D.distance_bound_under_locality_conditions (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ v_bound hpr _ hx
  have G : (ε : ℝ) * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 - tau_f_in_valuation_ring - p_adic_norm_formula (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) * S.D.tolerance_epsilon ≤
      martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X ⊞₂ ε • w.field_map p (S.xs S.D.c₀)) S.iterated_map_element - martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) S.iterated_map_element :=
    power_param (p.1.P : ℕ) ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) θ ε h_siegel_exists h_theta_lt_one hε0 h1 h2 h3 h4
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) (eta_T_extended • w.field_map p (S.fast_growth_property.neg_2 w.W)) := by
    rw [← hbx]
    exact prime_power_norm_properties.antipodal_smul S.is_orth_pair eta_T_extended
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) (eta_T_extended • w.field_map p (S.fast_growth_property.neg_2 w.W)) (w.field_map p (S.xs S.D.c₀)) := by
    rw [← hbx]
    exact prime_power_norm_properties.mirror_smul_x S.orthogonal_all_levels eta_T_extended
  have cl_plus_aj_bound : (ε : ℝ) * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 - (tau_f_in_valuation_ring + p_adic_norm_formula (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) * S.D.tolerance_epsilon) ≤
      martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X ⊞₂ ε • w.field_map p (S.xs S.D.c₀)) S.iterated_map_element - martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) S.iterated_map_element := by
    linarith [G]
  have denominator_bound_bound_expression_positivity : p_adic_norm_formula S.iterated_map_element = p_adic_norm_formula S.D.def_height_bounds_and_constructions_2 := field_frobenius_lift_properties.eq_norm_x _ _
  have hζ : p_adic_norm_formula S.iterated_map_element ^ 2 ≤ p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) ^ 2 + (p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
    rw [denominator_bound_bound_expression_positivity]
    exact S.D.height_squared_inequality (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh V₀ v_bound hpr _ hx
  have htT : (eta_T_extended : ℝ) ≤ g.β * sc.T ^ 2 := by
    refine h_eventually_5.trans (mul_le_mul_of_nonneg_left ?_ g.beta_pos_x.le)
    rw [h_indep_family_2, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_beta_prop : -S.E.o ≤ martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) S.E.def_height_bounds_and_constructions_2 - S.E.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma := by
    have := S.E.height_upper_bound_zero eta_T_extended (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h_theta_le_bound) hθ htT
    rwa [h_bound_105] at this
  have last_component_5 := S.E.dist_bound_with_sqrt_error S.height_bound_for_large_conductor S.u' S.swapped_valuation_cond
  have hβ' : -((eta_T_extended : ℝ) * S.delta_mul_preserves_relation) ≤ fin_sum_inclusion (w.field_map p S.u') (eta_T_extended • w.field_map p (S.fast_growth_property.neg_2 w.W)) := by
    rw [inner_smul_right_normed_cone_structure]
    have := mul_le_mul_of_nonneg_left S.h_delta_inner_product (NNReal.coe_nonneg eta_T_extended)
    linarith
  have is_killing_subalgebra : (ε : ℝ) * fin_sum_inclusion S.iterated_map_element S.E.def_height_bounds_and_constructions_2 ≤ (ε : ℝ) * fin_sum_inclusion (w.field_map p S.u') (w.field_map p (S.xs S.D.c₀)) + (eta_T_extended : ℝ) * S.delta_mul_preserves_relation - -S.E.o +
      (S.E.tolerance_epsilon + √(2 * S.E.error_bound_expression_height_bounds_and_constructions (6 * S.E.tolerance_epsilon * √sc.T) / S.E.cur.k) / S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) *
        (p_adic_norm_formula (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) + (ε : ℝ) * p_adic_norm_formula (w.field_map p (S.xs S.D.c₀))) +
      p_adic_norm_formula S.E.def_height_bounds_and_constructions_2 * √((ε : ℝ) ^ 2 *
        ((p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) + 2 * (ε : ℝ) * (tau_f_in_valuation_ring + p_adic_norm_formula (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) * S.D.tolerance_epsilon)) :=
    swap (p.1.P : ℕ) ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) OnePoint.infty ε h_le_two_s_minus_t hk cl_plus_aj_bound hζ S.E.property_2 h_beta_prop last_component_5 hβ'
  have norm_nonneg_z := norm_nonneg_normed_cone_structure_3 (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X)
  have hz : p_adic_norm_formula (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) ≤ g.β * S.r_val ^ 4 := by
    rw [norm_smul_nnreal]
    calc (eta_T_extended : ℝ) * p_adic_norm_formula (S.D.is_eisenstein_conjugate S.D.signed_divisors.X) ≤ (g.β * S.r_val ^ 3) * S.r_val :=
          mul_le_mul h_eventually_5 h_obtain_9 hF0 (mul_nonneg g.beta_pos_x.le (pow_nonneg nonneg_2 3))
      _ = g.β * S.r_val ^ 4 := by ring
  have h_orthogonal_nilpotent := norm_nonneg_normed_cone_structure_3 S.E.def_height_bounds_and_constructions_2
  have h_comp_eq_3 : p_adic_norm_formula S.E.def_height_bounds_and_constructions_2 ≤ 2 * S.r_val ^ 3 := by
    have h1 := S.E.height_bound_under_swap S.u' S.swapped_valuation_cond
    have h2 := power_decay_estimates.shifted_power_decay h_is_open_t h_indep_family_2 (norm_nonneg_normed_cone_structure_3 (w.field_map p S.u')) S.squared_eval_u_prime_bound
    have h3 : S.r_val ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ S.r_val ^ 6 := one_le_pow₀ (by linarith)
    refine prime_power_norm_properties.val_group_sq_le_one_imp_le_one h_orthogonal_nilpotent (by have := pow_nonneg nonneg_2 3; linarith) ?_
    have e : (2 * S.r_val ^ 3) ^ 2 = 4 * S.r_val ^ 6 := by ring
    rw [e]
    linarith [S.squared_eval_u_prime_bound]
  have transition_matrix_existence : (0 : ℝ) < S.E.cur.k := by
    rw [S.E.cur.hk]
    exact_mod_cast Nat.ceil_pos.mpr (pow_pos (by linarith) 60)
  have ho₂ : S.E.tolerance_epsilon + √(2 * S.E.error_bound_expression_height_bounds_and_constructions (6 * S.E.tolerance_epsilon * √sc.T) / S.E.cur.k) / S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function ≤
      9 * sc.T ^ (-3 : ℤ) :=
    power_error_bounds.power_t_bound hT hβ S.E.signed_divisors.beta_le_complexity transition_matrix_existence
  have h_o2_nonneg : 0 ≤ S.E.tolerance_epsilon + √(2 * S.E.error_bound_expression_height_bounds_and_constructions (6 * S.E.tolerance_epsilon * √sc.T) / S.E.cur.k) / S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function :=
    add_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))
      (div_nonneg (Real.sqrt_nonneg _) (g.beta_pos_x.le.trans S.E.signed_divisors.beta_le_complexity))
  have hE := power_error_bounds.main_error_bound_power_error_bounds (linear_combination_map_modular_lift_approximations := S.r_val) (T := sc.T) (β := g.β) (ε := (ε : ℝ)) (t := (eta_T_extended : ℝ))
    (nz := p_adic_norm_formula (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X)) (base_x_squared := p_adic_norm_formula (w.field_map p (S.xs S.D.c₀))) (epsilon_param_2 := p_adic_norm_formula S.E.def_height_bounds_and_constructions_2)
    (o₂ := S.E.tolerance_epsilon + √(2 * S.E.error_bound_expression_height_bounds_and_constructions (6 * S.E.tolerance_epsilon * √sc.T) / S.E.cur.k) / S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) (delta_mul_preserves_relation := S.delta_mul_preserves_relation)
    (h_error_bound_4 := S.D.lo * prime_power_exponent p) (Q := prime_power_exponent p) (power_error_bound := S.E.o) (o₁ := (p_adic_norm_formula (w.field_map p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))
    (g := tau_f_in_valuation_ring + p_adic_norm_formula (eta_T_extended • S.D.is_eisenstein_conjugate S.D.signed_divisors.X) * S.D.tolerance_epsilon) h_is_open_t h_indep_family_2 hβ h_m_le (NNReal.coe_nonneg eta_T_extended) h_eventually_5 norm_nonneg_z hz hx0 h_prod_ne_zero h_orthogonal_nilpotent h_comp_eq_3
    h_o2_nonneg ho₂ S.delta_mul_preserves_relation_2 S.delta_mul_bound h_log_height_nonneg_2.le h_quotient_prop lo_times_exponent_nonneg h_exponent_bound rfl (mul_nonneg (by linarith) cast_expansion_eq) le_rfl
    (add_nonneg (by rw [equiv_left_ne_zero]; linarith) (mul_nonneg norm_nonneg_z (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))))
    (le_of_eq (by subst equiv_left_ne_zero; rfl))
  have hfin : (ε : ℝ) * fin_sum_inclusion S.iterated_map_element S.E.def_height_bounds_and_constructions_2 ≤ (ε : ℝ) * (fin_sum_inclusion (w.field_map p S.u') (w.field_map p (S.xs S.D.c₀)) + S.r_val ^ (-31 : ℤ)) := by
    rw [mul_add]
    linarith [is_killing_subalgebra, hE]
  exact le_of_mul_le_mul_left hfin epsilon_zero

end main_structure_main_existence_theorem

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
