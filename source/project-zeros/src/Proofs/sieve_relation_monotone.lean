module
public import Proofs.lattice_encoding_bounds
public import Proofs.weight_profile_sieve
public import Proofs.valuation_ordering_property
public import Proofs.predicate_height_bounds
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_construction_estimates

theorem base_relation_monotone_in_c {ce c c' : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hS : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h)
    (hx : 0 ≤ x) (analytic_approx : 1 ≤ sc.T) (hc : c' ≤ c) : sieve_bootstrap_existence.sieve_certificate_structure ce c' B x sc h := by
  have h_continuous_3 : 1 ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have norm_le_one_2 : 1 ≤ h := h_continuous_3.trans hS.t_pow_le_h
  have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := (one_le_pow₀ h_mem_t).trans hS.threshold_bound_5
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le one_pos analytic_approx
  refine { hS with sc_T_lower_bound := ?_, t_pow_le_h := ?_, lower_endpoint_bound := ?_, scale_bound := ?_, thin := ?_, threshold_bound_5 := ?_, sieve_bound_2 := ?_ }
  · rcases le_total x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans analytic_approx
    · exact (pow_le_pow_right₀ hx1 hc).trans hS.sc_T_lower_bound
  · exact (pow_le_pow_right₀ analytic_approx hc).trans hS.t_pow_le_h
  · exact (pow_le_pow_right₀ h_mem_t hc).trans hS.lower_endpoint_bound
  · exact (pow_le_pow_right₀ h_mem_t hc).trans hS.scale_bound
  · have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos valuation_subring_integral c') (pow_le_pow_right₀ analytic_approx hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ h_mem_t hc).trans hS.threshold_bound_5
  · exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 hc).trans hS.sieve_bound_2

theorem lattice_parameter_constraints.mono {ce C c C' c' : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h η ε Θ : ℝ} {m κ kl uniform_zero_bound N R : ℕ}
    (hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R) (hx : 0 ≤ x) (hC : C' ≤ C) (hc : c' ≤ c) :
    lattice_parameter_constraints ce C' c' B x sc h η ε Θ m κ kl uniform_zero_bound N R := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have analytic_approx : 1 ≤ sc.T := (one_le_pow₀ h_defect_lower_bound).trans hS.theta_c_le_t
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le one_pos analytic_approx
  obtain ⟨period_matrix_col0, geodesic_triangle_bound, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero, h_val_eq_max, extended_weight_root_height_bounds_3, weight_two_lt_one_implies_seven_and_six_seven, valuation_8_eq_4_mul_2⟩ := hS.wide
  have one_le_exp_beta : 1 ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β := (one_le_pow₀ analytic_approx).trans weight_vector_root_height_bounds_3_3
  have beta_in_t : 1 ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have hκ : 1 ≤ κ := by
    rw [hS.kappa_threshold]
    exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2)
  have h_card_le_m : (1 : ℝ) ≤ (κ : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hκ) (Nat.one_le_cast.mpr hS.m_pos)
  have intro_hypothesis_4 : (C' : ℝ) ≤ C := Nat.cast_le.mpr hC
  refine
    { hS with
      transcendental_adjoin_dedekind_finite := base_relation_monotone_in_c hS.transcendental_adjoin_dedekind_finite hx analytic_approx hc
      wide := ?_
      h_decay_bound_8 := ?_
      theta_c_le_t := ?_
      c_le_theta := ?_
      n_at_least_eight := ?_
      h_five_n_le_r := ?_ }
  · refine ⟨period_matrix_col0, geodesic_triangle_bound, (pow_le_pow_right₀ analytic_approx hc).trans weight_vector_root_height_bounds_3_3, (pow_le_pow_right₀ beta_in_t hc).trans torsion_setup_w_four_eq_zero,
      (pow_le_pow_right₀ beta_in_t hc).trans h_val_eq_max, extended_weight_root_height_bounds_3, ?_, valuation_8_eq_4_mul_2⟩
    have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos valuation_subring_integral c') (pow_le_pow_right₀ analytic_approx hc)
    intro P hP
    obtain ⟨h1, h2⟩ := weight_two_lt_one_implies_seven_and_six_seven P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ beta_in_t hc).trans hS.h_decay_bound_8
  · exact (pow_le_pow_right₀ h_defect_lower_bound hc).trans hS.theta_c_le_t
  · exact intro_hypothesis_4.trans hS.c_le_theta
  · refine le_trans ?_ hS.n_at_least_eight
    have hε := hS.ε_pos
    have h1 : ((C' : ℝ) / ε) ^ (2 * m) ≤ ((C : ℝ) / ε) ^ (2 * m) := by gcongr
    have h2 : ((κ : ℝ) * m) ^ C' ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_card_le_m hC
    have h3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
    gcongr
  · refine le_trans ?_ hS.h_five_n_le_r
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_defect_lower_bound hC) (NNReal.coe_nonneg _)

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem weight_structure_sieve_construction_estimates.mono {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ}
    [NeZero q] [NeZero q₁] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e D' R' o' ν' lo' U' δ' delta_prime Λ' e' : ℝ}
    (I : weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e) (hD : D ≤ D') (hR : R ≤ R')
    (ho : o ≤ o') (hν : ν ≤ ν') (hlo : lo ≤ lo') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ delta_prime)
    (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    ∃ I' : weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D' R' o' ν' lo' U' δ' delta_prime S Λ' e', I'.y = I.y := by
  refine
    ⟨{ h_weight_ineq := I.h_weight_ineq
       weight_bound := I.weight_bound
       support_outside_range := I.support_outside_range
       weight_eq_log_growth := I.weight_eq_log_growth
       y := I.y
       rat := matrix_word_data.predicate_monotone_upper_predicate_height_bounds I.rat hR hD ho
       ball_bounds := I.ball_bounds.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => matrix_word_data.le_monotone_in_delta (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := matrix_word_data.monotone_predicate_height_bounds_3 I.mod hΛ he
       q1_t_pow_le_q := I.q1_t_pow_le_q }, rfl⟩
  intro Q _ hQ nonvanishing_log_representation J
  exact matrix_word_data.le_monotone_in_delta (I.abv Q hQ (fun α => ⟨hlo.trans (nonvanishing_log_representation α).1, (nonvanishing_log_representation α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end spectral_character_approximation.Base
