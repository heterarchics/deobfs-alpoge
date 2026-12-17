module

public import Proofs.energy_estimate_sieve
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.admissible_parameters
public import Proofs.predicate_height_bounds
public import Proofs.distance_energy_bounds
public import Proofs.entropy_triple_inequality
public import Proofs.admissible_function_pseudometric_2
public import Proofs.energy_bound_decay
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

section Aux

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

theorem pow_two_val_bounds.power_of_two_val_bounds {e : root_continuity_and_factorization Pl h_pl_type σ} {q : σ → ℕ} (hq : ∀ α, ∃ j : ℕ, q α = 2 ^ j) (α : σ)
    (kernel_nonzero_2 : e.rescale_modulus 2 q α ≠ 0) :
    (∃ j : ℕ, e.rescale_modulus 2 q α = 2 ^ j) ∧ e.rescale_modulus 2 q α ≤ 2 * q α ∧ q α ≤ 2 * e.rescale_modulus 2 q α := by
  obtain ⟨j, hj⟩ := hq α
  unfold root_continuity_and_factorization.rescale_modulus at kernel_nonzero_2 ⊢
  rcases hs : e.symm α with ⟨π, i⟩ | x
  · simp only [hs] at kernel_nonzero_2 ⊢
    split_ifs at kernel_nonzero_2 ⊢ with hi
    · exact ⟨⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩, le_rfl, by omega⟩
    · rcases j with _ | j
      · simp [hj] at kernel_nonzero_2
      · refine ⟨⟨j, by rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]⟩, by omega, ?_⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact le_of_eq (mul_comm _ _)
  · simp only [hs] at kernel_nonzero_2 ⊢
    exact ⟨⟨j, hj⟩, by omega, by omega⟩

end Aux

def iterative_approximation_step_admissible_function_sieve (hS : additive_combinatorics_sieve.uniform_nonempty_property) : Prop :=
  ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A θ : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.rescale_modulus 2 q α)] {D R o ε S S₁ radius_val : ℝ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : hypotheses sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → 2 * h / lam ≤ θ → θ ≤ 1 / 8 →
    0 ≤ zc → (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) →
    (∀ α, Real.log (e.rescale_modulus 2 q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → radius_val ≤ (sc.T)⁻¹ → R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 70 * Real.log sc.T ≤ U) → lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ U → zc ≤ lo →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.rescale_modulus 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : approximation_data_admissible_function_sieve w sc h η (step_indicator_matrix A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ) (q'' : σ → ℕ) (_ : ∀ α, NeZero (q'' α)), weight_nonvanishing_condition_admissible_function_sieve 2 ν Hn wi ∧
        ∃ s' : approximation_data_admissible_function_sieve w sc h η (step_indicator_matrix (A - 2 * θ) f) (e.rescale_modulus 2 q)
            (D + energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
            (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 100 * radius_val + 30 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc),
          s'.y = push_product_fst_snd (A - 2 * θ) q'' (scale_tower θ (e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function s.y)) ∧
          ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (step_indicator_matrix A f)) s.y lo U δ →
            zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (step_indicator_matrix (A - 2 * θ) f)) s'.y lo
              (U - Real.log Hn - 50 * Real.log sc.T) (δ + 100 * o + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η)

theorem pair_loc_respects_loc (hS : additive_combinatorics_sieve.uniform_nonempty_property) : iterative_approximation_step_admissible_function_sieve hS := by
  obtain ⟨cS, hSt⟩ := main_construction_theorem_admissible_function_sieve hS
  obtain ⟨mod_Mprime_lift, h_zero_locus_line⟩ := existence_of_uniform_constant_c
  obtain ⟨mixed_convex_flow, h_intro_param_4⟩ := main_approximation_transfer
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + mod_Mprime_lift + mixed_convex_flow + 30 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ e f A θ q _ _ D R o ε S S₁ radius_val k ν Hn J ϖ lam t hH
    hE h_tendsto_2 hSup hθ theta_scaled_eq coeff_complex_height_bound hfl hqz h_extra_arg hz h_sigma_cond h_m_le_theta h_sqrt_le_theta_2 h_poly_eval_zero_2 h_fl_apply h_matrix_eq hδr h_main_bound_5 h_linarith_bound hD h_last_hyp_2 h_o_nonneg ho hε0 epsilon_minus_one_mem
    h_log_bound_8 hlo linarith_step hUT hG h_coord_result hσ h_cf_mul_theta h_pair_bounds h_fiber_data h_theta_pow_bound_5 s
  have imag_lower_bound : cS ≤ c := by omega
  have hT := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have eval_sum_result : (10 : ℝ) ≤ sc.T := (le_self_pow₀ (by norm_num) (by norm_num)).trans hT
  clear hT
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have l_pos : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hL2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have spec_map_comp_eq : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) l_pos
  have h_defect_lower_bound : 1 ≤ Θ := hz.trans h_sqrt_le_theta_2
  have support_bound_2 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast imag_lower_bound) l_pos
  have hn_ge_one : (1 : ℝ) ≤ Hn := by
    have hk : 0 < k := by have := hH.cur_k_pow_60_le_T; omega
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, hk⟩
    have h_coeff_eq_5 : (1 : ℝ) ≤ (ν ⟨0, hk⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h_log_nonneg : 0 ≤ Real.log Hn := Real.log_nonneg hn_ge_one
  have hS1 : (1 : ℝ) ≤ S := by linarith [h_matrix_eq.s_lower_bound_2]
  have one_le_s1 : (1 : ℝ) ≤ S₁ := by linarith [h_matrix_eq.h_height_lower_bound_2]
  have h_large_prime : 0 ≤ Real.log S := Real.log_nonneg hS1
  have log_s1_nonneg_2 : 0 ≤ Real.log S₁ := Real.log_nonneg one_le_s1
  have main_implication : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_large_prime
  have hsq : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) log_s1_nonneg_2
  have h_delta_nonneg_3 : 0 ≤ radius_val := (one_div_pos.mpr (by linarith)).le.trans h_matrix_eq.delta_lower_bound
  have div_le_div_2 : 10 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (NNReal.coe_nonneg t)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := le_trans (NNReal.coe_nonneg t) hH.neighborhood_ordering_transitivity
  have h_lam_nonneg : 0 ≤ lam := by linarith [hH.group_order_times_T_power_bound]
  have hlc : energy_estimate_expression sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t ≤ energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t :=
    mono_in_c_admissible_function_sieve_3 imag_lower_bound h_defect_lower_bound h_lam_nonneg hε0 hH.weight_nonneg_x height_bound_with_discriminant_height_and_lattice_definitions
  have h_third_3 : Θ ^ cS ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound imag_lower_bound
  have h_log_bound_35 : (mod_Mprime_lift : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show mod_Mprime_lift ≤ c by omega)) l_pos
  have real_log_sc_t_bound : (mixed_convex_flow : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show mixed_convex_flow ≤ c by omega)) l_pos
  have h_mul_le_mul_11 : Θ ^ cS * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤
      Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
    mul_le_mul_of_nonneg_right h_third_3
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hH.h_eta_pos_4.le _)) (Real.sqrt_nonneg _))
  have hab := o_one_lower_bound_admissible_function_sieve hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle hδr
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have semiconj_map_pos_2 : ∀ α, (0 : ℝ) < e.rescale_modulus 2 q α := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.rescale_modulus 2 q α))
  have hqa : ∀ α, Real.log (e.rescale_modulus 2 q α) ≤ Real.log (q α) + Real.log 2 ∧
      Real.log (q α) ≤ Real.log (e.rescale_modulus 2 q α) + Real.log 2 := by
    intro α
    obtain ⟨-, h1, h2⟩ := pow_two_val_bounds.power_of_two_val_bounds hH.pow_two_is_primrec α (NeZero.ne (e.rescale_modulus 2 q α))
    have h_coeff_eq_5 : ((e.rescale_modulus 2 q α : ℕ) : ℝ) ≤ 2 * q α := by exact_mod_cast h1
    have h2' : ((q α : ℕ) : ℝ) ≤ 2 * e.rescale_modulus 2 q α := by exact_mod_cast h2
    have a1 := Real.log_le_log (semiconj_map_pos_2 α) h_coeff_eq_5
    have a2 := Real.log_le_log (pos_power_term α) h2'
    rw [Real.log_mul (by norm_num) (pos_power_term α).ne'] at a1
    rw [Real.log_mul (by norm_num) (semiconj_map_pos_2 α).ne'] at a2
    constructor <;> linarith
  have h_product_bound_2 : ∀ n : ℕ, n + 20 ≤ c → ∀ α, ∃ d : ℕ, d ∣ e.rescale_modulus 2 q α ∧ NeZero d ∧
      (d : ℝ) * sc.T ^ n ≤ e.rescale_modulus 2 q α ∧ (e.rescale_modulus 2 q α : ℝ) ≤ 2 * sc.T ^ n * d ∧ zc ≤ Real.log d := by
    intro n hn α
    have hnc : ((n : ℝ) + 20) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) l_pos
    have h5 : 0 ≤ ((m : ℝ) + 1) * Real.log 5 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hY : (1 : ℝ) ≤ sc.T ^ n := one_le_pow₀ analytic_approx
    have trace_zero_x : sc.T ^ n ≤ (e.rescale_modulus 2 q α : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos h_t_pos_2 n) (semiconj_map_pos_2 α), Real.log_pow]
      linarith [(h_pair_bounds α).2]
    obtain ⟨p2, -, -⟩ := pow_two_val_bounds.power_of_two_val_bounds hH.pow_two_is_primrec α (NeZero.ne (e.rescale_modulus 2 q α))
    obtain ⟨d, hd, ⟨i, hi⟩, h1, h2⟩ := dyadic_divisor_approximation p2 hY trace_zero_x
    have finrank_pos_2 : (0 : ℝ) < d := by rw [hi]; positivity
    refine ⟨d, hd, ⟨by rw [hi]; positivity⟩, by rw [mul_comm]; exact h1, h2, ?_⟩
    have a := Real.log_le_log (semiconj_map_pos_2 α) h2
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_t_pos_2 n)).ne' finrank_pos_2.ne',
      Real.log_mul two_ne_zero (pow_pos h_t_pos_2 n).ne', Real.log_pow] at a
    linarith [(hqa α).2, hfl α]
  choose ev_negation_identity decay_bound_2 h_negation_ne_zero decay_term_bound decay_bounds h_decay_bound_4 using h_product_bound_2 mod_Mprime_lift (by omega)
  choose pm_identity h_q2_nat_degree h_q2_ne_zero h_pm_identity_bound h_choose_11 choose_result_5 using h_product_bound_2 4 (by omega)
  have h_p_adic_mono : filter_condition_structure cS Θ sc h η (Fintype.card σ) := filter_condition_structure.mono imag_lower_bound hE
  have h_pow_le_t : sc.T ^ cS ≤ (t : ℝ) := (pow_le_pow_right₀ analytic_approx imag_lower_bound).trans h_tendsto_2
  have h_log_lower_bound_6 : ∀ α, zc + (cS : ℝ) * Real.log sc.T + Real.log 2 ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have h_bound_125 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 := by linarith
  have h_energy_bound : D + energy_estimate_expression sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤
      S / 10 ^ 10 := by linarith
  have h_sum_bound_27 : lo + 60 * Real.log sc.T + Real.log Hn ≤ U := by linarith
  have log_sum_le_u : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U := fun α => by linarith [h_log_bound_8 α]
  have bound_le_g5 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by linarith
  have h_theta_bound_7 : (k : ℝ) * Θ ^ cS * ϖ ≤ 1 := by
    have : (k : ℝ) * Θ ^ cS * ϖ ≤ (k : ℝ) * Θ ^ c * ϖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_third_3 (by positivity)) hH.weight_nonneg_x
    linarith
  have log_bound_7 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (e.rescale_modulus 2 q α) :=
    fun α => ⟨by linarith [(h_pair_bounds α).1], by linarith [(h_pair_bounds α).2]⟩
  have log_upper_bound_4 : ∀ α, 20 * Θ + cS * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [h_theta_pow_bound_5 α]
  obtain ⟨wi, R', h_bound_65, -, -, s₁, hy1, hA1⟩ := hSt hH h_p_adic_mono h_pow_le_t hSup h_log_lower_bound_6 h_extra_arg hqz hz h_sigma_cond h_m_le_theta h_sqrt_le_theta_2 h_poly_eval_zero_2
    h_fl_apply h_matrix_eq hδr h_bound_125 h_linarith_bound hD h_energy_bound h_o_nonneg ho hε0 epsilon_minus_one_mem log_sum_le_u h_sum_bound_27 hUT bound_le_g5 h_coord_result hσ h_theta_bound_7 log_bound_7 h_fiber_data log_upper_bound_4 s
  have hUle : U - Real.log Hn - 20 * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T := by
    linarith
  obtain ⟨s₂, hy2, hA2⟩ := h_zero_locus_line (U := U - Real.log Hn - 20 * Real.log sc.T) (P := construct_energy_bound e h η lam A f)
    θ ev_negation_identity hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle (filter_condition_structure.mono (by omega) hE).linear_log_cubic_bound (zeta_root_condition.mono hUle hSup) (constructed_energy_bound_satisfies_parameter_constraints hH)
    (fun α => by linarith [(hqa α).2, hfl α]) h_extra_arg hz h_sigma_cond h_matrix_eq (by linarith) h_linarith_bound (by linarith)
    (fun α => by linarith [(hqa α).1, h_log_bound_8 α]) (by linarith) linarith_step (by linarith)
    (by have z_sub_x_ne_zero : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast theta_scaled_eq
        exact_mod_cast (show (θ : ℝ) ≤ 1      by linarith))
    (fun α => ⟨decay_bound_2 α, decay_term_bound α, h_decay_bound_4 α⟩) hσ coeff_complex_height_bound s₁
  have h_twenty_over_r_lt_a : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.bound_A_jR_ge_R
  have h_theta_eq : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast theta_scaled_eq
  have h_fderiv2_bound_2 : 2 * θ ≤ A := by
    have radius_bound_2 : ((2 * θ : ℝ≥0) : ℝ) ≤ (A : ℝ) := by push_cast; linarith
    exact_mod_cast radius_bound_2
  have t_inv_span_singleton : (sc.T)⁻¹ ≤ 1 / 4 := by
    calc (sc.T)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have h_inverse_bound_6 : (sc.T)⁻¹ ≤ ((A - 2 * θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub h_fderiv2_bound_2]; push_cast; linarith
  have tsub_bound : A - 2 * θ ≤ 1 := tsub_le_self.trans hH.ack_bound_by_iterate_bounded_complex_field_properties
  have t_pow_four_le_ten : ∀ α, (2 * sc.T ^ 4 * pm_identity α : ℝ) ≤ 2 * sc.T ^ 10 * pm_identity α := fun α =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num))
      (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨s₃, h_recursion_snd, coeff_map_2⟩ := h_intro_param_4 (U := U - Real.log Hn - 20 * Real.log sc.T - 10 * Real.log sc.T)
    (P := subtract_threshold_admissible_function_sieve θ (construct_energy_bound e h η lam A f)) (A - 2 * θ) pm_identity
    hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle (filter_condition_structure.mono (by omega) hE).linear_log_cubic_bound (zeta_root_condition.mono (by linarith) hSup)
    (fun α => preserves_admissible_function_sieve θ (constructed_energy_bound_satisfies_parameter_constraints hH) α)
    (fun α => by linarith [(hqa α).2, hfl α]) h_extra_arg hz h_sigma_cond h_matrix_eq (by linarith) h_linarith_bound (by linarith)
    (fun α => by linarith [(hqa α).1, h_log_bound_8 α]) (by linarith) linarith_step (by linarith)
    h_inverse_bound_6 tsub_bound h_q2_nat_degree (fun α => ⟨h_pm_identity_bound α, (h_choose_11 α).trans (t_pow_four_le_ten α)⟩) choose_result_5 hσ (by linarith) s₂
  have h_card_two := cap_threshold_counting_function_identity hH hθ h_fderiv2_bound_2
  obtain ⟨s₄, h_y_in_ball⟩ := approximation_data_admissible_function_sieve.eq_subst_admissible_function_sieve h_card_two s₃
  obtain ⟨s₅, bounded_dependence_2⟩ := approximation_data_admissible_function_sieve.mono
    (D' := D + energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
    (R' := R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o' := o + 100 * radius_val + 30 / t)
    (ε' := ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)
    (by linarith) (by linarith) (by linarith) (by linarith) s₄
  refine ⟨wi, R', pm_identity, h_q2_ne_zero, h_bound_65, s₅, ?_, ?_⟩
  · rw [bounded_dependence_2, h_y_in_ball, h_recursion_snd, hy2, hy1]
  · intro δ hδ
    have a3 := coeff_map_2 _ (hA2 _ (hA1 δ hδ))
    rw [bounded_dependence_2, h_y_in_ball]
    generalize s₃.y = Y at a3 ⊢
    rw [h_card_two] at a3
    exact mono_in_U_delta (by linarith) (by linarith) a3

end spectral_character_approximation.canonical_submodule_pair
