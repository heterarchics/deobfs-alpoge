module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.complexity_bound_proof
public import Proofs.power_bound_existence
public import Proofs.sieve_construction_estimates
public import Proofs.partition_support_bounds
public import Proofs.step_matrix_transform
public import Proofs.predicate_monotonicity
public import Proofs.power_bound_estimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_approximation_bound_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

set_option maxHeartbeats 800000 in
theorem main_approximation_bound_main_approximation_bound_3 (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r M : ℕ) (g : ℤ → ℕ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η M → r + 1 ≤ M → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m (fun _ : Unit => g) → zmod_equidistribution_main.sieve_condition sc →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : w.field_sieve_data sc Q₁ ((grid_function_type.exists_J_prime_halved g).iterative_join h η))
      (J₀ : ∀ l : Fin (r + 1), w.field_sieve_data sc Q₀ ((piecewise_linear_weight_sieve_construction_estimates r g l).iterative_join h η)),
    ∀ R : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
      corner_distance_structure (normalization_structure.construct_from_J r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (r + 1) => (J₀ β.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Θ ^ (-A)) := by
  obtain ⟨int_valuation_result, term_dcreeo⟩ := normalization_structure.int_valuation hT hH
  refine ⟨int_valuation_result, fun ce hce A => ?_⟩
  obtain ⟨C, cF, hF⟩ := term_dcreeo ce hce ⌈A⌉₊
  obtain ⟨c', hD⟩ := sieve_construction_estimates.sieve_construction_main int_valuation_result (max cF C)
  refine ⟨c' + cF + C + 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r M g graded_ring_inst hSt hrM hr1 hrm hmn not_indep_x h_omega_tends_zero Q₁ Q₀ _ _ hQ h_log_eq h_y_eq_2 J J₀ R hR1 valuation_compat
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_omega_tends_zero.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have h_third_3 : Θ ^ c ≤ sc.T := hSt.pow_le
  have theta_pow_le_sc_t : Θ ^ c' ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_third_3
  have h_theta_pow_le_3 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_third_3
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans graded_ring_inst.t_pow_le_h
  have hh : 0 < h := by linarith
  have hη : 0 < η := hSt.coeff_at_shifted_index
  have eta_bound : η ≤ 1 / 50 := hSt.eta_le_s_neg_three.trans (by norm_num)
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hSt.h_threshold_8 graded_ring_inst.n_le_two_en)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have predicate_monotone_bounds := main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx (show c' ≤ c by omega) graded_ring_inst
  have log_bound_15 : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
  have hi₀ : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) < (C : ℝ) * Real.log Θ / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) log_bound_15) hη.le)
    have h2 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ (C : ℝ) * Real.log Θ + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have h3 : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have h4 := mul_le_mul_of_nonneg_right h3 log_bound_15
    have h5 : η ≤ 1 := by linarith [hSt.eta_le_s_neg_three]
    linarith
  obtain ⟨parameter_constraints_main, h_extra_27, h_beta_in_g⟩ := hD ce B x sc h η Θ hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊ predicate_monotone_bounds hce h_omega_tends_zero h_theta_ge_100 theta_pow_le_sc_t
    hSt.eta hi₀ rfl
  have one_le_exp_beta : (1 : ℝ) ≤ (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β := (one_le_pow₀ analytic_approx).trans h_extra_27.2.2.1
  have quot_bound : (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β ≤ h := by
    show h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      linarith))
  have h_product_ge_one : (1 : ℝ) ≤ (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T := by nlinarith
  have h_decay_bound : ((Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_product_ge_one (le_max_left cF C)).trans h_beta_in_g
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ one_le_ht).trans graded_ring_inst.threshold_bound_5
  have h_pow_le_17 : sc.G ^ cF ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans graded_ring_inst.sieve_bound_2
  have hrn : r ≤ sc.n := hrm.trans (by exact_mod_cast hmn)
  have r_le_theta : (r : ℝ) ≤ Θ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hrM
    push_cast at h1
    linarith [hSt.names]
  have h_log_decay_bound : Real.log ((Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ≤ Θ :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right quot_bound valuation_subring_integral.le)).trans hSt.hT
  have hϖ : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) = 2 / 5 * ((Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * Real.exp ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) * (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).η)) := by
    rw [Real.coe_toNNReal _ (by linarith)]
    show 2 / 5 * h = 2 / 5 * (h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) * Real.exp (((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η))
    rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have bilinear_form_neg_left : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≤ sc.n := fun i => (not_indep_x.1 () _).trans (by exact_mod_cast hmn)
  have h_flat_bound : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≠ 0 → i < (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).K ∧
      (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).pairing_map i ⊆ Set.Icc (3 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) (4 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) := by
    intro i hi
    rw [Real.coe_toNNReal _ (by linarith)]
    exact sieve_support_bounds.support_index_bounds hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ (not_indep_x.2 ()) i hi
  have composed_bound_ge_one : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) * sc.G ^ 2 ≤ R := by
    rw [Real.coe_toNNReal _ (by linarith)]
    exact hR1
  have h_cy_ne_zero : (C : ℝ) ≤ sc.Y := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) C
    have h2C : (1 + 1 : ℝ) ^ C ≤ Θ ^ C := pow_le_pow_left₀ (by norm_num) (by linarith) C
    have h3 : Θ ^ C ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    have h4 : sc.T ≤ h * sc.T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
    have h5 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ one_le_ht (by omega)
    have reduction_coordinate_height_dichotomy : (h * sc.T) ^ c ≤ sc.Y := graded_ring_inst.lower_endpoint_bound.trans sc.lo_bounded_by_Y
    linarith
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ one_le_ht).trans graded_ring_inst.lower_endpoint_bound).trans sc.lo_bounded_by_Y
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y := by linarith
  have cramer_rule_det : (C : ℝ) ^ r ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h_cy_ne_zero r).trans (pow_le_pow_right₀ h_r_bound_le_qy hrn)
  have h_decay_bound_10 : ((Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right quot_bound valuation_subring_integral.le) cF).trans
      (pow_le_pow_right₀ one_le_ht (by omega))
  have h_pow_le_pow_three : sc.Y ^ sc.n * sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h_r_bound_le_qy (by omega)
  have h_det_ne_zero : (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ Q₀ := by
    calc (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * (h * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right cramer_rule_det (pow_nonneg log_height_nonneg _)) h_decay_bound_10 (pow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg log_height_nonneg _) (pow_nonneg log_height_nonneg _))
      _ ≤ sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c := mul_le_mul_of_nonneg_right h_pow_le_pow_three (pow_nonneg (by linarith) _)
      _ ≤ Q₀ := h_y_eq_2
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = normalization_structure.weighted_indicator_sum_sieve_approximation_2 (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) →
      ∀ (a' : Fin (r + 1) → ℕ → ℝ → ℝ≥0), (∀ l, a' l = normalization_structure.scaled_weighted_indicator_sum (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l) →
      ∀ (J : w.field_sieve_data sc Q₁ a) (J₀ : ∀ l, w.field_sieve_data sc Q₀ (a' l)),
      corner_distance_structure (normalization_structure.construct_from_J r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (r + 1) => (J₀ β.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Θ ^ (-((⌈A⌉₊ : ℕ) : ℝ))) := by
    intro a ha a' ha' J J₀
    obtain rfl : a' = fun l : Fin (r + 1) => normalization_structure.scaled_weighted_indicator_sum (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l := funext ha'
    subst ha
    exact hF w sc (Base.make_decay_params h η hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) parameter_constraints_main (additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing h_extra_27 (le_max_left cF C)) h_decay_bound h_omega_tends_zero h_pow_le_17 graded_ring_inst.minimal_poly_degree_equals_height
      Θ r hr1 hrn r_le_theta h_theta_ge_100 h_theta_pow_le_3 hSt.param_b_n_k_product h_log_decay_bound (show η ≤ 1 / 10 by linarith [hSt.eta_le_s_neg_three]) _ ⌈(C : ℝ) * Real.log Θ / η⌉₊ le_rfl le_rfl
      hϖ (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) bilinear_form_neg_left h_flat_bound R composed_bound_ge_one valuation_compat Q₁ Q₀ hQ h_log_eq h_det_ne_zero J J₀
  have log_bound_8 := key _ (by rw [Base.step_matrix_transform_identity, sieve_support_bounds.support_reindexing_shift hη ⌈(C : ℝ) * Real.log Θ / η⌉₊ (not_indep_x.2 ())]) _
    (fun l => (sieve_support_bounds.shifted_weight_equality hh hη eta_bound ⌈(C : ℝ) * Real.log Θ / η⌉₊ (not_indep_x.2 ()) r l).symm) J J₀
  intro X hX
  refine (log_bound_8 X hX).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (neg_le_neg (Nat.le_ceil A))

end spectral_character_approximation.sieve_construction_estimates.main_approximation_bound_2
