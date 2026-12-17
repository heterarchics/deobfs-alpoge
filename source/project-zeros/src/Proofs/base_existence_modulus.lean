module

public import Proofs.lattice_encoding_bounds
public import Proofs.coefficient_lattice_bounds
public import Proofs.weight_profile_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer
public import Proofs.zmod_equidistribution_projection
public import Proofs.independent_product_pairing
public import Proofs.sieved_vector_bounds
public import Proofs.ceiling_shift_cone
public import Proofs.geometric_grid_existence
public import Proofs.power_bound_estimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates.base_modulus_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem base_existence_large_modulus (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ),
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ W : ℕ, (W : ℝ) ≤ N →
    ∃ (Q : ℕ) (_ : NeZero Q), (W : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      ∀ α : is_norm_on_R2 κ m, Nonempty (w.field_sieve_data sc Q ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨max cF (3000 * (cF + 2)), fun C c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W h_size_component_2
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have h_pair_elim : 3000 * (cF + 2) ≤ c := le_trans (le_max_right _ _) hc
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_Theta
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have snd_2 : integral_section_main cF sc (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound) sc.T :=
    additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing hS.wide hcF
  have one_le_exp_beta : (1 : ℝ) ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β := (one_le_pow₀ analytic_approx).trans hS.wide.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T := by nlinarith
  have deriv_adjoin : ((make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T) ^ cF ≤ sc.G :=
    (pow_le_pow_right₀ h_product_ge_one hcF).trans hS.h_decay_bound_8
  have quot_bound : (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β ≤ h := by
    show h * Real.exp (-(kl * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) hS.hη.le)))
  have beta_in_t : (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T ≤ Real.exp Θ := by
    calc (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right quot_bound valuation_subring_integral.le
      _ = Real.exp (Real.log (h * sc.T)) := (Real.exp_log (mul_pos hS.hh valuation_subring_integral)).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.log_scale_bound
  have hY : |sc.Y| ^ sc.n ≤ Real.exp Θ := by
    rcases le_or_gt |sc.Y| 1 with hy | hy
    · exact (pow_le_one₀ (abs_nonneg _) hy).trans (Real.one_le_exp h_cast_nonneg_4)
    · have hy0 : 0 < |sc.Y| := by linarith
      calc |sc.Y| ^ sc.n = Real.exp (Real.log (|sc.Y| ^ sc.n)) := (Real.exp_log (pow_pos hy0 _)).symm
        _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow, Real.log_abs]
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.h_log_bound_83
  have hN : (N : ℝ) ≤ Real.exp Θ := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log (by exact_mod_cast h0)).symm
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.lattice_norm_exp_bound
  have norm_nonneg_z : 0 ≤ |sc.Y| ^ sc.n * ((make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T) ^ cF := by positivity
  have hzb : |sc.Y| ^ sc.n * ((make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T) ^ cF ≤
      Real.exp ((cF + 1) * Θ) := by
    calc |sc.Y| ^ sc.n * ((make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T) ^ cF
        ≤ Real.exp Θ * Real.exp Θ ^ cF :=
          mul_le_mul hY (pow_le_pow_left₀ (by linarith) beta_in_t cF) (by positivity) (by positivity)
      _ = Real.exp ((cF + 1) * Θ) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h_poly_coeff_nonneg : (0 : ℝ) < ((W : ℝ) + 1) * sc.T ^ 10 := by positivity
  have hA1 : (1 : ℝ) ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.one_le_cast.2 (Nat.ceil_pos.2 h_poly_coeff_nonneg)
  have valuation_bound : ((W : ℝ) + 1) * sc.T ^ 10 ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have h_single_le_sum : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 :=
    (Nat.ceil_lt_add_one h_poly_coeff_nonneg.le).le
  set z := |sc.Y| ^ sc.n * ((make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T) ^ cF with hz
  have hBc := Nat.ceil_lt_add_one norm_nonneg_z
  have h_weighted_sum_bound_3 := Nat.le_ceil z
  set Q : ℕ := ⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ * (⌈z⌉₊ + 1) with hQ
  have one_minus_eps_commutes_with_ad : (Q : ℝ) = (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) * ((⌈z⌉₊ : ℕ) + 1) := by rw [hQ]; push_cast; ring
  have hB1 : (1 : ℝ) ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg ⌈z⌉₊ : (0 : ℝ) ≤ _)]
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h0
    have : (Q : ℝ) = 0 := by exact_mod_cast h0
    rw [one_minus_eps_commutes_with_ad] at this
    nlinarith
  haveI : NeZero Q := ⟨h_log_height_nonneg_2⟩
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero h_log_height_nonneg_2
  have bounded_section_degree : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ Q := by
    rw [one_minus_eps_commutes_with_ad]; exact le_mul_of_one_le_right (by linarith) hB1
  have hQz : z ≤ Q := by
    rw [one_minus_eps_commutes_with_ad]
    calc z ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hA1
  have prime_le_pb : (Q : ℝ) ≤ 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have hW : (W : ℝ) + 1 ≤ N + 1 := by linarith
    have hA : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 3 * Real.exp Θ * sc.T ^ 10 := by
      have he1 := Real.one_le_exp h_cast_nonneg_4
      calc ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 := h_single_le_sum
        _ ≤ ((N : ℝ) + 2) * sc.T ^ 10 := by nlinarith
        _ ≤ 3 * Real.exp Θ * sc.T ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : ((⌈z⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * Real.exp ((cF + 1) * Θ) := by
      have he1 := Real.one_le_exp (mul_nonneg (by positivity : (0 : ℝ) ≤ cF + 1) h_cast_nonneg_4)
      linarith
    have e : Real.exp Θ * Real.exp ((cF + 1) * Θ) = Real.exp ((cF + 2 : ℕ) * Θ) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc (Q : ℝ) ≤ (3 * Real.exp Θ * sc.T ^ 10) * (3 * Real.exp ((cF + 1) * Θ)) := by
          rw [one_minus_eps_commutes_with_ad]; exact mul_le_mul hA hB (by linarith) (by positivity)
      _ = 9 * sc.T ^ 10 * (Real.exp Θ * Real.exp ((cF + 1) * Θ)) := by ring
      _ = 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by rw [e]
  have h_log_eq : Real.log Q ≤ 8 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
    have h_sub_ne_zero : Real.log 9 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
    calc Real.log Q ≤ Real.log (9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ)) := Real.log_le_log q_pos_3 prime_le_pb
      _ = Real.log 9 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]; push_cast; ring
      _ ≤ _ := by linarith
  set u := sc.T ^ (1 / 3000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg valuation_subring_integral.le _
  have theta_pow_le_u : Θ ^ (cF + 2) ≤ u := by
    have h0 : (0 : ℝ) ≤ Θ ^ (cF + 2) := by positivity
    rw [hu, show (1 / 3000 : ℝ) = (3000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral.le (by norm_num),
      show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hS.theta_c_le_t
  have hk : ((cF + 2 : ℕ) : ℝ) ≤ Θ ^ (cF + 2) := by
    have h2 : ((cF + 2 : ℕ) : ℝ) ≤ 2 ^ (cF + 2) := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith [hS.hundred_le_Theta]) _)
  have hensel_iteration_witness : Θ ≤ u := (le_self_pow₀ h_defect_lower_bound (by omega)).trans theta_pow_le_u
  have h_det_norm_lower_bound : (10 : ℝ) ^ 4 ≤ u := by
    have h1 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hS.hundred_le_Theta 2
    linarith [show (10 : ℝ) ^ 4 = 100 ^ 2 by norm_num]
  have h_log_abs_norm : Real.log sc.T ≤ 3000 * u := by
    have := Real.log_le_rpow_div valuation_subring_integral.le (by norm_num : (0 : ℝ) < 1 / 3000)
    rw [hu]; linarith [show sc.T ^ (1 / 3000 : ℝ) / (1 / 3000) = 3000 * sc.T ^ (1 / 3000 : ℝ) by ring]
  have hu3 : u ^ 3 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h_cf_mul_theta : ((cF + 2 : ℕ) : ℝ) * Θ ≤ u * u := mul_le_mul (hk.trans theta_pow_le_u) hensel_iteration_witness h_cast_nonneg_4 hu0
  have e1 : 10 ^ 4 * u ≤ u * u := mul_le_mul_of_nonneg_right h_det_norm_lower_bound hu0
  have e2 : 10 ^ 4 * (u * u) ≤ u ^ 3 := by
    rw [show u ^ 3 = u * (u * u) by ring]; exact mul_le_mul_of_nonneg_right h_det_norm_lower_bound (by positivity)
  have nonvanishing_log_representation : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [← hu3]; linarith
  have log_q_le_sc_t : Real.log Q ≤ sc.T := by
    refine nonvanishing_log_representation.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨Q, inferInstance, ?_, nonvanishing_log_representation, fun α => ?_⟩
  · calc (W : ℝ) * sc.T ^ 10 ≤ ((W : ℝ) + 1) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := valuation_bound.trans bounded_section_degree
  · obtain ⟨hon, hst, padic_val_bound, -⟩ := ceiling_shift_cone_bounds.cone_element_properties_ceiling_shift_cone_bounds hS.hh hS.hη hS.eta_bound hS.ε_pos hS.epsilon_upper_bound_one_over_hundred hS.m_pos hS.lattice_param_eq
      hS.perm_commutes_with_indexing α.2
    have h_root_exists_2 : sc.Y ^ sc.n * ((make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T) ^ cF ≤ Q := by
      refine le_trans ?_ hQz
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_abs_self _).trans (abs_pow sc.Y sc.n).le
    exact hF w sc _ snd_2 deriv_adjoin hS.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height hS.h_decay_bound_5 _ Q
      ⟨hst.1, hst.2.1, hst.2.2.1, fun k hk => hst.2.2.2 k (le_trans hS.m_leq_D_n hk)⟩ hon padic_val_bound h_root_exists_2 log_q_le_sc_t

end spectral_character_approximation.Base.iterative_approximation_estimates.base_modulus_existence
