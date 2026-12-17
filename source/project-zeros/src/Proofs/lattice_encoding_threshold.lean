module
public import Proofs.lattice_encoding_bounds
public import Proofs.geometric_grid_existence
public import Proofs.geometric_grid_partition
public import Proofs.sieve_weight_fiber_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.masked_matrix_log_threshold

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Base

theorem base_log_bound_implies_property {η : ℝ} {m i kl uniform_zero_bound : ℕ} (hη : 0 < η) (hm : 1 ≤ m) (h_coeff_integrality : Real.log 2 / η ≤ uniform_zero_bound) :
    (masked_matrix_lattice_encoding_matrix_bounds η m i).valid_encoding_structure_conditional_midpoint_protocol m (-(kl : ℤ)) uniform_zero_bound := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [masked_matrix_lattice_encoding_matrix_bounds, sieve_construction_estimates.linear_decay_profile]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h1 : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have h2 := div_le_div_of_nonneg_right (by linarith : (i : ℝ) + j ≤ i + j') hm0.le
      linarith
    · exact le_rfl
  · intro j k
    simp only [masked_matrix_lattice_encoding_matrix_bounds, sieve_construction_estimates.linear_decay_profile]
    split_ifs
    · rw [Real.toNNReal_le_one]
      have : 0 ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · intro j k hj
    simp only [masked_matrix_lattice_encoding_matrix_bounds, sieve_construction_estimates.linear_decay_profile]
    split_ifs
    · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hm0]
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ i := by positivity
      linarith
    · rfl
  · intro j k kernel_nonzero_2
    have hb : sieve_construction_estimates.exp_in_range_condition η k := by
      by_contra hb
      exact kernel_nonzero_2 (by simp [masked_matrix_lattice_encoding_matrix_bounds, hb])
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have transition_matrix_existence : (0 : ℤ) ≤ k := by
        by_contra hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      omega
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have reduction_coordinate_height_dichotomy : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have h7 : (k : ℝ) < ((uniform_zero_bound : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7

theorem existence_of_threshold_for_nonempty (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (C : ℕ) (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ),
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.field_sieve_data sc Q ((masked_matrix_lattice_encoding_matrix_bounds η m i).iterative_join h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨max (2 * cF) 1, fun c hc => ?_⟩
  intro C B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS Q _ hQ h3 h_log_eq i
  have two_cf_le_c : 2 * cF ≤ c := le_trans (le_max_left _ _) hc
  have hcF : cF ≤ c := by omega
  have graded_ring_inst := hS.transcendental_adjoin_dedekind_finite
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) graded_ring_inst.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := hS.hh
  have one_le_ht : 1 ≤ h * sc.T := by nlinarith
  have h_cc_nonzero : 0 < η := hS.hη
  have h_eta_le : η ≤ 1 / 50 := hS.eta_bound
  have h_r_bound_le_qy : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    have h1 := (sc.scaled_component_has P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ one_le_ht) graded_ring_inst.lower_endpoint_bound
    linarith [h1.1, h1.2]
  have h_approx_bound_21 : canonical_submodule_pair.geometric_grid_existence.geometric_grid_config height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero h_eta_le (-(kl : ℤ)) (uniform_zero_bound : ℤ) = hS.extract_lattice_config := by
    simp only [lattice_parameter_constraints.extract_lattice_config, make_decay_params, canonical_submodule_pair.geometric_grid_existence.geometric_grid_config]
    congr 1
    · push_cast
      ring_nf
    · first
        | omega
        | (rw [show ((uniform_zero_bound : ℤ) - -(kl : ℤ)) = ((kl + uniform_zero_bound : ℕ) : ℤ) by push_cast; ring]
           exact Int.toNat_natCast _)
  have quot_bound : hS.extract_lattice_config.β ≤ h := by
    simp only [lattice_parameter_constraints.extract_lattice_config, make_decay_params]
    have exists_compatible_beta : (0 : ℝ) ≤ kl * η := by positivity
    have : Real.exp (-(kl * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have beta_ne_zero : 0 < hS.extract_lattice_config.β := hS.extract_lattice_config.beta_pos_x
  have h_coeff_integrality : Real.log 2 / η ≤ uniform_zero_bound := by rw [hS.lattice_param_eq]; exact Nat.le_ceil _
  obtain ⟨hIs, hle, h_main_implication_2, -⟩ := canonical_submodule_pair.geometric_grid_existence.partition_grid_properties (masked_matrix_lattice_encoding_matrix_bounds η m i) (base_log_bound_implies_property h_cc_nonzero hS.m_pos h_coeff_integrality)
    height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero h_eta_le
  rw [h_approx_bound_21] at h_main_implication_2
  have aeval_gen_sqrt_eta : decreasing_truncated_sequence_prop sc.n ((masked_matrix_lattice_encoding_matrix_bounds η m i).iterative_join h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hS.m_leq_D_n hj)⟩
  have beta_in_t : 0 ≤ hS.extract_lattice_config.β * sc.T := by positivity
  have hB : (hS.extract_lattice_config.β * sc.T) ^ cF ≤ (h * sc.T) ^ cF :=
    pow_le_pow_left₀ beta_in_t (mul_le_mul_of_nonneg_right quot_bound (by linarith)) cF
  have hG : (hS.extract_lattice_config.β * sc.T) ^ cF ≤ sc.G := by
    rcases le_total (hS.extract_lattice_config.β * sc.T) 1 with padic_val_bound | h_prod_ge_one
    · exact le_trans (pow_le_one₀ beta_in_t padic_val_bound) (le_trans (one_le_pow₀ one_le_ht) graded_ring_inst.threshold_bound_5)
    · exact le_trans (pow_le_pow_right₀ h_prod_ge_one hcF) hS.h_decay_bound_8
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by linarith
  have h_strict_witness : 0 < sc.Y ^ sc.n := by positivity
  have hA : (sc.Y ^ sc.n) ^ 3 ≤ (Q : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_log_height_nonneg_2, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have etale_lifting_3 : ((hS.extract_lattice_config.β * sc.T) ^ cF) ^ 2 ≤ (Q : ℝ) := by
    calc ((hS.extract_lattice_config.β * sc.T) ^ cF) ^ 2 ≤ ((h * sc.T) ^ cF) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ = (h * sc.T) ^ (2 * cF) := by rw [← pow_mul, Nat.mul_comm cF 2]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht two_cf_le_c
      _ ≤ Q := hQ
  have h_y_eq_2 : sc.Y ^ sc.n * (hS.extract_lattice_config.β * sc.T) ^ cF ≤ Q := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) h_log_height_nonneg_2.le ?_
    calc (sc.Y ^ sc.n * (hS.extract_lattice_config.β * sc.T) ^ cF) ^ 6
        = ((sc.Y ^ sc.n) ^ 3) ^ 2 * (((hS.extract_lattice_config.β * sc.T) ^ cF) ^ 2) ^ 3 := by ring
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) (pow_le_pow_left₀ (by positivity) etale_lifting_3 3)
          (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 5 := by ring
      _ ≤ (Q : ℝ) ^ 6 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
  have h_log_abs_norm : Real.log Q ≤ sc.T := by
    refine le_trans h_log_eq ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc hS.extract_lattice_config (normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure.downward_closing hcF hS.wide) hG graded_ring_inst.minimal_poly_degree_equals_height hS.h_decay_bound_5 _ Q aeval_gen_sqrt_eta h_main_implication_2 hle
    h_y_eq_2 h_log_abs_norm

end spectral_character_approximation.Base.masked_matrix_log_threshold
