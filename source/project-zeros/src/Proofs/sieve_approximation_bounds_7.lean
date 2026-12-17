module

public import Proofs.exponential_interval_sieve
public import Proofs.filter_moment_lower_bound
public import Proofs.sieve_approximation_estimate
public import Proofs.sieve_auxiliary_monotone
public import Proofs.approximation_distance_bound_10
public import Proofs.distance_entropy_bounds
public import Proofs.cone_family_independence
public import Proofs.cone_divergence_independence
import Proofs.convolution_measurable_entropy
import Proofs.probabilistic_independence_core
import Proofs.convex_cone_partial_sums
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_sum_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.Filter.approximation_distance_bounds

theorem level4_le_level3_times8 {sc : sieve_parameter_context} (hT : (100 : ℝ) ^ 100 ≤ sc.T) : 8 * zmod_equidistribution_main.sieve_decay_power sc 3 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h3 : zmod_equidistribution_main.sieve_decay_power sc 3 = zmod_equidistribution_main.sieve_decay_power sc 4 ^ 3 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_mul_natCast valuation_subring_integral.le]
    norm_num
  have h4 : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ 1 / 3 := by
    have h1 : ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) ≤ sc.T ^ ((1 : ℝ) / 81) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (3 : ℝ) ≤ ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ≤ 100 := by norm_num
        _ = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : -((1 / 3 : ℝ) ^ 4) = -((1 : ℝ) / 81) := by norm_num
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [e, Real.rpow_neg valuation_subring_integral.le]
    calc (sc.T ^ ((1 : ℝ) / 81))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 1 / 3 := by norm_num
  have h0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := sc9_nonneg sc 4
  rw [h3]
  nlinarith [mul_nonneg h0 h0]

theorem le_inv_T_pow4 (s : sieve_parameter_context) (ht : zmod_equidistribution_main.sieve_condition s) : s.τ ≤ s.T⁻¹ ^ 80 := by
  have t_positive : 0 < s.T := by linarith [s.sc_T_lower_bound]
  have one_le_st : 1 ≤ s.T := by linarith [s.sc_T_lower_bound]
  have h_pow_le_pow_48 : s.T ^ (-20 : ℝ) = (s.T ^ 20)⁻¹ := by rw [Real.rpow_neg t_positive.le]; norm_cast
  have he : s.e ≤ (s.T ^ 20)⁻¹ := h_pow_le_pow_48 ▸ ht.2.2
  have hq : s.e / s.T ≤ s.T⁻¹ ^ 21 := by
    calc s.e / s.T = s.e * s.T⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s.T ^ 20)⁻¹ * s.T⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.2 t_positive.le)
      _ = s.T⁻¹ ^ 21 := by rw [← inv_pow]; ring
  have sigma_zero_result : 0 ≤ s.T⁻¹ := inv_nonneg.2 t_positive.le
  have h_diag_product : s.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_st
  calc s.τ ≤ (s.e / s.T) ^ 4 := s.tau_le_bound_2
    _ ≤ (s.T⁻¹ ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg s.chain_edge_lengths_positive.le t_positive.le) hq 4
    _ = s.T⁻¹ ^ 84 := by rw [← pow_mul]
    _ ≤ s.T⁻¹ ^ 80 := pow_le_pow_of_le_one sigma_zero_result h_diag_product (by norm_num)

theorem main_approximation_theorem_filter_sum_approximation (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : sieve_parameter_context, filter_condition_structure c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q', uniform_random_variable B →
      sc.ω.weight_exception_sum_bound (1 / 4) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : product_finite_type → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        valid_modular_assignment sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.field_map P ((sieve_construction (κ := κ) ϖ R' K).Y B))
          ((w.core P).core_morphism_map (ϖ⁻¹ • entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * ϖ * m)
            (filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) (filter_union_over_range g i₀ kl uniform_zero_bound) Z))) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  obtain ⟨cover_data_lift_frame_transfer, ch, h_approx_cond_14⟩ := spectral_character_approximation.Filter.main_approximation_estimate_sieve_constructions
  obtain ⟨analytic_stratification_jets, cr, hrc⟩ := main_approximation_bound_approximation_distance_bounds_2_3 hH
  obtain ⟨cs, theta_series_eq⟩ := main_approximation_bound_approximation_distance_bounds_2_2
  refine ⟨analytic_stratification_jets, ch + cr + cs + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS R' hR1 valuation_compat sc' h_k_exists_2 hω hT hG hn Q' _ max_reverse_upper_2 nonvanishing_log_representation K B hB
  subst hn
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have theta_power_bound_4 : ∀ c', c' ≤ ch + cr + cs + 100 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_defect_lower_bound h).trans hS.theta_power_le_threshold
  have beta_in_t : sc.T ^ (ch + cr + cs + 100) ≤ g.β := hE.beta_T_bounds.2.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := hE.beta_times_T_lower_bound
  have h_m_le_theta : ((sc'.n : ℕ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.m_le_r).trans hS.r_le
  have hmn : sc'.n ≤ sc.n := hS.m_le_r.trans hS.r_le_n
  have h_cc_nonzero := g.h_eta_pos_4
  have corollary_Q := g.beta_pos_x
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have exp_le_bound : Real.exp (i₀ * g.η) ≤ sc.T := by
    have hK : (i₀ : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right i₀ uniform_zero_bound).trans hS.h_i0_plus_w_le_k) h_cc_nonzero.le
    exact (Real.exp_le_exp.mpr hK).trans hE.beta_T_bounds.2.2.1
  have h_open_condition : sc.T ≤ ϖ := by
    rw [hS.approx_weight_eq]
    have h2 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ analytic_approx (by omega)).trans beta_in_t
    have h3 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right corollary_Q.le h_poly_ineq_6
    nlinarith
  have le_bound_x : (ϖ : ℝ) ≤ g.β * sc.T := by
    rw [hS.approx_weight_eq]
    have := mul_le_mul_of_nonneg_left exp_le_bound corollary_Q.le
    nlinarith
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have varpi_ne_zero : ϖ ≠ 0 := fun h => by rw [h] at h_varpi_ne_zero; simp at h_varpi_ne_zero
  have h_component_weight_2 := h_approx_cond_14 w sc' g (h_k_exists_2.mono (by omega)) Θ h_theta_ge_100 (by rw [hT]; exact theta_power_bound_4 ch (by omega)) κ sc'.n
    hS.m_ge_one h_m_le_theta hS.kappa_le_theta_3 ϖ R' (by rw [hT]; exact h_open_condition) (by rw [hT]; exact le_bound_x) (by rw [hG]; exact hR1)
    (by rw [hG]; exact valuation_compat) Q' (by rw [hT]; exact max_reverse_upper_2.mono (pow_le_pow_right₀ h_product_ge_one (by omega)))
    (by rw [hT]; exact nonvanishing_log_representation) _ K B hB
  have r_c_one_le_a := hrc w sc g (hE.mono (by omega)) ε Θ r κ sc'.n N ϖ i₀ kl uniform_zero_bound (hS.mono le_rfl (by omega))
    R' hR1 valuation_compat sc' (h_k_exists_2.mono (by omega)) hω hT hG rfl Q' (max_reverse_upper_2.mono (pow_le_pow_right₀ h_product_ge_one (by omega))) nonvanishing_log_representation K B hB
  rw [hω] at h_component_weight_2
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc' 3 = zmod_equidistribution_main.sieve_decay_power sc 3 := by unfold zmod_equidistribution_main.sieve_decay_power; rw [hT]
  have z_sub_x_ne_zero := level4_le_level3_times8 (le_trans (pow_le_pow_left₀ (by norm_num) h_theta_ge_100 100) (theta_power_bound_4 100 (by omega)))
  have hτ : sc.τ ≤ sc.T⁻¹ ^ 80 := le_inv_T_pow4 sc hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hτ' : sc'.τ ≤ sc.T⁻¹ ^ 80 := by rw [← hT]; exact le_inv_T_pow4 sc' h_k_exists_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hmeas : MeasurableSet (filter_union_over_range g i₀ kl uniform_zero_bound) := by unfold filter_union_over_range; exact measurableSet_Ioc
  have tau_inr_one : sc'.τ ≤ 1 := hτ'.trans (pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ analytic_approx))
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_component_weight_2 r_c_one_le_a) (by norm_num) ?_
  rintro P hP ⟨hPs, h_t_2⟩ h7 Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨-, h_diag⟩ := sc.scaled_component_has P hP
  have h_strict_witness : ((P : ℕ) : ℝ) ≤ sc'.Y := by
    have hw := sc'.scaled_component_has
    rw [hω] at hw
    exact (hw P hP).2
  have q_pos_3 : ∀ α : is_norm_on_R2 κ sc'.n, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : is_norm_on_R2 κ sc'.n, ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.τ / 10 * Q' α.2 := by
    intro α
    have hh := (K α.2).hat
    have : ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.Y ^ sc'.n := pow_le_pow_left₀ (by positivity) h_strict_witness _
    linarith
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := independent_mod_reduction (q := fun α : is_norm_on_R2 κ sc'.n => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc'.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc'.n ≤ Q' α.2 := by nlinarith [q_pos_3 α, sc'.tau_positive_2]
      exact_mod_cast h2)
  have span_eps_eq_span_h : valid_modular_assignment sc'.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨trunc_error_bound, fun α => (sorted_enumeration_tail α).trans ?_⟩
    rw [div_le_iff₀ (q_pos_3 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc'.tau_positive_2.le (q_pos_3 α).le
    linarith
  have h_transfer_witness : uniform_random_variable (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) :=
    independent_family_measure.indep_equiv_map span_eps_eq_span_h.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc'.n)))
  have h_mem_z : uniform_random_variable Z :=
    independent_family_measure.indep_equiv_map one_point_weighted_sum_probabilistic_independence_bounds.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have h_log_norm_bound : ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
    have h_last_bound_3 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
    have h_extra_bound_2 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_diag
    have hmn' : ((sc'.n : ℕ) : ℝ) ≤ (sc.n : ℝ) := by exact_mod_cast hmn
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by positivity
    calc ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmn' h_last_bound_3
      _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_extra_bound_2 quadratic_form_real_part_nonnegativity
      _ ≤ _ := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.2.1
  set exponent_sum := filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) (filter_union_over_range g i₀ kl uniform_zero_bound)
    (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) with hXE
  set shifted_pair_proper_2 := filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) (filter_union_over_range g i₀ kl uniform_zero_bound) Z with hXZ
  have h_bit_decode_eq : shifted_pair_proper_2 = filter_construction_sieve_constructions_3 (w.sys P h7) (5 * ϖ) (filter_union_over_range g i₀ kl uniform_zero_bound)
      (fun ω k i => residual_map (P : ℕ) sc'.n (Z ω k i)) :=
    reduction_invariance (w.sys P h7) hmn (5 * ϖ) hmeas h_mem_z
  have h_is_hermitian : valid_modular_assignment sc.τ (fun α ω => residual_map (P : ℕ) sc'.n (Z ω α.1 α.2)) (fun α o => ((B o α).val : ℤ)) :=
    reduction_preserves_property hmn one_point_weighted_sum_probabilistic_independence_bounds
  have h_sprime_prop := theta_series_eq w sc Θ h_theta_ge_100 (theta_power_bound_4 cs (by omega)) hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle κ sc'.n hS.m_ge_one h_m_le_theta hS.kappa_le_theta_3 P h7 h_log_norm_bound ϖ
    (by exact_mod_cast h_varpi_ne_zero) _ hmeas sc.τ sc'.τ hτ hτ' _ _ _ h_is_hermitian span_eps_eq_span_h
  have fixes_y : stabilizer_of_coloring (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) exponent_sum :=
    is_independent_approximation_distance_bounds_2 (w.sys P h7) (5 * ϖ) hmeas h_transfer_witness le_rfl
  have h_stabilizer_4 : stabilizer_of_coloring Z shifted_pair_proper_2 := is_independent_approximation_distance_bounds_2 (w.sys P h7) (5 * ϖ) hmeas h_mem_z hmn
  have h_stabilizer_bounds : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (ϖ⁻¹ • exponent_sum) := ((fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ fixes_y).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_transfer_witness.1
  have coloring_stab_prob : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (ϖ⁻¹ • shifted_pair_proper_2) := ((fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ h_stabilizer_4).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_mem_z.1
  have homogeneous_scaling_identity : ϖ⁻¹ • step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * ϖ * (sc'.n : ℝ≥0)) shifted_pair_proper_2 =
      step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • shifted_pair_proper_2) := by
    rw [← dense_filter_scalar_mul h_mem_z h_stabilizer_4]
    congr 1
    rw [mul_comm 5 ϖ, mul_assoc, ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ varpi_ne_zero, one_mul]
  have fiber_product_construction := main_identity_approximation_distance_bounds_2 (w.sys P h7) ϖ hmeas h_transfer_witness
  have moller_column_decomposition : dist (w.A.field_map P ((scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v).Y B)) ((w.core P).core_morphism_map (ϖ⁻¹ • exponent_sum)) ≤
      zmod_equidistribution_main.sieve_decay_power sc 3 := by
    rw [← h_sum_bound_3, hXE, ← fiber_product_construction]
    exact hPs h7 E span_eps_eq_span_h
  have hc1 := h_t_2 (ϖ⁻¹ • exponent_sum) h_stabilizer_bounds
  have norm_inv_two_complex_le_one : dist ((w.core P).core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • exponent_sum)))
      ((w.core P).core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • shifted_pair_proper_2))) ≤ dist (ϖ⁻¹ • exponent_sum) (ϖ⁻¹ • shifted_pair_proper_2) := by
    rw [(w.core P).core_map_is_isometry.dist_eq]
    exact flow_is_contraction h_stabilizer_bounds coloring_stab_prob _
  have hc3 : dist (ϖ⁻¹ • exponent_sum) (ϖ⁻¹ • shifted_pair_proper_2) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 / 2 := by
    rw [dist_comm, h_bit_decode_eq]
    exact h_sprime_prop
  rw [homogeneous_scaling_identity]
  have distance_triangle_ineq := dist_triangle (w.A.field_map P ((sieve_construction (κ := κ) ϖ R' K).Y B))
    ((w.core P).core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • exponent_sum)))
    ((w.core P).core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • shifted_pair_proper_2)))
  have h0 := sc9_nonneg sc 3
  linarith

end spectral_character_approximation.Filter.filter_sum_approximation
