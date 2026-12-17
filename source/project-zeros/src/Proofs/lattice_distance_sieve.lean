module
public import Proofs.zmod_tuple_bijections
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.gauss_sum_bounds
public import Proofs.cone_lower_bounds
public import Proofs.filter_decomposition_bound
public import Proofs.cone_indicator_measure
public import Proofs.zmod_gauss_sum_split

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem lattice_distance_bound_sieve_constructions (hH : uniform_nonempty_property) (hR : local_uniqueness_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    main_hypothesis_bundle_main_sieve_estimate c sc g → 2 * (1 - 3 / sc.T) ≤ Real.exp (g.K * g.η) →
    Real.exp (g.K * g.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : ℕ, sc.n ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ (2 : ℝ) ^ k →
      (2 : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.field_sieve_data sc (2 ^ k)
        (additive_combinatorics_sieve.Cone.truncate_at_j sc.n fun μ => ∑ i ∈ Finset.range g.K, (g.pairing_map i).indicator 1 μ))
      (B : product_finite_type → ZMod (2 ^ k)), uniform_random_variable B →
      dist (preserves_truncation (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (J.Y B ⊞₂ (sc.T ^ 2).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (B o).val / 2 ^ sc.n))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ C * sc.n / sc.T := by
  obtain ⟨cF, hF⟩ := additive_combinatorics_sieve.lift_fiber_construction hH hR
  refine ⟨400, max cF 6, ?_⟩
  intro w sc g sieve_card_bound h3 h1 k hk ideal_restriction_norm_bound bound_monotone_exponent J B hB
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have mono_estimate : main_hypothesis_bundle_main_sieve_estimate 6 sc g := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_right _ _) sieve_card_bound
  have h_param_estimates : main_hypothesis_bundle_main_sieve_estimate cF sc g := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) sieve_card_bound
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_approx_bound_15 : sc.e ≤ (sc.T ^ 6)⁻¹ := mono_estimate.1.1
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  let q₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have c_lt_two_pow : ((q₀ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  have h_beta_le_pow_six : sc.T ^ 6 ≤ g.β := mono_estimate.2.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := by
    have h_coeff_eq_5 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have log_height_nonneg : 0 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  have h_measurable_32 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k := by
    rw [c_lt_two_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t
      (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg log_height_nonneg _)) ideal_restriction_norm_bound
  have h_gamma_bound_3 := cone_indicator_truncation.trunc_eq_cone g sc.n
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = ((cone_indicator_truncation.constant_trunc_def g sc.n).trunc (cone_indicator_truncation.constant_trunc_def g sc.n).n).iterative_join →
      ∀ J' : w.field_sieve_data sc ((q₀ : ℕ) ^ k) a,
        inner_product_form (J'.Y B) (kernel_quotient_path_construction W fun o => (B o).val / (q₀ : ℕ) ^ sc.n) ≤ 1 / sc.T := by
    intro a ha J'
    subst ha
    exact hF w sc g h_param_estimates q₀ (by rw [c_lt_two_pow]; linarith) g.K (cone_indicator_truncation.constant_trunc_def g sc.n)
      (cone_indicator_truncation.trunc_length_le_n g sc.n) (by rw [c_lt_two_pow]; exact h1) k sc.n (cone_indicator_truncation.trunc_length_le_n g sc.n) hk
      h_measurable_32 (by rw [c_lt_two_pow]; exact bound_monotone_exponent) J' B hB
  have h_morphism_eval_4 : inner_product_form (J.Y B) (kernel_quotient_path_construction W fun o => (B o).val / 2 ^ sc.n) ≤ 1 / sc.T :=
    key (cone_indicator_truncation.cone_indicator_sum g sc.n) h_gamma_bound_3.symm J
  have hu := zmod_split_preservation.split_preserves_property hk hB
  have theta_in_nonunits := zmod_split_preservation.split_preserves_weight W hk B
  have hF0 := additive_combinatorics_sieve.zmod_truncation_sum_invariance W hk B
  have hρ : 0 < (sc.T ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have h_sum_bound_22 := filter_decomposition_distance.filter_distance_bound (W := W) hu (J.Y B) hρ
  rw [theta_in_nonunits, Real.coe_toNNReal _ (by positivity)] at h_sum_bound_22
  rw [hF0]
  refine h_sum_bound_22.trans ?_
  rw [← hF0]
  have hA := (indep_pair_iff_probabilistic_independence_bounds_3.1 hu).1
  have h_log_height_bound_2 : norm_from_origin (kernel_quotient_path_construction W fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 = sc.n * Real.log 2 := by
    rw [norm_sq_W_eq_H hA.1, hA.H, ZMod.card, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hg2 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J hB
  have hip := main_construction_data_additive_combinatorics_sieve.field_sieve_data.cone_value_approximation w J hB
  have e1 := cone_indicator_truncation.cone_measure_eq_K_eta g sc.n
  have e2 := cone_indicator_truncation.cone_volume_eq_K_eta g sc.n
  erw [e1] at hg2
  erw [e2] at hip
  set M := (g.K : ℝ) * g.η with hM
  have omega1_relation : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le
  have hypothesis_component : M ≤ Real.log 2 := by
    have h2 : Real.exp M ≤ 2 := le_trans h1 (by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith)
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) h2
  have h_last_obtain : Real.log 2 - 6 / sc.T ≤ M := by
    have hx0 : 0 < 1 - 3 / sc.T := by
      have : 3 / sc.T ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_sc_lower_bound
      linarith
    have hl := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_mul (by norm_num) hx0.ne'] at hl
    have hb := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (1 - 3 / sc.T)⁻¹ = sc.T / (sc.T - 3) := by
      field_simp
    have hq : sc.T / (sc.T - 3) - 1 ≤ 6 / sc.T := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) valuation_subring_integral]
      nlinarith
    rw [hinv] at hb
    linarith
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set u := 1 / sc.T with hu'
  have hu0 : 0 ≤ u := by positivity
  have hE : sc.e * sc.T ≤ u := by
    have valuation_power_ratio_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
    have reduction_coordinate_height_dichotomy : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_approx_bound_15 (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [hu', le_div_iff₀ valuation_subring_integral]
    nlinarith
  have norm_sq_eq_3 : u ≤ sc.n * u := le_mul_of_one_le_left hu0 hn1
  have from_membership : (sc.n : ℝ) * (Real.log 2 - M) ≤ sc.n * (6 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have cayley_continuity_witness : 6 / sc.T = 6 * u := by rw [hu']; ring
    linarith [h_last_obtain, cayley_continuity_witness]
  set g2 := norm_from_origin (J.Y B) ^ 2 with h_g2_def
  have h_g2_bound : g2 ≤ sc.n * M + 100 * (sc.e * sc.T) := by linarith [(abs_le.1 hg2).2]
  have abs_le_bound : sc.n * M - 100 * (sc.e * sc.T) ≤ inner_product_form (J.Y B) (kernel_quotient_path_construction W B) := by linarith [(abs_le.1 hip).1]
  have eventually_self : 0 ≤ g2 := by positivity
  have g2_le_sc_n_plus_one : g2 ≤ sc.n + 1 := by
    have : (sc.n : ℝ) * M ≤ sc.n := mul_le_of_le_one_right (by positivity) (hypothesis_component.trans h_log_two_nonneg)
    have : 100 * (sc.e * sc.T) ≤ 1 := by
      have : u ≤ 1 / 100 := by rw [hu']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_sc_lower_bound
      linarith
    linarith
  have log_height_division_bound : g2 / sc.T ^ 2 ≤ sc.n * u + u := by
    rw [show (sc.n : ℝ) * u + u = (sc.n + 1) / sc.T by rw [hu']; ring, div_le_div_iff₀ (by positivity) valuation_subring_integral]
    have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc g2 * sc.T ≤ (sc.n + 1) * sc.T := mul_le_mul_of_nonneg_right g2_le_sc_n_plus_one valuation_subring_integral.le
      _ ≤ (sc.n + 1) * sc.T ^ 2 := mul_le_mul_of_nonneg_left h_indep_family_2 (by positivity)
  rw [h_log_height_bound_2]
  have hgoal : ((400 : ℕ) : ℝ) * sc.n / sc.T = 400 * (sc.n * u) := by rw [hu']; push_cast; ring
  rw [hgoal]
  linarith [h_morphism_eval_4, log_height_division_bound, h_g2_bound, abs_le_bound, from_membership, hE, norm_sq_eq_3]

end spectral_character_approximation.Filter
