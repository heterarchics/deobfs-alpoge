module

public import Proofs.zmod_crt_lift
public import Proofs.zmod_shift_cardinality
public import Proofs.crt_push_filter
public import Proofs.analytic_crt_estimate
public import Proofs.lattice_distance_sieve
public import Proofs.independence_measure_action
public import Proofs.free_lattice_independence
public import Proofs.surjection_measure_transfer
public import Proofs.valuation_ordering_property
public import Proofs.equidistribution_height_bound
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_convexity_lemma (hH : uniform_nonempty_property) (hR : local_uniqueness_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : sieve_parameter_context) (g' : Parameters), 4 * pairwise_ord_bounded * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n → filter_condition_structure c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, modulus_growth_condition_sieve_constructions ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, pairwise_ord_bounded * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) →
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.pairing_map j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) →
    ∀ J : ∀ i, w.field_sieve_data sc' (2 ^ k i) (additive_combinatorics_sieve.Cone.truncate_at_j sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
    ∀ δ₀ : ℝ, Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) δ₀ →
      Le (fun (A : is_norm_on_R2 κ m → ZMod (2 ^ sc'.n)) (x : lifted_state 𝓔 N) =>
          fun α => A α + ((lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
        (approximation_data_field_sieve_construction.scaled_cycle (5 * m : ℝ≥0)) (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (δ₀ + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) := by
  obtain ⟨eval_to_pair_zmod, product_bound_theta_110, hTop⟩ := lattice_distance_bound_sieve_constructions hH hR
  refine ⟨eval_to_pair_zmod + 10, product_bound_theta_110 + 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N theta_nonvanishing ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq R hR1 valuation_compat sc' g' hn' h_k_exists_2 hω hT' hG hβ
    he1 e2_intertwining k max_reverse_upper_2 h_eps3_le_eps1_i h_k_le_d main_result_q_submodule_and_formal_series h_commutator_mem bound_second J δ₀ hle
  obtain ⟨⟨-, -⟩, -, -, h_bound_122, -⟩ := h_k_exists_2.beta_T_bounds
  obtain ⟨h_t_lower_bound, -, -⟩ := h_k_exists_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have h_sc_lower_bound : (100 : ℝ) ≤ sc'.T := sc'.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_sc_lower_bound
  have one_le_exp_beta : 1 ≤ g'.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have h_product_ge_one : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have sieve_card_bound : main_hypothesis_bundle_main_sieve_estimate product_bound_theta_110 sc' g' := main_hypothesis_bundle_main_sieve_estimate.mono (by omega) h_k_exists_2.beta_T_bounds
  have hrp : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have valuation_subring_integral : (0 : ℝ) ≤ sc'.T := le_trans (by norm_num) analytic_approx
  have h_rpow_nonneg_10 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
  have log_nonneg_24 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by
    rw [hT']; exact h_eps3_le_eps1_i i
  have htop : ∀ i, ∀ B : product_finite_type → ZMod (2 ^ k i), uniform_random_variable B →
      dist (preserves_truncation (fun o => ((B o).val : ZMod (2 ^ sc'.n)))
          ((J i).Y B ⊞₂ (sc'.T ^ 2).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (B o).val / 2 ^ sc'.n))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ((B o).val : ZMod (2 ^ sc'.n))) ^ 2 ≤ eval_to_pair_zmod * sc'.n / sc'.T := by
    intro i B hB
    have hY : sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (product_bound_theta_110 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := by
      have hmono : (g'.β * sc'.T) ^ (product_bound_theta_110 * (sc'.n + 1)) ≤ (g'.β * sc'.T) ^ ((product_bound_theta_110 + 3000) * (sc'.n + 1)) :=
        pow_le_pow_right₀ h_product_ge_one (Nat.mul_le_mul_right (sc'.n + 1) (by omega : product_bound_theta_110 ≤ product_bound_theta_110 + 3000))
      rcases le_total (sc'.Y ^ sc'.n) 0 with hy | hy
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)) (by positivity)
      · exact le_trans (mul_le_mul_of_nonneg_left hmono hy) (h_commutator_mem i)
    have exp_nilpotent_intertiner : (2 : ℝ) ^ k i ≤ Real.exp sc'.T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k i)]
      exact Real.exp_le_exp.2 (by linarith only [log_nonneg_24 i, hrp, h_rpow_nonneg_10])
    have h1 := hTop w sc' g' sieve_card_bound (by rw [hT']; exact he1) (by rw [hT']; exact e2_intertwining) (k i) (main_result_q_submodule_and_formal_series i) hY exp_nilpotent_intertiner
    rw [bound_second] at h1
    exact h1 (J i) B hB
  clear hTop
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have h_m_le_theta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have hν : (sc'.n : ℝ) * Real.log 2 ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    have h0 : (sc'.n : ℝ) ≤ k 0 := by exact_mod_cast main_result_q_submodule_and_formal_series 0
    calc (sc'.n : ℝ) * Real.log 2 ≤ k 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ k 0) := (Real.log_pow _ _).symm
      _ ≤ _ := log_nonneg_24 0
  have h_log_eq : ∀ α : is_norm_on_R2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    push_cast; exact log_nonneg_24 α.2
  have h_log_nonneg_7 : ∀ α : is_norm_on_R2 κ m, 0 ≤ Real.log ((2 ^ k α.2 : ℕ) : ℝ) := fun α =>
    Real.log_nonneg (by push_cast; exact one_le_pow₀ (by norm_num))
  obtain ⟨hσ, g_nonzero_tau, hτ1, hnum⟩ := crt_lift_and_zmod_family.analytic_estimate_main_crt_lift_and_zmod_family (T := sc'.T) (Θ := Θ) (θ := ((5 * m : ℝ≥0) : ℝ))
    (I := (Fintype.card (is_norm_on_R2 κ m) : ℝ)) (R := max pairwise_ord_bounded 0) (P := (2 : ℝ) ^ sc'.n)
    (S := ∑ α : is_norm_on_R2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ)) (ν := (sc'.n : ℝ)) (C := (eval_to_pair_zmod : ℝ))
    h_t_lower_bound hS.hundred_le_Theta
    (by rw [hT']; exact le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hS.theta_power_le_threshold)
    (by positivity) (by push_cast; linarith only [h_m_le_theta])
    (by positivity)
    (by
      rw [hcard]
      have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hS.kappa_le_theta_3 (by linarith only [h_m_le_theta]) (by positivity) (by linarith only [h_defect_lower_bound])
      nlinarith only [h1, h_defect_lower_bound])
    (le_max_right _ _)
    (by rcases le_total pairwise_ord_bounded 0 with h | h
        · rw [max_eq_right h]; simp
        · rw [max_eq_left h, hT']; exact hn')
    (by positivity)
    (Finset.sum_nonneg fun α _ => h_log_nonneg_7 α)
    (by
      calc ∑ α : is_norm_on_R2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ ∑ _α : is_norm_on_R2 κ m, sc'.T ^ (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun α _ => by linarith only [h_log_eq α, h_rpow_nonneg_10]
        _ = _ := by simp)
    (by positivity) hν (by positivity)
    (by have := hS.constant_poly_size_bound; push_cast at this; linarith only [this])
  have h1 := matrix_word_data.le_equiv_reindex hle (crt_lift_and_zmod_family.prod_equiv_pi_zmod (κ := κ) main_result_q_submodule_and_formal_series)
  have hM := matrix_word_data.pullback_predicate_height_bounds (matrix_word_data.equiv_is_valid (crt_lift_and_zmod_family.prod_equiv_pi_zmod (κ := κ) main_result_q_submodule_and_formal_series))
    (matrix_word_data.smul_preserves_property_predicate_height_bounds (5 * m : ℝ≥0) (zmod_equidistribution_main.product_equidistribution_bound (sc := sc') h_k_exists_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle (by rwa [hT'] at hσ ⊢)
      (Q := fun α : is_norm_on_R2 κ m => 2 ^ k α.2) (fun α => by linarith only [h_log_eq α, h_rpow_nonneg_10]) (fun α => J α.2) le_rfl))
  have h2 := matrix_word_data.le_approximate_action h1 (crt_lift_and_zmod_family.shift_by_error_bijective 𝓔 N) g_nonzero_tau hτ1
    (by
      first
      | exact crt_lift_and_zmod_family.product_filter_card_ineq (κ := κ) (N := N) main_result_q_submodule_and_formal_series (𝓔 := 𝓔) h_lifted_eval_bound
      | (convert crt_lift_and_zmod_family.product_filter_card_ineq (κ := κ) (N := N) main_result_q_submodule_and_formal_series (𝓔 := 𝓔) h_lifted_eval_bound using 4 <;> rfl)
      | (convert crt_lift_and_zmod_family.product_filter_card_ineq (κ := κ) (N := N) main_result_q_submodule_and_formal_series (𝓔 := 𝓔) h_lifted_eval_bound using 2 <;> simp)) hM
  have h3 := matrix_word_data.le_additivity h2 (matrix_word_data.surjection_transfer.le_invariant_measure_zero_error (w := w) (crt_lift_and_zmod_family.shift_by_error_bijective 𝓔 N)
    ((5 * m : ℝ≥0) * (sc'.T ^ 2).toNNReal) Prod.snd (fun _ _ => rfl))
  have h4 := matrix_word_data.le_fst_projection (fst_projection_fn := fun (A : is_norm_on_R2 κ m → ZMod (2 ^ sc'.n)) (x : lifted_state 𝓔 N) =>
      fun α => A α + ((lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
    (fun x => (Equiv.addRight fun α => ((lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n))).bijective)
    (fun _ _ => rfl) h3
  have h5 := matrix_word_data.le_approximate_triangle h4 (crt_lift_and_zmod_family.multilevel_crt_bound main_result_q_submodule_and_formal_series J (5 * m : ℝ≥0) htop)
  have hz : matrix_word_data.corner_distance_structure (matrix_word_data.add (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) matrix_word_data.zero_2) (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) 0 := by
    intro X hX
    simp [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, matrix_word_data.zero_2]
  have reduction_coordinate_height_dichotomy := matrix_word_data.le_approximate_triangle_y h5 hz
  refine matrix_word_data.le_monotone_in_delta reduction_coordinate_height_dichotomy ?_
  have house_pow_le_pow_house : Θ ^ 10 ≤ Θ ^ (eval_to_pair_zmod + 10) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have h_indep_family_2 : 0 ≤ sc.T ^ (-(1 / 81 : ℝ)) := Real.rpow_nonneg (by rw [← hT']; exact valuation_subring_integral) _
  rw [hT'] at hnum
  simp only [zmod_equidistribution_main.sieve_decay_power]
  rw [hT']
  linarith only [hnum, mul_le_mul_of_nonneg_right house_pow_le_pow_house h_indep_family_2]

end spectral_character_approximation.Filter
