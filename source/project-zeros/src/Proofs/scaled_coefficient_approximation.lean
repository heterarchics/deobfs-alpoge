module

public import Proofs.p_adic_sieve_approximation
public import Proofs.extension_error_bounds
public import Proofs.cone_module_rational_approx

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem scaled_coefficient_properties {g : Parameters} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    (h_main_implication_2 : ∀ α, g.consistent_weighting (a α)) (imaginary_part_inequality : ∀ α m μ, a α m μ ≤ 1) {scaled_power_matrix h_lo_nonneg : ℝ} (h_key_result_3 : 0 ≤ scaled_power_matrix)
    (one_le_exp_beta : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < h_lo_nonneg) :
    (∀ α, decreasing_truncated_sequence_prop n ((scaled_power_matrix.toNNReal • a) α)) ∧ (∀ α m μ, ((scaled_power_matrix.toNNReal • a) α m μ : ℝ) ≤ scaled_power_matrix) ∧
      ∀ α m μ, (scaled_power_matrix.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg := by
  have hc : ((scaled_power_matrix.toNNReal : ℝ)) = scaled_power_matrix := Real.coe_toNNReal _ h_key_result_3
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ kernel_nonzero_2 => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ha α
    refine ⟨fun m => ?_, ⟨scaled_power_matrix.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show scaled_power_matrix.toNNReal * a α m μ = 0
      rw [house_zero_eq_zero_house_function_and_theta_polynomials m hm]
      simp
  · show ((scaled_power_matrix.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ scaled_power_matrix
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast imaginary_part_inequality α m μ
    rw [NNReal.coe_mul, hc]
    calc scaled_power_matrix * (a α m μ : ℝ) ≤ scaled_power_matrix * 1 := mul_le_mul_of_nonneg_left h1 h_key_result_3
      _ = scaled_power_matrix := mul_one scaled_power_matrix
  · have hne' : a α m μ ≠ 0 := fun h => kernel_nonzero_2 (by
      show scaled_power_matrix.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.pairing_map i := by
      by_contra h
      push Not at h
      exact hne' ((h_main_implication_2 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, d_pow_ineq⟩ := hμ
    have hη := g.h_eta_pos_4
    have hβ := g.beta_pos_x
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have h_poly_ineq_6 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have h_dim_extension : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have h_log_bound_96 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr h_dim_extension
    constructor
    · calc (1 : ℝ) ≤ g.β := one_le_exp_beta
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le h_poly_ineq_6
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := d_pow_ineq
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left h_log_bound_96 hβ.le
        _ < h_lo_nonneg := hK

theorem scaled_difference_bounds {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T scaled_power_matrix lo hi homogeneous_approximation : ℝ} {k : ℕ}
    (h_key_result_3 : 0 < scaled_power_matrix) (h_hi_le_approx : hi ≤ homogeneous_approximation) (hk : 0 < k) (transfer_prop_a : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (sieve_nonzero_cond : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ scaled_power_matrix * ((a i m μ : ℝ) - a j m μ) ∧
      scaled_power_matrix * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (scaled_power_matrix.toNNReal • a) j m μ ≤ (scaled_power_matrix.toNNReal • a) i m μ ∧
      (scaled_power_matrix.toNNReal • a) i (m + 1) μ ≤ (scaled_power_matrix.toNNReal • a) j m μ) ∧
    (∀ m μ, ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ∧
        ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ≠ 0 →
      μ ≤ homogeneous_approximation ∧ 2 * μ / k ≤ ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ∧
        ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((scaled_power_matrix.toNNReal : ℝ)) = scaled_power_matrix := Real.coe_toNNReal _ h_key_result_3.le
  have hdiff : ∀ m μ, ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ =
      scaled_power_matrix * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have v_le_bound_expr : ∀ m μ, ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ∧
        ((scaled_power_matrix.toNNReal • a) i m μ : ℝ) - (scaled_power_matrix.toNNReal • a) j m μ ≤ μ := by
    intro m μ kernel_nonzero_2
    rw [hdiff] at kernel_nonzero_2 ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => kernel_nonzero_2 (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := sieve_nonzero_cond m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := transfer_prop_a
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, v_le_bound_expr, fun m μ kernel_nonzero_2 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := v_le_bound_expr m μ kernel_nonzero_2
    exact ⟨hhi.trans h_hi_le_approx, h1, h2⟩

theorem scaled_point_approximation (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α)) {V : σ → product_finite_type → ℤ} {x : w.A.M.F} (hx : w.good_reduction_element sc a V x) {scaled_power_matrix : ℝ}
    (h_key_result_3 : 0 ≤ scaled_power_matrix) :
    (scaled_power_matrix.toNNReal • x).step_mean = 0 ∧ w.approximation_sequence (scaled_power_matrix.toNNReal • x) (scaled_power_matrix * sc.G) (scaled_power_matrix * sc.G) (scaled_power_matrix * sc.e) ∧
      sc.ω.weight_exception_sum_bound (1 / 10) fun P => ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E V →
        dist (w.A.field_map P (scaled_power_matrix.toNNReal • x)) (w.cone_module_from_family P sc.n (scaled_power_matrix.toNNReal • a) E) ≤ scaled_power_matrix * sc.e := by
  obtain ⟨h_sieve_weight_2, ⟨y, hy, hdy⟩, h_ae_nonsingular⟩ := hx
  have hc : ((scaled_power_matrix.toNNReal : ℝ)) = scaled_power_matrix := Real.coe_toNNReal _ h_key_result_3
  refine ⟨?_, ⟨scaled_power_matrix.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_sieve_weight_2, mul_zero]
  · have h := IsRat.smul w.f_prime_additive hy scaled_power_matrix.toNNReal
    rwa [hc] at h
  · rw [normed_smul_metric_space.dist_smul_nnreal, hc]
    exact mul_le_mul_of_nonneg_left hdy h_key_result_3
  · unfold prime_weight_structure.weight_exception_sum_bound at h_ae_nonsingular ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_ae_nonsingular
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP.1
    rw [main_construction_data_additive_combinatorics_sieve.smul_rational_approximation_construction w P h7 ha scaled_power_matrix.toNNReal hE.1, matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.dist_smul_nnreal, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) h_key_result_3

theorem shift_approximation_and_measurable {c : ℕ} (hc : 2 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (sieve_card_bound : main_hypothesis_bundle_main_sieve_estimate c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data]
    [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {X : product_finite_type → ZMod N} {T₀ : product_finite_type → witt_vector_root_data} {T₁ : product_finite_type → hp_decomp}
    (h_norm_le_t : uniform_random_variable fun ω => (X ω, T₀ ω, T₁ ω)) {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (reindexed_Q β)] {U : ∀ β, product_finite_type → ZMod (reindexed_Q β)}
    (hU₀ : ∀ a, measurable_wrt (U (.inl a)) T₀) (hU₁ : ∀ b, measurable_wrt (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ reindexed_Q β ∧ (reindexed_Q β : ℝ) ≤ Real.exp sc.T)
    (proper_action_exists : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω β => E β ω) ∧
      ∀ β, probability_x (fun ω => E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (U β)) ω) ≤ sc.τ / 4)
    (h_witness_25 : (reindexed_Q (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      valid_modular_assignment (sc.τ / 4) E (fun α => α.elim (lift_vec_to_O X) fun β => lift_vec_to_O (U β)) := by
  intro P hP
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := proper_action_exists P hP
  have h_proper_analytic_action_3 : uniform_random_variable (shifted_pair X (shifted_pair T₀ T₁)) := h_norm_le_t
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (shifted_pair T₀ T₁) := (uniform_random_variable.snd h_proper_analytic_action_3).1
  have hX : uniform_random_variable X := uniform_random_variable.fst_2 h_proper_analytic_action_3
  have hXZ : Indep X (shifted_pair T₀ T₁) := uniform_random_variable.indep_2 h_proper_analytic_action_3
  have hV : ∀ β, measurable_wrt (lift_vec_to_O (U β)) (shifted_pair T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, term_dkpmwk⟩, -, -, h_bound_122, -⟩ := sieve_card_bound
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_continuous_3 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have h_t_le_t_pow_c : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := by linarith
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_pow_le_3 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t hc
  have h_four_beta_le_delta : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
  have commuting_prod_ne_zero : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ (reindexed_Q (.inr j) : ℝ) := by positivity
  have h_sign_map : (reindexed_Q (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_log_height_nonneg_2 h_continuous_3) h_witness_25
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ reindexed_Q (.inr j) := hQ
      _ ≤ N := h_sign_map
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ beta_in_t
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', proper_analytic_data_20, ext_indep_prop, h_eval_eq⟩ := exists_extension_with_error_bounds one_point_weighted_sum_probabilistic_independence_bounds hm hX hXZ hV trunc_error_bound
  refine ⟨E', proper_analytic_data_20, ?_⟩
  rintro (_ | β)
  · refine h_eval_eq.trans ?_
    have h_pos_n : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have prime_factor_result : (0 : ℝ) < g.β := g.beta_pos_x
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ h_pos_n]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) commuting_prod_ne_zero) (by linarith [sc.tau_positive_2])
  · exact (ext_indep_prop β).trans (sorted_enumeration_tail β)

end additive_combinatorics_sieve
