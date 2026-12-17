module
public import Proofs.galois_field_decomposition
public import Proofs.lipschitz_approximation_predicate
public import Proofs.projection_module_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

theorem nonempty_solution_under_galois (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : uniform_nonempty_property L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (sc : sieve_parameter_context) (g : Parameters) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.scaled_approximation_condition_field_sieve_construction c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.field_sieve_data sc β q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w β sc g T' hT h_ramification_tower hW hG hτ term_kzinvj a q _ ha h_main_implication_6 hle height_product_bound_height_invariance_and_dependence hq
  have h_sc_lower_bound : 100 ≤ T' := sc.sc_T_lower_bound.trans hT
  have analytic_approx_3 : 1 ≤ T' := by linarith
  have valuation_subring_integral : 0 < T' := by linarith
  obtain ⟨⟨hK, k_eta_bound, h_beta_bound_3, hlo, hΛ, -, -, -⟩, h_height_bound_lin, supported_by_k_3⟩ := id hW
  have one_le_exp_beta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le h_beta_bound_3
  have beta_in_t : 1 < g.β * T' := by nlinarith
  have h_product_pos : 0 < g.β * T' := by linarith
  have power_membership : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
  have prime_ideal : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ analytic_approx_3 (by omega)
  have pow_le_pow_scaled : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta.le) _
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ T' := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans supported_by_k_3)
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_q : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_inverse_eq : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_le_q moller_column_decomposition) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.scaled_component_has P hP).2
  have h_lambda_nonneg_3 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_13 := sc.log_bound_13.trans hT, sc_T_lower_bound := h_sc_lower_bound,
      t_upper_bound := le_rfl, chain_edge_lengths_positive := inv_pos.2 valuation_subring_integral, degree_bound_under_map_over_morphism := (one_div T').ge, tau_positive := by positivity,
      tau_le_bound_2 := le_rfl, scale_bound := h_lambda_nonneg_3 }
  have hW' : w.scaled_approximation_condition_field_sieve_construction cH sc' g sc'.T := (main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w hW analytic_approx_3 (by omega) : w.scaled_approximation_condition_field_sieve_construction cH sc g T')
  have valuation_bound_2 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left power_membership (pow_nonneg hY _)).trans height_product_bound_height_invariance_and_dependence
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := (Real.log_le_iff_le_exp zero_character_bounded_denominator).1 (h_log_inverse_eq.trans hT)
  obtain ⟨J⟩ := hH w β sc' g hW' a q ha h_main_implication_6 hle valuation_bound_2 hq'
  have hR : T' ^ cH ≤ sc.G := prime_ideal.trans (pow_le_pow_scaled.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ one_le_exp_beta.le (by omega)) (prime_ideal) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega)))
  obtain ⟨J', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J hR hB he hτ' he
  have h_witness_13 : w.monotone_predicate_le sc.ω := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid w h_height_bound_lin
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_is_integral_9⟩ : ∃ i < g.K, μ ∈ g.scaled_indicator i := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      exact hμ (h_main_implication_6.2 m μ kernel_nonzero)
    obtain ⟨h_mu_property_2, mu_existence⟩ := h_is_integral_9
    have hη := g.h_eta_pos_3
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := mu_existence
      _ ≤ g.β * T' := by gcongr; exact e2.trans k_eta_bound
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ beta_in_t (by omega)
      _ ≤ sc.lo := hlo
  have apply_extension : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q := by
    have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
    have beta_ne_zero : 0 < g.β := by linarith
    have h_beta_times_t_ge_ten : 10 ≤ g.β * T' := by nlinarith
    have eval_sum_result : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * T' * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) beta_ne_zero.le
        _ = 10 * (g.β * T') := by ring
        _ ≤ (g.β * T') * (g.β * T') := mul_le_mul_of_nonneg_right h_beta_times_t_ge_ten h_product_pos.le
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul term_kzinvj height_product_bound_height_invariance_and_dependence (by positivity) sc.tau_positive.le
  exact ⟨{ toapproximation_structure_field_sieve_construction := J', omega_is_valid := h_witness_13, iterative_join := ha, le_one := hle, supp := hsupp, «hat» := apply_extension,
            log_q_le_t := hq }⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
