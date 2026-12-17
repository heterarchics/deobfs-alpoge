module

public import Proofs.additive_combinatorics_sieve_11
public import Proofs.good_exponent_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem main_existence_theorem_geometric_grid_existence (hH : uniform_nonempty_property) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), integral_section_main cF sc g sc.T →
      (g.β * sc.T) ^ cF ≤ sc.G → sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n b → g.consistent_weighting b → (∀ m μ, b m μ ≤ 1) →
        sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q → Real.log q ≤ sc.T → Nonempty (w.field_sieve_data sc q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w sc g hW hG he term_dkpmwk b q _ hb h_main_implication_2 hle height_product_bound_height_invariance_and_dependence h_log_inverse_eq
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  obtain ⟨-, k_eta_bound_2, h_beta_bound_12, hlo, -, -, -, -⟩ := id hW
  have one_le_exp_beta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_beta_bound_12
  have beta_in_t : 1 < g.β * sc.T := by nlinarith
  have h_product_pos : 0 < g.β * sc.T := by linarith
  have power_membership : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
  have prime_ideal : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ analytic_approx (by omega)
  have pow_le_pow_scaled : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta.le) _
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.scaled_component_has P hP).2
  have hW' : integral_section_main cH sc g sc.T := integral_section_main.property_downward_in_c hW analytic_approx (by omega)
  have valuation_bound_5 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left power_membership (pow_nonneg hY _)).trans height_product_bound_height_invariance_and_dependence
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp zero_character_bounded_denominator).1 h_log_inverse_eq
  obtain ⟨J⟩ := hS w sc g hW' b q hb h_main_implication_2 hle valuation_bound_5 hq'
  have hR : sc.T ^ cH ≤ sc.G := prime_ideal.trans (pow_le_pow_scaled.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ one_le_exp_beta.le (by omega)) prime_ideal (by positivity) (by positivity)
  have coroot_commutes_with_other_e : (sc.T ^ a)⁻¹ ≤ sc.e := he.ge
  have hτ : sc.τ ≤ (sc.T ^ (4 * a + 4))⁻¹ := by
    have h1 := sc.tau_le_bound_2
    rw [he] at h1
    have h2 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      congr 2
      ring
    rwa [h2] at h1
  obtain ⟨J', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J hR hB coroot_commutes_with_other_e hτ coroot_commutes_with_other_e
  refine ⟨{ toapproximation_structure_field_sieve_construction := J', iterative_join := hb, le_one := hle, supp := ?_, hat := ?_, log_q_le_t := h_log_inverse_eq }⟩
  · intro m μ hμ
    obtain ⟨i, hi, h_is_integral_8⟩ : ∃ i < g.K, μ ∈ g.pairing_map i := by
      by_contra kernel_nonzero_2
      push_neg at kernel_nonzero_2
      exact hμ (h_main_implication_2.2 m μ kernel_nonzero_2)
    obtain ⟨h_mu_property, mu_existence⟩ := h_is_integral_8
    have hη := g.h_eta_pos_4
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := mu_existence
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans k_eta_bound_2
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ beta_in_t (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
    have beta_ne_zero : 0 < g.β := by linarith
    have eval_sum_result : 10 * g.β ≤ (g.β * sc.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      have h_indep_family_2 : (10 : ℝ) ≤ sc.T * sc.T := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (sc.T * sc.T) := mul_le_mul_of_nonneg_left h_indep_family_2 beta_ne_zero.le
        _ ≤ (g.β * g.β) * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left beta_ne_zero.le one_le_exp_beta.le) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc.T) ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul term_dkpmwk height_product_bound_height_invariance_and_dependence (by positivity) sc.tau_positive_2.le

end spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence
