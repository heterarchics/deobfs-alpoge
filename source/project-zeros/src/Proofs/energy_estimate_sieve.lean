module

public import Proofs.sieve_predicate_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

def step_indicator_matrix (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → grid_function_type := scale_predicate A fun α => grid_function_type.exists_J_prime_halved (f α)

structure hypotheses (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (e : root_continuity_and_factorization Pl h_pl_type σ) (f : σ → ℤ → ℕ)
    (A : ℝ≥0) (q : σ → ℕ) (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0) : Prop where
  main_hypothesis_implies_conclusion_main_hypothesis_bundle : zmod_equidistribution_main.sieve_condition sc
  h_eta_pos_4 : 0 < η
  bound_A_jR_ge_R : 1 / 2 ≤ A
  ack_bound_by_iterate_bounded_complex_field_properties : A ≤ 1
  f_eval_valuation_le_one : ∀ α j, f α j ≤ m
  m_leq_D_n : m ≤ sc.n
  span_abbrev : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1
  ok : ∀ α, (step_indicator_matrix A f α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁
  k0_nonneg_2 : 0 ≤ k₀
  ratio : Real.exp (k₁ * η) ≤ 1.9
  field_holds_lipschitz_homomorphism_fiber_function : e.parameter_constraints_modular_lift_approximations a q
  pow_two_is_primrec : ∀ α, ∃ j : ℕ, q α = 2 ^ j
  a_prime_bound : a ≤ 2
  cur_k_pow_60_le_T : 3 ≤ k
  tail_span_le_full_span : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_hn_bound_2 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  good_regime_t_positive : 0 < t
  log_sum_expansion : lam = k * (t : ℝ)
  group_order_times_T_power_bound : 16 * h ≤ lam
  neighborhood_ordering_transitivity : (t : ℝ) ≤ h
  distance_p1X_2L : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)
  U36_one_plus_U_bound : 4 ≤ J
  j_filtration_decreasing : J ≤ sc.T
  weight_nonneg_x : 0 ≤ ϖ
  quadratic_form_eq : ϖ ^ 2 = 10 * Real.log J / J

def weight_nonvanishing_condition_admissible_function_sieve (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn : ℝ) (wi : ℤ) : Prop :=
  0 ≤ wi ∧ (wi : ℝ) ≤ Hn ∧ ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0

def construct_energy_bound (e : root_continuity_and_factorization Pl h_pl_type σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → grid_function_type :=
  e.conditional_perturbation (step_indicator_matrix A f) f (root_continuity_and_factorization.transform_state h η lam)

def energy_estimate_expression {σ Pl h_pl_type : Type} [Fintype σ] [Fintype Pl] (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ)
    (e : root_continuity_and_factorization Pl h_pl_type σ) (f : σ → ℤ → ℕ) (A : ℝ≥0) (a k c : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) : ℝ :=
  A * h * (∑ π, ((grid_function_type.exists_J_prime_halved (f (e.up π))).wt η m k₀ k₁ - (grid_function_type.exists_J_prime_halved (f (e.lo π))).wt η m k₀ k₁)) *
      Real.log a +
    Fintype.card σ * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)))

end spectral_character_approximation.canonical_submodule_pair
