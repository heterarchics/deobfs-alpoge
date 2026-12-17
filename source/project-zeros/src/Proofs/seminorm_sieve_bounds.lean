module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.cocycle_fourier_bound
public import Proofs.sieve_constant_bounds
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.seminorm_sieve_parameter_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem condition_monotone_in_c_multidimensional_sieve {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (hT : (100 : ℝ) ≤ sc.T)
    (beta_in_t : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_pl_type σ : Type} [Fintype σ] {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : sieve_data_structure_multidimensional_sieve c' sc g e st m l L q₀ N Q H) :
    sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_continuous_3 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx hcc
  have h_beta_bound_12 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ beta_in_t hcc
  refine { h with n_at_least_eight := fun α => ?_, q_lower_bound := fun α => ?_, q_lower_bound_4 := fun α => ?_, j_n_bound := fun π => ?_ }
  · have h1 := h.n_at_least_eight α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.q_lower_bound α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.q_lower_bound_4 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.j_n_bound π
    have hH : 0 ≤ H := le_trans zero_le_one h.H_at_least_one
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

theorem cardinality_and_parameter_bounds {c : ℕ} (hc : 1 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (beta_in_t : Real.log (g.β * sc.T) ≤ Θ) (h_sep : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
    linarith
  have h_product_ge_one : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_sc_lower_bound, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.lo_bounded_by_Y
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_Y_at_least_one
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := le_trans analytic_approx sc.t_upper_bound
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha wronskian_valuation_bounds_2) analytic_approx
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

theorem power_bound_K_times_theta {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

theorem amgm_seminorm_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (f C : w.A.M.F) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * inner_product_form f C - a ^ 2 * norm_from_origin C ^ 2 ≤ norm_from_origin f ^ 2 := by
  have h1 : inner_product_form f C ≤ norm_from_origin f * norm_from_origin C := le_trans (le_abs_self _) (inner_le_norm_mul_norm_normed_cone_structure_3 f C)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith [sq_nonneg (norm_from_origin f - a * norm_from_origin C)]

theorem norm_le_norm_add_dist (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (x y : w.A.M.F) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  have h1 := dist_sq_expansion_normed_cone_structure x y
  have h2 := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := norm_nonneg_normed_cone_structure_3 x
  have h5 := norm_nonneg_normed_cone_structure_3 y
  nlinarith [sq_nonneg (norm_from_origin x - norm_from_origin y - dist x y), sq_nonneg (norm_from_origin x - norm_from_origin y + dist x y)]

theorem box_card_log_bound {σ : Type} [Fintype σ] [DecidableEq σ] (N : σ → ℕ) [∀ α, NeZero (N α)] {Θ : ℝ}
    (hN : ∀ α, Real.log (N α) ≤ Θ) : Real.log (Fintype.card (canonical_submodule_pair.Box N)) ≤ Fintype.card σ * Θ := by
  have hc : (Fintype.card (canonical_submodule_pair.Box N) : ℝ) = ∏ α, (N α : ℝ) := by
    simp [canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card]
  rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  calc ∑ α, Real.log (N α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hN α
    _ = Fintype.card σ * Θ := by simp

end spectral_character_approximation.global_zeta_properties.seminorm_sieve_parameter_bounds
