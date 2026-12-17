module

public import Proofs.probabilistic_independence_bounds_9
public import Proofs.equivariant_approximation_bound
import Proofs.distance_bound_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (scaled_lambda)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (eventually_t_power_bound g_and_w_positive_antitone times_lam_ge_one eventually_t_le_lam_le_J)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space weighted_triple_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [W.IsDense]
theorem equidistribution_distance_bound_probabilistic_independence_bounds [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • gamma_condition W E) {E E' : saturation_set → Γ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E')
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  equiv_distance_entropy_bound hx h hE h_k_exists_3 hτ h2

private theorem sqrt_bound_eventually_probabilistic_independence_bounds_4 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ x : ℝ,
    x ≤ c * s.t * s.scaled_lambda (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.scaled_lambda b * s.lam := by
  filter_upwards [eventually_t_power_bound c 1 (2 * b), eventually_t_le_lam_le_J] with s h ⟨ht, hl, _⟩ x hx
  rw [pow_one] at h
  have sq : s.scaled_lambda b ^ 2 = s.scaled_lambda (2 * b) := by rw [Sc.scaled_lambda, Sc.scaled_lambda, ← pow_mul, mul_comm]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by unfold Sc.scaled_lambda; positivity) (by linarith), ?_⟩
  rw [mul_pow, sq]; exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem dense_box_approximation_existence (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in good_filter,
    ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : flat_sequence W n s.lam s.inv_sq) (j : ℕ), j < n →
    ∀ B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)), ∃ z : W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) z ∧
      (∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist z (s.lam_eq • gamma_condition W B.X ⊞₂ s.lam_eq • T.G j E) ≤ 1) ∧
      (p_adic_norm_formula (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) ≤ s.scaled_lambda a * s.lam →
        approx_condition_A T j (s.scaled_lambda a' * s.lam) (transport_y_along_coloring B.Box_g6_eval (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)))) := by
  refine ⟨2 * a' + 1 + 1, ?_⟩
  filter_upwards [power_approximation_eventually n C₀, power_ordering_eventually n h₀, prime_lower_bound_eventually h₀, eventually_t_le_lam_le_J, sqrt_bound_eventually_probabilistic_independence_bounds_4 6656 a', times_lam_ge_one a',
    times_lam_ge_one (2 * a' + 1 + 1)] with s ok sz hp ⟨ht, hl, _⟩ hs h1 h2 p W _ T j hj B
  have p_adic_prime_nonzero : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have matrix_right_inverse : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, frobenius_lift_degree_bound_result, Z_satisfies_relation, sh⟩ :=
    existence_approximation_with_error (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (by omega))
  simp only [matrix_right_inverse] at Z_satisfies_relation sh
  refine ⟨z, frobenius_lift_degree_bound_result, fun E hE => (Z_satisfies_relation E hE).trans (by norm_num), fun hπ => (sh _ hπ).mono ?_⟩
  have r := hs (256 * (20 * s.lam * s.t * (s.scaled_lambda (2 * a' + 1 + 1) * s.lam + 6 * (1 / 20))))
    (by nlinarith [mul_nonneg (mul_nonneg p_adic_prime_nonzero.le t0) (sub_nonneg.2 h2)])
  rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at r
  linarith

theorem dense_box_approximation_refined (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in good_filter,
    ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : flat_sequence W n s.lam s.inv_sq) (j : ℕ), j < n →
    ∀ (B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ 1)) (δ : ℝ) (yh), approx_condition_D T j δ yh →
    ∃ z : W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) z ∧
      (∀ E₁ E₂, zmod_equidistribution_main s E₁ (inv_apply_2 B.X) → zmod_equidistribution_main s E₂ (inv_apply_2 B.Y) →
        dist z (yh E₁ ⊞₂ s.lam_eq • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.scaled_lambda a * s.lam → p_adic_norm_formula (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) ≤ s.scaled_lambda a * s.lam →
        p_adic_norm_formula (proj_onto_set (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z))) ≤ s.scaled_lambda a * s.lam →
        ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Box_g6_eval) →
          dist (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) (T.q j E) ≤ s.scaled_lambda a' * s.lam) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (a' + 1) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [power_approximation_eventually n C₀, power_ordering_eventually n h₀, prime_lower_bound_eventually h₀, eventually_t_le_lam_le_J, g_and_w_positive_antitone, eventually_t_power_bound 32 0 a',
    times_lam_ge_one (a' + 1), times_lam_ge_one (2 * b + 1 + 1), sqrt_bound_eventually_probabilistic_independence_bounds_4 320 b,
    sqrt_bound_eventually_probabilistic_independence_bounds_4 (22 * (8 * √(n + 1) + 22)) (a' + 1)]
    with s ok sz hp ⟨ht, hl, _⟩ ⟨pos, anti, _⟩ h32 h1 hA hr hq p W _ T j hj B δ yh mid
  have p_adic_prime_nonzero : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k : s.lam * (20 * s.lam)⁻¹ = 1 / 20 ∧ 2 * s.lam * (20 * s.lam)⁻¹ = 1 / 10 :=
    ⟨by field_simp, by field_simp; norm_num⟩
  obtain ⟨z, frobenius_lift_degree_bound_result, Z_satisfies_relation, last⟩ :=
    exists_close_point_with_error_bound (ok p) (hp p) hj B (sz p 1 _ le_rfl (by unfold ex; omega)) mid
  simp only [k, pow_zero, mul_one, add_zero] at Z_satisfies_relation last h32
  refine ⟨z, frobenius_lift_degree_bound_result, fun E₁ E₂ h₁ h₂ => (Z_satisfies_relation E₁ E₂ h₁ h₂).trans (by linarith),
    fun hδ hπ hπ' E hE => ?_⟩
  have eA := mul_le_mul_of_nonneg_right (anti (by omega : b ≤ 2 * b + 1 + 1)) p_adic_prime_nonzero.le
  have eB := mul_le_mul_of_nonneg_right (anti (by omega : a' + 1 ≤ b)) p_adic_prime_nonzero.le
  have h_abs_le_2 := mul_le_mul_of_nonneg_right h32 p_adic_prime_nonzero.le
  have germ_at_zero := mul_nonneg (pos b).le p_adic_prime_nonzero.le
  have tower_fixed_subgroup : s.scaled_lambda b * s.lam ≤ s.t * s.lam :=
    mul_le_mul_of_nonneg_right ((anti b.zero_le).trans (by simp [Sc.scaled_lambda]; linarith)) p_adic_prime_nonzero.le
  rw [← hb] at hq
  set lambda_scaled := s.scaled_lambda (2 * b + 1 + 1)
  set e := 4 * (lambda_scaled * s.lam) + 4 * (1 / 20 : ℝ) with he
  have w := mul_le_mul_of_nonneg_left (show lambda_scaled * s.lam + 3 * e ≤ 16 * (lambda_scaled * s.lam) by linarith)
    (mul_nonneg p_adic_prime_nonzero.le t0)
  have r := hr (20 * s.lam * s.t * (lambda_scaled * s.lam + 3 * e)) (by nlinarith)
  have key := last _ e (22 * (s.scaled_lambda b * s.lam)) (2 * s.lam * √(n + 1)) (by linarith) hπ hπ'
    (by linarith) le_rfl E hE
  have S0 : 0 ≤ s.lam * √(n + 1) := mul_nonneg p_adic_prime_nonzero.le (Real.sqrt_nonneg _)
  have q := hq (22 * (s.scaled_lambda b * s.lam) * (4 * (2 * s.lam * √(n + 1)) + 22 * (s.scaled_lambda b * s.lam)))
    (by nlinarith [mul_nonneg (mul_nonneg germ_at_zero S0) (show 0 ≤ s.t - 1 by linarith),
      mul_nonneg germ_at_zero (sub_nonneg.2 tower_fixed_subgroup)])
  linarith

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
