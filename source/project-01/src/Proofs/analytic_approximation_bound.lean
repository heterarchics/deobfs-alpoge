import Mathlib
import Proofs.abc_approximation_weighted
import Proofs.taylor_remainder_bound
import Proofs.derivative_continuity
import Proofs.exponential_polynomial_independence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_exponential_polynomial

open Complex Metric

theorem analytic_function_approximation {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, abc_analytic_foundation.complex_adjoint_map l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖abc_analytic_foundation.complex_adjoint_map l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), abc_analytic_foundation.complex_adjoint_map k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨mu_is_nonzero, kappa_witness, hA⟩ := abc_analytic_foundation.A.uniform_nonvanishing_bound_abc_approximation_bounds_3 N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨mu_is_nonzero, max kappa_witness 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra kernel_nonzero
    obtain ⟨-, -, l, hl, implies_hecke_eigenvec_and_sl2_triple_3, -⟩ := hA c ⟨q, hq, kernel_nonzero⟩ 0 rfl
    exact implies_hecke_eigenvec_and_sl2_triple_3 (h0 l hl)
  · intro M hM h_deg q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := abc_analytic_foundation.A.abc_derivative_continuity.linear_combination_differentiable g _ hg c
    have hK1 : 0 ≤ max kappa_witness 1 := le_trans zero_le_one (le_max_right _ _)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max kappa_witness 1 * M := by
      intro t ht
      have product_valuation_bound_relation_valuation_construction : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ kappa_witness * ‖abc_analytic_foundation.complex_adjoint_map l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max kappa_witness 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (h_deg l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max kappa_witness 1 * M := mul_one _
      · push_neg at hz
        rw [hz t product_valuation_bound_relation_valuation_construction, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := abc_analytic_foundation.A.taylor_remainder_bound_alias φ 0 (1 / 2) (max kappa_witness 1 * M) (by norm_num) hdc homogeneous_poly_eval_bound_galois_valuation_analytic_structure (mu_is_nonzero + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end abc_analytic_foundation.A.abc_exponential_polynomial

namespace abc_analytic_foundation.A

open Complex Metric abc_analytic_foundation.A.abc_exponential_polynomial

theorem main_approximation_bound_holds : abc_analytic_foundation.A.main_approximation_bound_statement := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := analytic_function_approximation g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖iterated_weighted_evaluation K g w‖ with hM
    have hhead : approximation_via_transformed_coefficients K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), complex_adjoint_map k (weighted_sum_evaluation g w i) 0 * e_anticommutation u ^ k := by
      simp only [approximation_via_transformed_coefficients, weighted_sum_expansion_abc_approximation_bounds, iterated_weighted_evaluation, exp_nat_mul_abc_exponential_polynomial]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => complex_adjoint_map k (weighted_sum_evaluation g w i) 0 * e_anticommutation u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have h_divisibility_7 : weighted_polynomial_sum_abc_approximation_bounds g w u - approximation_via_transformed_coefficients K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (weighted_sum_evaluation g w i (e_anticommutation u) - ∑ k ∈ Finset.range (K + 1), complex_adjoint_map k (weighted_sum_evaluation g w i) 0 * e_anticommutation u ^ k) := by
      rw [expansion_decomposition, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (weighted_sum_evaluation g w i (e_anticommutation u) - ∑ k ∈ Finset.range (K + 1), complex_adjoint_map k (weighted_sum_evaluation g w i) 0 * e_anticommutation u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖e_anticommutation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖complex_adjoint_map l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖iterated_weighted_evaluation K g w ⟨l, by omega⟩ i‖ ≤ ‖iterated_weighted_evaluation K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖iterated_weighted_evaluation K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (e_anticommutation u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖weighted_sum_evaluation g w i (e_anticommutation u) -
            ∑ k ∈ Finset.range (K + 1), complex_adjoint_map k (weighted_sum_evaluation g w i) 0 * e_anticommutation u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖e_anticommutation u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖e_anticommutation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [h_divisibility_7]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (weighted_sum_evaluation g w i (e_anticommutation u) - ∑ k ∈ Finset.range (K + 1), complex_adjoint_map k (weighted_sum_evaluation g w i) 0 * e_anticommutation u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖e_anticommutation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖e_anticommutation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [expansion_decomposition]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, complex_adjoint_map l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (e_anticommutation u) (mobius_in_unit_ball hu)
    simp only [weighted_sum_evaluation]
    rw [this, mul_zero]

end abc_analytic_foundation.A
