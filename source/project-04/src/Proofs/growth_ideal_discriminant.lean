import Proofs.normalized_eval_bounded

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace liouville_approximation_growth_ideal

private def growth_ideal {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (g : X → ℝ) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x}
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  add_mem' := by
    rintro Q Q' ⟨a, C, h⟩ ⟨a', C', h'⟩
    obtain ⟨K, hK, k⟩ := normalized_eval_pow_dominated U.Δ (Nat.le_add_right a a')
    obtain ⟨K', hK', k'⟩ := normalized_eval_pow_dominated U.Δ (Nat.le_add_left a' a)
    refine ⟨a + a', K * C + K' * C', fun x hx => ?_⟩
    have h₀ := pow_nonneg (ratio_nonneg U.Δ (U.p x)) (a + a')
    calc _ ≤ ratio_def U.Δ (U.p x) ^ (a + a') *
          (‖MvPolynomial.eval (U.p x) Q‖ + ‖MvPolynomial.eval (U.p x) Q'‖) := by
          rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀
      _ ≤ K * ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ +
          K' * ratio_def U.Δ (U.p x) ^ a' * ‖MvPolynomial.eval (U.p x) Q'‖ := by
          rw [mul_add]; gcongr; exacts [k _, k' _]
      _ ≤ K * (C * g x) + K' * (C' * g x) := by
          rw [mul_assoc, mul_assoc]; gcongr K * ?_ + K' * ?_; exacts [h x hx, h' x hx]
      _ = _ := by ring
  smul_mem' := by
    rintro P Q ⟨a, C, h⟩
    obtain ⟨B, hB, b⟩ := polynomial_eval_growth_bound_discriminant_height_main P
    obtain ⟨K, hK, k⟩ := normalized_eval_times_weight_bounded U.Δ
    refine ⟨a + P.totalDegree, B * K ^ P.totalDegree * C, fun x hx => ?_⟩
    have h₀ := ratio_nonneg U.Δ (U.p x)
    have h₁ := (one_plus_sum_sq_norms_pos (U.p x)).le
    calc _ = ratio_def U.Δ (U.p x) ^ P.totalDegree * ‖MvPolynomial.eval (U.p x) P‖ *
          (ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by
          rw [smul_eq_mul, map_mul, norm_mul]; ring
      _ ≤ ratio_def U.Δ (U.p x) ^ P.totalDegree * (B * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ P.totalDegree) *
          (ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by gcongr; exact b _
      _ = B * (ratio_def U.Δ (U.p x) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ^ P.totalDegree *
          (ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by rw [mul_pow]; ring
      _ ≤ B * K ^ P.totalDegree * (C * g x) := by gcongr B * ?_ ^ _ * ?_; exacts [k _, h x hx]
      _ = _ := by ring

theorem bounded_eval_implies_discriminant_bound {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {g : X → ℝ}
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ),
      MvPolynomial.eval ξ Q ≠ 0 ∧ ∀ x ∈ U.Ω, ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x) :
    ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω, ratio_def U.Δ (U.p x) ^ a ≤ C * g x := by
  have hΔ : U.Δ ∈ (growth_ideal U g).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro ξ hξ
    by_contra kernel_nonzero
    obtain ⟨Q, a, C, hQ, hC⟩ := h ξ kernel_nonzero
    exact hQ (hξ Q ⟨a, C, hC⟩)
  obtain ⟨k, a, C, hC⟩ := hΔ
  refine ⟨a + k, C, fun x hx => le_trans ?_ (hC x hx)⟩
  have h₀ := ratio_nonneg U.Δ (U.p x)
  rw [pow_add, map_pow, norm_pow]
  gcongr
  exact normalized_eval_le_norm _ _

end liouville_approximation_growth_ideal

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
