import Proofs.analytic_function_algebra

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {n : ℕ}

def ratio_def (Δ : MvPolynomial (Fin n) ℂ) (ξ : complex_vector_main_multivariable_approximation n) : ℝ :=
  ‖MvPolynomial.eval ξ Δ‖ / (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (Δ.totalDegree + 1)

section Polynomial
variable (Δ : MvPolynomial (Fin n) ℂ) (ξ : complex_vector_main_multivariable_approximation n)

theorem ratio_nonneg : 0 ≤ ratio_def Δ ξ :=
  div_nonneg (norm_nonneg _) (pow_pos (one_plus_sum_sq_norms_pos ξ) _).le

theorem normalized_eval_pos_iff : 0 < ratio_def Δ ξ ↔ MvPolynomial.eval ξ Δ ≠ 0 := by
  rw [ratio_def, div_pos_iff_of_pos_right (pow_pos (one_plus_sum_sq_norms_pos ξ) _), norm_pos_iff]

theorem normalized_eval_le_norm : ratio_def Δ ξ ≤ ‖MvPolynomial.eval ξ Δ‖ :=
  div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_one_plus_norm_bound ξ))

theorem norm_eq_normalized_eval_mul : ‖MvPolynomial.eval ξ Δ‖ = ratio_def Δ ξ * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (Δ.totalDegree + 1) :=
  (div_mul_cancel₀ _ (pow_pos (one_plus_sum_sq_norms_pos ξ) _).ne').symm

theorem normalized_eval_pow_mul_iff (a : ℕ) (t C : ℝ) : ratio_def Δ ξ ^ a * t ≤ C ↔
    ‖MvPolynomial.eval ξ Δ‖ ^ a * t ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (a * (Δ.totalDegree + 1)) := by
  rw [ratio_def, div_pow, div_mul_eq_mul_div, ← pow_mul', div_le_iff₀ (pow_pos (one_plus_sum_sq_norms_pos ξ) _)]

theorem normalized_eval_times_weight_bounded : ∃ K ≥ (1 : ℝ), ∀ ξ, ratio_def Δ ξ * (1 + squared_norm_sum_main_multivariable_approximation ξ) ≤ K := by
  obtain ⟨C, -, hC⟩ := polynomial_eval_growth_bound_discriminant_height_main Δ
  refine ⟨max C 1, le_max_right _ _, fun ξ => le_trans ?_ (le_max_left _ _)⟩
  have h := hC ξ
  rw [norm_eq_normalized_eval_mul, pow_succ', ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (one_plus_sum_sq_norms_pos ξ) _)

theorem normalized_eval_bounded : ∃ K ≥ (1 : ℝ), ∀ ξ, ratio_def Δ ξ ≤ K := by
  obtain ⟨K, hK, h⟩ := normalized_eval_times_weight_bounded Δ
  exact ⟨K, hK, fun ξ => (le_mul_of_one_le_right (ratio_nonneg Δ ξ) (one_le_one_plus_norm_bound ξ)).trans (h ξ)⟩

theorem normalized_eval_pow_dominated {a b : ℕ} (hab : a ≤ b) : ∃ K ≥ (1 : ℝ), ∀ ξ, ratio_def Δ ξ ^ b ≤ K * ratio_def Δ ξ ^ a := by
  obtain ⟨K, hK, h⟩ := normalized_eval_bounded Δ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  refine ⟨K ^ c, one_le_pow₀ hK, fun ξ => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ratio_nonneg Δ ξ) (h ξ) c) (pow_nonneg (ratio_nonneg Δ ξ) a)

end Polynomial

variable {X : Type} {U : structure_with_polynomial_data X n}

theorem log_normalized_eval_formula {x : X} (hx : MvPolynomial.eval (U.p x) U.Δ ≠ 0) : -Real.log (ratio_def U.Δ (U.p x)) =
    (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  rw [ratio_def, Real.log_div (norm_ne_zero_iff.2 hx) (pow_pos (one_plus_sum_sq_norms_pos _) _).ne', Real.log_pow, structure_with_polynomial_data.α]
  push_cast
  ring

variable [TopologicalSpace X]

theorem bounded_implies_class {f : X → ℂ} (hf : U.holomorphic_on_chart f) {a : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ratio_def U.Δ (U.p x) ^ a * ‖f x‖ ≤ C) : U.polynomial_growth_holomorphic f :=
  ⟨hf, a, C, fun x hx => (normalized_eval_pow_mul_iff _ _ _ _ _).1 (h x hx)⟩

theorem finite_family_uniform_bound_covering_map_analytic_foundations {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.polynomial_growth_holomorphic (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω, ratio_def U.Δ (U.p x) ^ a * ‖F i x‖ ≤ C := by
  obtain ⟨a, C, hC, hb⟩ := analytic_on_uniform_growth_bound h
  exact ⟨a, C, hC, fun i x hx => (normalized_eval_pow_mul_iff _ _ _ _ _).2 (hb i x hx)⟩

theorem lower_bound_via_positive_family (fl : chart_weighted_bound) (hU : U.valid_branch_chart) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.polynomial_growth_holomorphic (W i)) (h : ∀ x ∈ U.Ω, 0 < le_sq_bound W x) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω, ratio_def U.Δ (U.p x) ^ a ≤ C * le_sq_bound W x := by
  obtain ⟨a, C, hC⟩ := fl n X U r W hU hW h
  refine ⟨a, max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have h₁ : ratio_def U.Δ (U.p x) ^ a * 1 ≤ C * le_sq_bound W x := by
    rw [normalized_eval_pow_mul_iff, mul_one, mul_right_comm]
    exact hC x hx
  rw [mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h x hx).le)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
