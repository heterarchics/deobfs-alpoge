import Proofs.growth_ideal_discriminant
import Proofs.liouville_polynomial_approx

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace liouville_approximation_growth_ideal

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {U : structure_with_polynomial_data X n} {W : Fin r → X → ℂ}

private theorem dual_preserves_positive_definiteness (hW : ∀ i, U.polynomial_growth_holomorphic (W i)) (l : Module.Dual ℂ (Fin r → ℂ)) :
    U.polynomial_growth_holomorphic fun x => l fun i => W i x := by
  refine regular_function_eq_on (regular_finset_sum (s := Finset.univ) fun i _ =>
    bounded_product_v2 (hW i) (regular_constant_function (l (Pi.single i 1)))) fun x _ => ?_
  rw [LinearMap.pi_apply_eq_sum_univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem dual_bounded_by_sqrt_norm (l : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ K ≥ (0 : ℝ), ∀ v, ‖l v‖ ≤ K * √(squared_norm_sum_main_multivariable_approximation v) := by
  refine ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _, fun v => ?_⟩
  refine ((LinearMap.toContinuousLinearMap l).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_sq_le_quadratic_form_cone_bound_implication_chain v)) (norm_nonneg _)

private theorem liouville_approximation_bound (sh : covering_basic_properties) (li : Liouville) (hU : U.valid_branch_chart)
    (hW : ∀ i, U.polynomial_growth_holomorphic (W i)) (h : ∀ x ∈ U.Ω, 0 < le_sq_bound W x) {ξ : complex_vector_main_multivariable_approximation n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ), MvPolynomial.eval ξ Q ≠ 0 ∧
      ∀ x ∈ U.Ω, ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * √(le_sq_bound W x) := by
  have : Finite (U.fiber_of_p ξ) := hU.2.2.2 ξ
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun (x : U.fiber_of_p ξ) (i : Fin r) => W i x) fun x hx =>
      (h x x.2.1).ne' ((determinant_eq_zero_iff _).2 hx)
  obtain ⟨Q, a, C, hC, hQ, hle⟩ := liouville_polynomial_approximation_liouville_approximation_growth_ideal sh li hU (dual_preserves_positive_definiteness hW l)
  obtain ⟨K, -, hK⟩ := dual_bounded_by_sqrt_norm l
  refine ⟨Q, a, C * K, hQ ξ hξ fun x hx => hl ⟨x, hx⟩, fun x hx => (hle x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK _) hC.le

end liouville_approximation_growth_ideal

open liouville_approximation_growth_ideal in
theorem chart_weighted_bound_from_basic_properties : implies_covering_map_analytic_foundations_2 := by
  intro sh li _ n X _ U r W hU hW h
  obtain ⟨a, C, hC⟩ := bounded_eval_implies_discriminant_bound U (g := fun x => √(le_sq_bound W x))
    fun ξ hξ => liouville_approximation_bound sh li hU hW h hξ
  refine ⟨2 * a, C ^ 2, fun x hx => ?_⟩
  have h₁ : ratio_def U.Δ (U.p x) ^ (2 * a) * 1 ≤ C ^ 2 * le_sq_bound W x := by
    have := pow_le_pow_left₀ (pow_nonneg (ratio_nonneg _ _) a) (hC x hx) 2
    rwa [mul_pow, Real.sq_sqrt (h x hx).le, ← pow_mul, mul_comm a 2, ← mul_one (_ ^ (2 * a))] at this
  have h₂ := (normalized_eval_pow_mul_iff _ _ _ _ _).1 h₁
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
