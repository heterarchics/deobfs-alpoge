import Proofs.discriminant_local_sections
import Proofs.normalized_eval_bounded

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace liouville_approximation_growth_ideal

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem liouville_polynomial_approximation_liouville_approximation_growth_ideal (sh : covering_basic_properties) (li : Liouville) (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ), ∃ C > (0 : ℝ),
      (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ x ∈ U.fiber_of_p ξ, f x ≠ 0) → MvPolynomial.eval ξ Q ≠ 0) ∧
      ∀ x ∈ U.Ω, ratio_def U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * ‖f x‖ := by
  obtain ⟨V_smoothness_transfer, a, C₀, hC₀⟩ := hf
  set m := a * (U.Δ.totalDegree + 1)
  set F : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x with hF
  have hC : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  set C := max C₀ 1
  have h_in_weight_submodule_4 : ∀ x ∈ U.Ω, ‖F x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m := fun x hx => by
    rw [hF, norm_mul, norm_pow]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (one_plus_sum_sq_norms_pos _) _).le)
  obtain ⟨Q, hQ⟩ := fiberwise_product_is_polynomial sh li hU (analytic_on_mul (holomorphic_pow (analytic_on_mvpolynomial_eval U.Δ) a) V_smoothness_transfer) h_in_weight_submodule_4
  obtain ⟨C', hC', hΔ⟩ := polynomial_eval_growth_bound_discriminant_height_main U.Δ
  obtain ⟨K, hK, h_val_equiv⟩ := normalized_eval_times_weight_bounded U.Δ
  refine ⟨Q, m * U.max_fiber_cardinality + U.Δ.totalDegree * a, K ^ (m * U.max_fiber_cardinality + U.Δ.totalDegree * a) * (C ^ U.max_fiber_cardinality * C' ^ a),
    by positivity, fun ξ hξ kernel_nonzero => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hb⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
    have hbij := hb ξ (mem_ball_self hr)
    rw [← hQ ξ hξ, finprod_bijection_reindex_mul hbij]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hi := hbij.mapsTo (mem_univ i)
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 _ hi.1)) (kernel_nonzero _ hi)
  · have hξ := hU.2.1 x hx
    obtain ⟨r, hr, σ, -, -, hb⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
    have hbij := hb _ (mem_ball_self hr)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (show x ∈ U.fiber_of_p (U.p x) from ⟨hx, rfl⟩)
    set T := 1 + squared_norm_sum_main_multivariable_approximation (U.p x)
    have hT : 1 ≤ T := one_le_one_plus_norm_bound _
    have hB : 1 ≤ C * T ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT)
    have h_prod_bound : ∏ i ∈ Finset.univ.erase j, ‖F (σ i (U.p x))‖ ≤ (C * T ^ m) ^ U.max_fiber_cardinality := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (g := fun _ => C * T ^ m) fun i _ => ?_).trans ?_
      · have hi := hbij.mapsTo (mem_univ i)
        have := h_in_weight_submodule_4 _ hi.1
        rwa [show U.p (σ i (U.p x)) = U.p x from hi.2] at this
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    have prime_le_pb : ‖MvPolynomial.eval (U.p x) Q‖ ≤ (C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.max_fiber_cardinality := by
      rw [← hQ _ hξ, finprod_bijection_reindex_mul hbij, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), show σ j (U.p x) = x from hj]
      refine mul_le_mul ?_ h_prod_bound (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΔ _) _) (norm_nonneg _)
    have hρ := ratio_nonneg U.Δ (U.p x)
    calc ratio_def U.Δ (U.p x) ^ (m * U.max_fiber_cardinality + U.Δ.totalDegree * a) * ‖MvPolynomial.eval (U.p x) Q‖
        ≤ ratio_def U.Δ (U.p x) ^ (m * U.max_fiber_cardinality + U.Δ.totalDegree * a) *
          ((C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.max_fiber_cardinality) :=
          mul_le_mul_of_nonneg_left prime_le_pb (pow_nonneg hρ _)
      _ = (ratio_def U.Δ (U.p x) * T) ^ (m * U.max_fiber_cardinality + U.Δ.totalDegree * a) * (C ^ U.max_fiber_cardinality * C' ^ a * ‖f x‖) := by
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ K ^ (m * U.max_fiber_cardinality + U.Δ.totalDegree * a) * (C ^ U.max_fiber_cardinality * C' ^ a * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h_val_equiv _) _) (by positivity)
      _ = _ := by ring

end liouville_approximation_growth_ideal

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
