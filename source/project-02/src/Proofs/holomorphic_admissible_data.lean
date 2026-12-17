import Proofs.normalized_eval_bounded

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace growth_bounds_admissible_data

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem inverse_holomorphic_on_open_set (fl : chart_weighted_bound) (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) (h : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.polynomial_growth_holomorphic f⁻¹ := by
  have hsq : ∀ x, max_abs_value (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := fun x => by simp [max_abs_value, squared_norm_sum_main_multivariable_approximation]
  obtain ⟨a, C, hC, ha⟩ := lower_bound_via_positive_family fl hU (W := fun _ : Fin 1 => f) (fun _ => hf)
    fun x hx => by rw [hsq]; exact pow_pos (norm_pos_iff.2 (h x hx)) 2
  obtain ⟨b, C', -, hb⟩ := finite_family_uniform_bound_covering_map_analytic_foundations (F := fun _ : Fin 1 => f) fun _ => hf
  refine bounded_implies_class (analytic_on_inv hf.1 h) (a := a + b) (C := C * C') fun x hx => ?_
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 (h x hx)
  have h₁ := ha x hx
  rw [hsq] at h₁
  have hr := pow_nonneg (ratio_nonneg U.Δ (U.p x)) b
  rw [Pi.inv_apply, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, pow_add]
  calc ratio_def U.Δ (U.p x) ^ a * ratio_def U.Δ (U.p x) ^ b ≤ C * ‖f x‖ ^ 2 * ratio_def U.Δ (U.p x) ^ b := by gcongr
    _ = C * (ratio_def U.Δ (U.p x) ^ b * ‖f x‖) * ‖f x‖ := by ring
    _ ≤ C * C' * ‖f x‖ := by gcongr; exact hb 0 x hx

theorem zero_function_is_admissible : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds 0 :=
  ⟨1, fun _ _ => 1, fun _ => regular_constant_function 1, fun x _ => by simp [max_abs_value, squared_norm_sum_main_multivariable_approximation]⟩

theorem alpha_function_is_admissible : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := by
  have hsq : ∀ x, max_abs_value (Fin.cons (fun _ => 1) fun i x => U.p x i : Fin (n + 1) → X → ℂ) x = 1 + squared_norm_sum_main_multivariable_approximation (U.p x) :=
    fun x => by simp [max_abs_value, squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (fun _ => 1) fun i x => U.p x i, fun i => ?_, fun x _ => ?_⟩
  · refine Fin.cases (regular_constant_function 1) (fun j => ?_) i
    simpa using mvpoly_eval_preserves_differentiability (U := U) (MvPolynomial.X j)
  · rw [hsq]
    exact ⟨one_plus_sum_sq_norms_pos _, rfl⟩

theorem bounded_add_closed {B B' : X → ℝ} (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) (hB' : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B') : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (B + B') := by
  obtain ⟨r, W, hW, h⟩ := hB
  obtain ⟨r', W', hW', h'⟩ := hB'
  refine ⟨r * r', fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x,
    fun k => bounded_product_v2 (hW _) (hW' _), fun x hx => ?_⟩
  have hsq : max_abs_value (fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x) x =
      max_abs_value W x * max_abs_value W' x := by
    simp only [max_abs_value, squared_norm_sum_main_multivariable_approximation, norm_mul, mul_pow]
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => ‖W p.1 x‖ ^ 2 * ‖W' p.2 x‖ ^ 2,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, Real.log_mul (h x hx).1.ne' (h' x hx).1.ne', Pi.add_apply, (h x hx).2, (h' x hx).2]
  exact ⟨mul_pos (h x hx).1 (h' x hx).1, rfl⟩

end growth_bounds_admissible_data

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
