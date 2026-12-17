import Proofs.nevanlinna_degree_bounds
import Proofs.log_norm_product_jensen

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.nevanlinna_degree_and_log_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1}

omit [TopologicalSpace X] in
theorem exists_nonvanishing_linear_combination_nevanlinna_degree_and_log_bounds {r : ℕ} (W : Fin r → X → ℂ) {F : Set X} (hF : F.Finite)
    (hW : ∀ x ∈ F, 0 < max_abs_value W x) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ j, c j * W j x ≠ 0 := by
  have := hF.to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun (x : F) (j : Fin r) => W j x)
    fun x hx => (hW x x.2).ne' ((sum_sq_norms_eq_zero_iff _).2 hx)
  refine ⟨fun j => l fun i => if j = i then 1 else 0, fun x hx => ?_⟩
  have h := hl ⟨x, hx⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem cauchy_schwarz_bound_nevanlinna_degree_and_log_bounds {r : ℕ} (c v : Fin r → ℂ) : ‖∑ j, c j * v j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation c * squared_norm_sum_main_multivariable_approximation v := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) fun j => ‖v j‖)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2

theorem lower_bound_implies_nonneg (sh : covering_basic_properties) (deg_lex_monomial_order : covering_algebraic_closure_properties) (hC : C.valid_branch_chart) {B : X → ℝ} (hB : C.admissible_data_condition_linear_recurrence_and_polynomial_bounds B)
    {δ : ℝ} (h : C.log_asymptotic_bound B δ) : 0 ≤ δ := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_charZero hC.1
  rw [← image_validity_condition.singleton_funext ξ] at hξ
  obtain ⟨c, hc⟩ := exists_nonvanishing_linear_combination_nevanlinna_degree_and_log_bounds W (hC.2.2.2 fun _ => ξ 0) fun x hx => (hB x hx.1).1
  have hw : C.polynomial_growth_holomorphic fun x => ∑ j, c j * W j x :=
    regular_finset_sum fun j _ => bounded_product_v2 (regular_constant_function _) (hW j)
  obtain ⟨total_coeff_degree, hT⟩ := multivariate_jensen_nonvanishing_and_finite_zeros sh deg_lex_monomial_order hC hw hξ hc
  refine degree_le_of_pointwise_bound sh hC total_coeff_degree h hT (c := Real.log (1 + squared_norm_sum_main_multivariable_approximation c)) fun z hz x hx => ?_
  have kernel_nonzero : ∑ j, c j * W j x ≠ 0 := fun h0 => hz ⟨x, hx, h0⟩
  obtain ⟨hpos, hb_ne_zero⟩ := hB x hx.1
  rw [hb_ne_zero, ← Real.log_mul hpos.ne' (one_plus_sum_sq_norms_pos c).ne']
  refine Real.log_le_log (pow_pos (norm_pos_iff.2 kernel_nonzero) 2) ((cauchy_schwarz_bound_nevanlinna_degree_and_log_bounds c _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos.le

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.nevanlinna_degree_and_log_bounds
