import Proofs.nevanlinna_degree_bounds_2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace nevanlinna_degree_and_log_bounds

theorem existence_of_optimal_approximate (deg_lex_monomial_order : covering_algebraic_closure_properties) (en : one_dim_chart_parametrizable) (el : one_dim_chart_analytic_properties) {X : Type} [TopologicalSpace X]
    {C : structure_with_polynomial_data X 1} (hC : C.valid_branch_chart) {φ : X → ℝ} (hφ : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : C.log_asymptotic_bound φ (C.frame_degree φ) := by
  obtain ⟨k, β, e, σ, r, hE⟩ := en X C hC
  obtain ⟨-, -, -, horder, total_coeff_degree, -⟩ := el X C k β e σ r hC hE
  choose a ha using fun i => horder φ i hφ
  have h := total_coeff_degree φ a ((deg_lex_monomial_order 1 X C hC).2.2.2.2.2.2.2.2 φ hφ).1 ha
  rwa [frame_degree_eq_nm hC.1 h]

end nevanlinna_degree_and_log_bounds

open nevanlinna_degree_and_log_bounds in
theorem implication_prop_c_chain : chain_of_five_props_implies_height_function_structure := by
  intro sh _ deg_lex_monomial_order en el X _ C hC
  refine ⟨fun _ _ => frame_degree_eq_nm hC.1, frame_degree_eq_nm hC.1 (degree_self_bounded sh hC), fun f hf h₀ => ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_charZero hC.1
    have neg_varpi_le_xi : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := by
      rwa [show (fun _ : Fin 1 => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)]
    exact frame_degree_eq_nm hC.1 (multivariate_jensen_nonvanishing_and_finite_zeros sh deg_lex_monomial_order hC hf neg_varpi_le_xi fun x hx => h₀ x hx.1).1
  · exact lower_bound_implies_nonneg sh deg_lex_monomial_order hC hB (existence_of_optimal_approximate deg_lex_monomial_order en el hC (Submodule.subset_span hB))
  · have h := existence_of_optimal_approximate deg_lex_monomial_order en el hC hφ
    refine ⟨h, fun c => frame_degree_eq_nm hC.1 (degree_smul_le_nevanlinna_degree_and_log_bounds hC c h), fun ψ hψ => ?_, fun X' _ π d hπ =>
      frame_degree_eq_nm (C := C.pull π) hC.1 (degree_pullback_mul_degree_cover hC h hπ)⟩
    have h' := existence_of_optimal_approximate deg_lex_monomial_order en el hC hψ
    exact ⟨frame_degree_eq_nm hC.1 (degree_add_le_nevanlinna_degree_and_log_bounds hC h h'), fun ⟨_, hc⟩ =>
      degree_le_of_pointwise_bound sh hC h h' finite_empty fun _ _ x hx => hc x hx.1⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
