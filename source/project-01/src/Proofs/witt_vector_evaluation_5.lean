import Proofs.coefficient_degree_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

private theorem evaluation_composition_with_inl : D.evaluation_2 ∘ Sum.inl = D.numerator_witt_in_away := rfl

private theorem evaluation_equals_algebra_map (F : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) :
    ev (alg_closure p) (fun _ : α => D.n) D.numerator_witt_in_away F = algebraMap _ D.Field F := by
  have h : ev (alg_closure p) (fun _ : α => D.n) D.numerator_witt_in_away = IsScalarTower.toAlgHom (alg_closure p) (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_X_eq, IsScalarTower.coe_toAlgHom', numerator_witt_in_away, WittVector.map_coeff]
    simp [teichm_ller_lift, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem witt_vector_map_compatibility (P : MvPolynomial α (witt_vector_over_Zp p)) :
    witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away P =
      WittVector.map (algebraMap (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field) (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (teichm_ller_lift p _ (alg_closure p)) P) := by
  rw [witt_eval_hom_witt_vector_polynomial_idioms, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pull_operation_denominator_identity : pull p (alg_closure p) D.n .inl D.coeff_zero_power = witt_denominator_power p (alg_closure p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0) (bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_commutes_with_eval2 (p := p) (K := alg_closure p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [coeff_zero_power, map_pow, witt_denominator_power, witt_eval_hom_witt_vector_polynomial_idioms, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem denominator_constant_term_nonzero : (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (D.evaluation_2 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [evaluation_composition_with_inl, witt_vector_map_compatibility, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.den_pow_ne_zero ?_
  rw [← pull_operation_denominator_identity, coeff_zero_power, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem denominator_inverse_relation : witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away D.den * D.inverse_denominator_witt = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (alg_closure p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.denominator_constant_term_nonzero)

theorem denominator_times_right_injection (l : β) :
    witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (D.evaluation_2 ∘ .inl) D.den * D.evaluation_2 (.inr l) = witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (D.evaluation_2 ∘ .inl) (D.num l) := by
  rw [evaluation_composition_with_inl, show D.evaluation_2 (.inr l) = D.inverse_denominator_witt * witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away (D.num l) from rfl,
    ← mul_assoc, denominator_inverse_relation, one_mul]

theorem pull_preserves_algebra_map_witt_vector_filtration_main (F : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) : D.evaluation_hom_ext (pull p (alg_closure p) D.n .inl F) = algebraMap _ D.Field F := by
  rw [evaluation_hom_ext, (D.main_existence_result Sum.inl Sum.inl_injective).2.2.1, evaluation_composition_with_inl, evaluation_equals_algebra_map]

theorem evaluation_injective_on_inl : Function.Injective (ev (alg_closure p) (fun _ : α => D.n) (D.evaluation_2 ∘ .inl)) := by
  intro F G h
  rw [evaluation_composition_with_inl, evaluation_equals_algebra_map, evaluation_equals_algebra_map] at h
  exact IsFractionRing.injective _ _ h

theorem existence_of_filtered_submodule_chain (h : step_condition p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (alg_closure p) D.Field, D.chain_condition_prop 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.evaluation_2 D.inverse_denominator_witt D.denominator_inverse_relation fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
