module
public import Proofs.kahler_wedge_period_integral
import Proofs.complex_poly_evaluation
import Proofs.gaussian_summability_theta_3
import Proofs.analytic_poly_eval
import Proofs.analytic_zero_set_measure

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter complex_poly_evaluation

private theorem specialization_cone_property {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F} (hτ : symmetric_positive_definite_imag τ)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) : torsion_valuation_setup i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (theta_function_analytic_on_univ g M τ hτ c).differentiableOn
  non_vanishing_cond Q hQ :=
    lindemann_weierstrass_zero_set_and_aeval theta_function_analytic_on_univ zero_set_of_analytic_function_is_null g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F}

private theorem specialization_ratio_formula (hS : torsion_valuation_setup i τ ρ) (c : shift_pair g M) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (ratio_of_polynomial_generators hM ρ c) z =
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_index_pair_gaussian_theta_transformations hM) := by
  by_cases h0 : ρ (X (zero_index_pair_gaussian_theta_transformations hM)) = 0
  · have eval_sum_result : ρ (1 : MvPolynomial (shift_pair g M) L) ≠ 0 := by simp
    have hr : ((ratio_of_polynomial_generators hM ρ c : intermediate_field_from_ratio hM ρ) : F) = ρ            0 / ρ 1 := by
      change ρ (X c) / ρ (X (zero_index_pair_gaussian_theta_transformations hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [rational_function_eval_eq hS eval_sum_result hr] with z hz
    have hθ : theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_index_pair_gaussian_theta_transformations hM) = 0 := by
      simpa [poly_eval_complex, twisted_polynomial_eval] using poly_eval_vanishes_on_ideal hS.cone               h0 z
    change alg_hom_eval_complex i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [poly_eval_complex, twisted_polynomial_eval]
  · have hr : ((ratio_of_polynomial_generators hM ρ c : intermediate_field_from_ratio hM ρ) : F) =
        ρ (X c) / ρ (X (zero_index_pair_gaussian_theta_transformations hM)) := rfl
    filter_upwards [rational_function_eval_eq hS h0 hr] with z hz
    change alg_hom_eval_complex i τ ρ _ z = _
    rw [hz.2]
    simp [poly_eval_complex, twisted_polynomial_eval]

private theorem specialization_eval_commutes_gaussian_theta_transformations (hS : torsion_valuation_setup i τ ρ) {ι : Type}
    (k : ι → intermediate_field_from_ratio hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in cozero_open_filter g,
      field_elem_eval i τ (aeval k P) z = eval₂ i (fun j => field_elem_eval i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [field_elem_eval_algebra_map (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, field_elem_eval_add hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, field_elem_eval_mul hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem main_result_47 : period_matrix_integral_property := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := specialization_cone_property hτ hρ
  exact ⟨fun c => cozero_filter_ae (specialization_ratio_formula hS c),
    fun ι _ P k => cozero_filter_ae (specialization_eval_commutes_gaussian_theta_transformations hS k P)⟩

end bounded_height_framework.gaussian_theta_transformations
