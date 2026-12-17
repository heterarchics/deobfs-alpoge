import Proofs.diophantine_approximation_4

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)

def complex_structure_data (e c : ℕ) : Prop := ∀ (r Q Q₁ w ν : ℕ) (B : ℝ) (t x : Fin e → ℂ) δ (b : Fin r → ℂ) (F : Subfield ℂ) (E : IntermediateField F ℂ)
  (q : Fin e → MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra) (g : ℂ), Dual t δ → F = main_structure_holds t ⊔ .closure (.range b) → (∀ i, triangular_group_structure Q t (b i)) → FiniteDimensional F E →
  IsGalois F E → Module.finrank F E ∣ ν → (∀ j, x j ∈ E ∧ triangular_group_structure Q₁ t (x j) ∧ int_weight_to_lie x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧
    ∀ i, j < i → (q j).degreeOf i = 0) → auxiliary_structure_hypotheses_transcendence_flatness_framework q x B w g →
    (∀ O, matrix_determinant_diophantine_approximation.is_p_adic_valuation_cond t O → ((ν * Q.factorial ^ (r + 1)) ^ (e * w) : ℕ) * (g * (Matrix.of fun i j => δ i (x j)).det ^ w) ∈ O) ∧
      weight_exception_sum_bound t 2 (Real.exp B * (Q + Q₁ + 2) ^ (c * w)) (g * (Matrix.of fun i j => δ i (x j)).det ^ w)

end almost_complex_lattice_automorphic.smoothness_elimination_density.H
