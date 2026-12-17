import Proofs.witt_vector_height_bounds
import Proofs.dehomogenize_homogeneous_poly
import Proofs.dehomogenize_univariate_poly

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix
open MvPolynomial bounded_height_framework_2.height_bound_framework

namespace eval_map_commute

theorem eval_map_commutes_with_ring_hom_eval_map_commute {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end eval_map_commute

open eval_map_commute in
theorem factorization_via_reduced_polynomial_holds : eval_map_commute := by
  intro F _ _ p _ σ q G h_delta_4 u w hq hG hrel hg hΔ
  have aeval_homogeneous_scaling_independence_valuation : eval_two_var_poly (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_map_commutes_with_ring_hom_eval_map_commute σ G
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : u.map σ * dehomogenize_mvpoly (map σ G) + w.map σ * Polynomial.derivative (dehomogenize_mvpoly (map σ G)) =
      Polynomial.C (σ h_delta_4) := by
    rw [reversal_coefficient_formula.to_univariate_commutes_with_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := homogeneous_witt_poly_factorization p q (map σ G) hq (hG.map σ) (aeval_homogeneous_scaling_independence_valuation ▸ hg) (σ h_delta_4) (u.map σ) (w.map σ) hΔ map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  exact ⟨θ, hinj, by rw [hfac, aeval_homogeneous_scaling_independence_valuation]; rfl⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix
