module
public import Proofs.poly_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem transcendence_basis_element_representable_transcendence_basis_existence_3 (P : Pair) {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (b : Fin (P.M + 1)) :
    ∃ g, bounded_dependence_with_constant g (P.x ∘ T) (P.x b) := by
  classical
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, ht⟩
    have := hT.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic (P.x b))
  have morphism_evaluation_at_points : ¬ AlgebraicIndependent ℤ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at morphism_evaluation_at_points
  push Not at morphism_evaluation_at_points
  obtain ⟨H, hH, kernel_nonzero⟩ := morphism_evaluation_at_points
  obtain ⟨g, hg⟩ := every_poly_has_finite_height H
  exact ⟨g, H, kernel_nonzero, hg, hH⟩

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
