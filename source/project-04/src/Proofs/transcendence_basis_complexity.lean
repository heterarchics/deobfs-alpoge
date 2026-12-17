module
public import Proofs.dual_derivations_valuation
import Proofs.wronskian_degree_bound
import Proofs.poly_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace approximation_condition_weighted_triple_approximation

theorem transcendence_basis_element_bounded_dependence {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, bounded_dependence_with_constant g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, pred_trace⟩
    exact pred_trace (ht.isAlgebraic.isAlgebraic _)
  have morphism_evaluation_at_points : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at morphism_evaluation_at_points
  push Not at morphism_evaluation_at_points
  obtain ⟨H, hH, h_alg_indep_apply⟩ := morphism_evaluation_at_points
  obtain ⟨g, hg⟩ := height_bound_counting_lift.existence_of_type_and_map.exists_degree_bound_for_mvPolynomial H
  exact ⟨g, H, h_alg_indep_apply, hg, hH⟩

end approximation_condition_weighted_triple_approximation

theorem bit_complexity_bound_alias : approximation_condition_weighted_triple_approximation := fun K _ _ _ z =>
  ⟨fun _ ⟨hz, _, _, _, w, hw, hgen⟩ => V.extended_scheme_height_properties.degree_bound_rational_evaluation.transcendence_basis_from_generating_algebraic_independent z w hz hw hgen,
    fun hz x => approximation_condition_weighted_triple_approximation.transcendence_basis_element_bounded_dependence z hz x⟩

end bounded_height_framework.height_bound_valuation_framework
