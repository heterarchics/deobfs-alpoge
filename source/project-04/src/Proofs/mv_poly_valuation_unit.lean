import Proofs.valuation_covering_conditions
import Proofs.valuation_height_bounds_10

set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_height_bounds_2_2.W
open IntermediateField Set

theorem transcendence_basis_linear_vanishing (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (degree_bound_from_height_valuation_height_degree_bound : transcendence_main_conjectures.degree_bound_from_height_transcendence_main_conjectures) : transcendence_main_conjectures.W.mv_polynomial_valuation_unit := by
  classical
  rintro k K _ _ _ _ n s z θ T ⟨-, hz, top, hs, hT, valuation_subring_integral, h⟩
  have top' : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by
    rw [adjoin_adjoin_left, union_singleton, top]
    rfl)
  have : FiniteDimensional (adjoin k (range z)) K := by
    have := adjoin.finiteDimensional (hz.isAlgebraic_field.isAlgebraic θ).isIntegral
    rw [top'] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine rank_bound_induction degree_bound_from_height_valuation_height_degree_bound hz.1 hs eta top' T hT valuation_subring_integral fun τ m => ?_
  obtain ⟨φ, phi_is_nonzero, q⟩ := h τ (by simpa only [Finset.mem_insert] using m)
  refine ⟨φ, phi_is_nonzero, fun O o => (le_mul_of_one_le_right' (derivation_approximation_framework.height_one_le_derivation_approximation_framework _ O)).trans (q O o), fun O o => le_trans ?_ (q O o)⟩
  rw [map_mul]
  exact mul_le_mul' le_rfl (derivation_approximation_framework.valuation_le_height ![τ] O 0)
end transcendence_main_conjectures.valuation_height_bounds_2_2.W
