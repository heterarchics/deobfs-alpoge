import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem choose_subfamily : splitting_field_implication := by
  intro hB L Ω K _ _ _ _ _ t x _ hx S
  have hM := hB.2.mean Ω K x hx
  obtain ⟨N, -, hS, -⟩ := hM.level finite_intermediate_fields.app_bot (insert x S)
  have hC : alg_closed_char_zero_with_transcendental_ext Ω N.1 := (hM.nonempty_extension_existence_valuation_ideal_multiplicative_properties N).1
  refine ⟨N.1.restrictScalars Ω, hC, hS x (Finset.mem_insert_self x S), fun s hs => ?_⟩
  exact hS s (Finset.mem_insert_of_mem hs)

end bounded_height_framework.scheme_height_bounds.integral_element_structure
