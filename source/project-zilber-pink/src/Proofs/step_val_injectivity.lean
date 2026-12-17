module

public import Proofs.step_value_cdf_limits
public import Proofs.bidiagonal_valuation_decomp
public import Proofs.linear_factor_splits
public import Proofs.submodule_matrix_rank_properties
public import Proofs.submodule_relation_props
public import Proofs.indicator_matrix_lattice

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant valued_lattice

theorem step_val_determines_state {L L' : Type} [valued_complete_lattice L] [valued_complete_lattice L'] {x : step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L'}
    (h : ∀ a, val (x.step a) = val (y.step a)) : x.measure_m_equals_opaque_constant = y.measure_m_equals_opaque_constant :=
  step_function_structure_entropy_decomposition_determinant.cdf_equality_from_limits (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => h a

end additive_combinatorics_sieve
