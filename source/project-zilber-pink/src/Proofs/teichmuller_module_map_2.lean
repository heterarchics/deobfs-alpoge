module

public import Proofs.opaque_shift_composition
public import Proofs.mass_distribution_step_fn
import Proofs.sieve_tower_construction
import Proofs.zeta_function_existence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

private theorem nonempty_construction_transference_main (h : exists_presentation_x) (R : ultrafilter_growth_data) : Nonempty (exact_normal_structure opaque_function_via_compatible_shift_sequences R) := by
  obtain ⟨A⟩ := nonempty_of_entropy_decomposition_determinant_3 h.some
  obtain ⟨C, hC⟩ := (nonempty_entropy_decomposition_determinant_5 A).some.existence_of_d_property
  obtain ⟨S, -, -, hS⟩ := zeta_existence_from_parameter _ hC (θ := 1 / 2) le_rfl (by norm_num) R
  exact ⟨{ S with exact := hS, normal := hS.mono fun _ h _ _ _ E a hE => h.normal E a hE }⟩

theorem conjugate_bound_inequality (h : exists_presentation_x) : filtration_existence_property_module_map_teichmuller opaque_function_via_compatible_shift_sequences :=
  nonempty_implies_module_map_teichmuller_3 fun R _ => nonempty_construction_transference_main h R

end entropy_decomposition_determinant.module_map_teichmuller
