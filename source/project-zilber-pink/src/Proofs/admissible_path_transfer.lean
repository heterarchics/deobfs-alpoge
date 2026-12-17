import Proofs.exact_normal_sieve_structure
import Proofs.opaque_shift_composition
import Proofs.mass_distribution_step_fn
import Proofs.zeta_function_existence

namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.measure_minkowski_constructions

theorem nonempty_construction_transference_main (h : exists_presentation_x) (R : ultrafilter_growth_data) : Nonempty (exact_normal_structure opaque_function_via_compatible_shift_sequences R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := nonempty_of_entropy_decomposition_determinant_3 m
  obtain ⟨d⟩ := nonempty_entropy_decomposition_determinant_5 A
  obtain ⟨C, hA⟩ := d.existence_of_d_property
  obtain ⟨S, -, -, hS⟩ := zeta_existence_from_parameter d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end bounded_height_framework.G
