import Proofs.diophantine_witt_vector

namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open hilbert_nullstellensatz_core

theorem over_result_main : over_statement := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
