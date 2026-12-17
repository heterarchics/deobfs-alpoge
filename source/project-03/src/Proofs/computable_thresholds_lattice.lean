module
public import Proofs.height_lattice_embeddings
public import Proofs.iterated_sequence_decidability

public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem term_qawpfl (h_primcodable : computable_thresholds_existence_height_and_lattice_definitions_2) (h_irreducible_decomp : decidability_with_computable_pair_height_and_lattice_definitions_2) :
    decidability_with_computable_oracle_height_and_lattice_definitions_3 := by
  intro hA C h_divisibility_3 hC
  obtain ⟨_, N', _, hN', _, hfin⟩ := h_primcodable hA C h_divisibility_3 hC
  exact h_irreducible_decomp N' hN' hfin

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
