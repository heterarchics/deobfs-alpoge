import Proofs.galois_stabilizer_arithmetic
import Proofs.integral_lattice_valuation
import Proofs.embedding_periodicity_structure

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K F M M' : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}
  {j' : V (Fin g') →+ low_rank_decomposition_circuit_complexity_encoding_3 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {π' : pair_of_rational_vectors (Fin g') →+ kz_exponential_property.main_structure_unitary_approximation_setup B}

theorem torsion_element_exists (h : abelian_module_periodicity_structure A X π) (a) : ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
