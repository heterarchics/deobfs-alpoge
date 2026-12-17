import Proofs.galois_stabilizer_arithmetic
import Proofs.integer_valued_lattice_forms
import Proofs.computable_function_closure
import Proofs.standard_etale_chart

open galois_stabilizer_arithmetic kz_exponential_property ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M L : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}

theorem torsion_subgroup_finiteness_and_card_bound {N g : ℕ} (valuation_bound_submodule : N ≠ 0) : {y : pair_of_rational_vectors (Fin g) ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry (Fin g) | N • y = 0}.Finite ∧
    {y : pair_of_rational_vectors (Fin g) ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : pair_of_rational_vectors (Fin g) ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry (Fin g) | N • y = 0} ⊆
      Set.range fun b : connected_decomposition_group_action (Fin g) N => (scaled_rational_vector_pair b : pair_of_rational_vectors (Fin g) ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := integer_valued_sequences.exists_representative_decomposition valuation_bound_submodule ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
