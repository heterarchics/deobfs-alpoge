import Proofs.galois_descent_iterated_bounds_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic gl_scaling_invariance bounded_approximation_properties_2 Matrix
variable (S : zeta_measure_structure)
structure diophantine_approximation_structure_galois_descent_iterated_bounds {D D' : data_bundle_almost_complex_lattice_automorphic} (𝒰 : Set (nat_le_mul_class D'.n)) (R : ℕ) (α : lie_adjugation_intertwining.compatible_embedding_structure D D') : Prop where
  hom : D.Hom D' α ∧ ∃ U₀, Top.good_subspace_with_prime_rank D' U₀ ∧ (∀ a, α *ᵥ a ∈ U₀) ∧ (∃ N ≤ R, D'.valuation_divisibility_property_bounded_integer_matrix_constructions U₀ N) ∧ ∀ γ ∈ D'.tag_of 3,
    D'.Sub (U₀.map (int_vec_to_rat γ).mulVecLin) → transfer_structure_congruence.bounded_rational_submodule (U₀.map (int_vec_to_rat γ).mulVecLin) (R * R ^ 2) → U₀.map (int_vec_to_rat γ).mulVecLin ∈ 𝒰
  mk_derivative_from_leibniz : h_structure D' R ∧ bounded_integer_vector_property_bounded_approximation_properties_2 D' R
  ht : exists_le_witness R (implication_via_hom_conjunction S D D' α) ∧ exists_le_witness R (implication_via_conjunction_with_S_alt S D')
def decomposition_height_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R R' (ι : Type) [Fintype ι] (E : ι → data_bundle_almost_complex_lattice_automorphic) (α : ∀ j, lie_adjugation_intertwining.compatible_embedding_structure D (E j)) (β : ∀ j, lie_adjugation_intertwining.compatible_embedding_structure (E j) D) (𝒰 : ∀ j, Set (nat_le_mul_class (E j).n)),
  growth_param_conditions R → R ≤ R' → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, diophantine_approximation_structure_galois_descent_iterated_bounds S (𝒰 j) R (α j) ∧ neighborhood_structure R (β j) ∧ ∀ W ∈ 𝒰 j, exists_le_witness R' (two_pair_approximation S (E j) W) ∧ ∀ j', ∀ W' ∈ 𝒰 j',
    exists_le_witness R' (decompose_multi_conjunction_implication S (E j) (E j') W W')) → (∀ U y, almost_complex_lattice_automorphic.E.valuation_det_bounds D U y → Minimal (fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → exists_le_witness (A 99 R') (bounded_degree_property_via_witness_extraction S D)
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
