import Proofs.ring_aut_extension
import Proofs.theta_function_lattice_4
import Proofs.abelian_structure_bundle

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ}

abbrev low_rank_decomposition_circuit_complexity_encoding_3 (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))

abbrev tau_power_action (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : low_rank_decomposition_circuit_complexity_encoding_3 A e →+ low_rank_decomposition_circuit_complexity_encoding_3 A e :=
  tree_truncation_data.map A (σ : ℂ →+* ℂ) (ring_aut_fixes_composite_map h)

structure periodicity_data_structure (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e) : Prop where
  dim : kz_exponential_property.dim A = g
  sg : symmetric_positive_definite_imaginary Ω
  ker : j.ker ≤ polarization_lattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ polarization_lattice g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    schematization_data t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ affine_transform Ω a)

structure abelian_module_periodicity_structure (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (X : Ab M e ε (Fin g)) (π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ integer_lattice_vanishing_ideal_cone_geometry _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry _, π (m • l) = 0
  surjective_cover : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  over_morphism_from_ring_hom : ∀ (γ : stabilizer_of_intermediate_field M) (σ : stabilizer_of_intermediate_field K), σ.1 = γ.1 → ∀ a a' : pair_of_rational_vectors (Fin g), σ • π a = π a' → X.Φ γ a = a'
  cone_eval_polynomial_analytic : ∃ j, periodicity_data_structure A X.Ω j ∧ ∀ a, tree_truncation_data.map A e rfl (π a) = j (replace_form a)

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
