import Proofs.ring_aut_extension
import Proofs.theta_function_lattice_4
import Proofs.abelian_structure_bundle

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ}

abbrev low_rank_decomposition_circuit_complexity_encoding_3 (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))

abbrev conjugate_clm (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : low_rank_decomposition_circuit_complexity_encoding_3 A e →+ low_rank_decomposition_circuit_complexity_encoding_3 A e :=
  valuation_ring_structure.map A (σ : ℂ →+* ℂ) (ring_aut_fixes_composite_map h)

structure periodicity_data_structure (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e) : Prop where
  dim : axiom_bundle.dim A = g
  sg : symmetric_positive_definite_imaginary Ω
  ker : j.ker ≤ fiber_structure g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ fiber_structure g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    schematization_data t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ affine_transform Ω a)

structure abelian_module_periodicity_structure (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (X : Ab M e ε (Fin g)) (π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ growth_condition_transcendence_degree_bounds_6 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, π (m • l) = 0
  mvpoly_eq_sum_monomials_from_support : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  implies_4 : ∀ (γ : stabilizer_of_intermediate_field M) (σ : stabilizer_of_intermediate_field K), σ.1 = γ.1 → ∀ a a' : pair_of_rational_vectors (Fin g), σ • π a = π a' → X.Φ γ a = a'
  and_of_pred : ∃ j, periodicity_data_structure A X.Ω j ∧ ∀ a, valuation_ring_structure.map A e rfl (π a) = j (replace_form a)

end lattice_reindexing_linear_maps.finite_cover_structure

end
