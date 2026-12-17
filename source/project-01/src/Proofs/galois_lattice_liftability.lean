import Proofs.lattice_sigma_structure
import Proofs.gamma_torsion_linear_action

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M L : field_structure_def} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}

structure good_data_structure_galois_lattice_torsion (X : Ab M e ε (Fin g)) (π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A) (W : Matrix n n ℂ)
    (φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (l : ℕ) : Prop where
  sc_iterate_predicate : abelian_module_periodicity_structure A X π
  sg : symmetric_positive_definite_imaginary W
  iso : structure_sigma_decomposition_and_lattice W X.Ω φ l
  mvpoly_eq_sum_monomials_from_support : ∀ x : ι → pair_of_rational_vectors (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n
  up : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n, ∀ i, π (l • φ i a) = 0

def morphism_data_spectral_diophantine_framework (ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A) (φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (γ : stabilizer_of_intermediate_field K) :
    Prop :=
  lie_algebra_slice_axioms_bundle A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (cross_term_matrix a b)) = ε (cross_term_matrix (U a) (U b))) →
    ∃ U' : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n → U' a - a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n

def trivial_action_mod_p {C : Type} [AddCommGroup C] (w : stabilizer_of_intermediate_field K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (γ : stabilizer_of_intermediate_field K), m < p → p_adic_power_condition i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end lattice_reindexing_linear_maps.finite_cover_structure

end
