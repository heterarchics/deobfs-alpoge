import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.eigenvalue_quotient_action
import Proofs.theta_function_lattice_3
import Proofs.computable_function_closure
import Proofs.additive_spec_hom

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure quadratic_fourier_condition (E : ℚ → k) (θ : pair_of_rational_vectors n → k) : Prop where
  left_mult_conjugation : theta_function_axiomatization 2 E θ
  differentiable_division_holds : ∀ a : Fin 4 → pair_of_rational_vectors n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : extended_index_type_sieve_bilinear_intersection_axioms n 2, E (cross_term_matrix (project_to_tail b) (∑ j, a j)) * ∏ i, θ (a i + project_to_tail b)

def dyadic_divisibility (a : pair_of_rational_vectors n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ growth_condition_transcendence_degree_bounds_6 n

def multiplicative_submultiplicative (θ : pair_of_rational_vectors n → k) : Prop := ∀ a, dyadic_divisibility a → ∃ b, 2 • b ∈ growth_condition_transcendence_degree_bounds_6 n ∧ θ (a + b) ≠ 0

def homogeneous_prime_annihilator (E : ℚ → k) (θ θ' : pair_of_rational_vectors n → k) (a a' : pair_of_rational_vectors n) : Prop :=
  ∃ c : k, c ≠ 0 ∧ theta_term_vanishing_ideal_cone_geometry 4 E θ a = c • theta_term_vanishing_ideal_cone_geometry 4 E θ' a'

def bounded_matrix_structure (P : extended_index_type_sieve_bilinear_intersection_axioms n r → Prop) : Prop := ∀ b : extended_index_type_sieve_bilinear_intersection_axioms n r, ∃ b', 4 • (project_to_tail b' - project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 n ∧ P b'

def dynamical_system_structure {R : Type} [CommRing R] (e : R →+* ℂ) (y : extended_index_type_sieve_bilinear_intersection_axioms n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ symmetric_positive_definite_imaginary Ω ∧ ∀ b, relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) = c * e (y b)

def full_data_transcendence_bounded_freeness {p : ℕ} [Fact p.Prime] (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (y : extended_index_type_sieve_bilinear_intersection_axioms n r → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  bounded_matrix_structure fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

def split_matrix_action (A : Matrix (n ⊕ n) (n ⊕ n) ℤ) (a : pair_of_rational_vectors n) : pair_of_rational_vectors n :=
  (fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inl i),
    fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inr i))

section
variable {l : ℕ} (m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) (f : Fin l → Fin g → ℤ)

def quadratic_form_entry (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def row (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with quadratic_form_entry m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def bezout_coprime_data (ζ : k) (D : ℕ) (N : ℕ∞) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) → ∑ m, x m * ∏ j, y (m j) = 0

def index_reindexing_map (g r : ℕ) : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end lattice_reindexing_linear_maps.K

end
