import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.theta_function_lattice_3
import Proofs.computable_function_closure
import Proofs.additive_spec_hom

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def fin_function_fin_equiv_combinatorics (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) : ℂ := relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b))

def theta_lattice_set (g r : ℕ) : Set (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ) := {y | ∃ (Ω : _) (c : ℂ), symmetric_positive_definite_imaginary Ω ∧ c ≠ 0 ∧ y = c • fin_function_fin_equiv_combinatorics r Ω}

structure monomial_map_structure (M : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r)) (ε : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ), (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (project_to_tail b' - project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 _ → 4 • (project_to_tail (π b') - project_to_tail (π b)) ∈ growth_condition_transcendence_degree_bounds_6 _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ theta_lattice_set g r, M y ∈ theta_lattice_set g r

def bounded_mv_polynomial_norm (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  symmetric_positive_definite_imaginary Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def reduction_structure_residue_map_module_structure (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := bounded_mv_polynomial_norm (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def big_o_power (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = ex (t / r ^ 2) ^ N * φ (ex (t / r ^ 2))

abbrev monomial_product_eval_multilinear_expansion_and_weighted_bounds (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def sum_is_type_fn (u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def count_ones (r : ℕ) (u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g) : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ := Complex.exp u.1 • fin_function_fin_equiv_combinatorics r (sum_is_type_fn u)

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
