module
public import Proofs.valuation_rigidity_spectrum
public import Proofs.witt_verschiebung_filtration
public import Proofs.lattice_approximation_basis
public import Proofs.witt_vector_polynomials_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Core


def core_existence_implies_galois_main : Prop := is_bounded_degree_poly_eval → core_galois_main_statement

def core_implication_b : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_weighted_frobenius p K) → core_galois_main_statement → structure_full_axioms

def parametric_bound_transfer : Prop := structure_full_axioms → diophantine_approximation_height_bounds.uniform_height_bound_exists_diophantine_approximation_height_bounds

end bounded_height_framework.height_bound_implications.Core
