module
public import Proofs.siegel_lemma_height_bounds
public import Proofs.mahler_measure_bound
public import Proofs.height_bound_definitions
public import Proofs.height_bound_inequalities
public import Proofs.height_product_formula_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def computability_prop : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => recursive_degree_bound_height_and_lattice_definitions_2 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def computable_4ary_to_curried_3ary : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => complexity_bound_formula_height_and_lattice_definitions (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def computable_3ary_curried_via_index_formula : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => index_formula (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def computable_3ary_curried_via_bound_shifted : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => bound_A_shifted (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def computable_3ary_pair_and_unary_reduction : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => auxiliary_bound_A_height_and_lattice_definitions (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => auxiliary_bound_B_height_and_lattice_definitions (fun n d t => A (n, d, t)) n

def computable_3ary_with_weighted_combination : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (supported_by_K_only : ℕ → ℕ), Computable A → Computable supported_by_K_only →
    Computable fun p : ℕ × ℕ × ℕ => explicit_constant_formula_height_and_lattice_definitions (fun n d t => A (n, d, t)) supported_by_K_only p.1 p.2.1 p.2.2

def property_implies_height_and_lattice_definitions : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, computable_bound_family A → linear_forms_log_bound A

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
