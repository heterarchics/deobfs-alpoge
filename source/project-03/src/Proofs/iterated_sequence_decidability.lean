module
public import Proofs.nonnegativity_thresholds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def iterate_step_height_and_lattice_definitions (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def iterate_head_value (a init : List ℤ) (m : ℕ) : ℤ := ((iterate_step_height_and_lattice_definitions a)^[m] init).headD 0

def max_nat_abs_bound (a init : List ℤ) : ℕ := ((a ++ init).map Int.natAbs).foldr max 0

def valid_polynomial_input (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (characteristic_polynomial_height_and_lattice_definitions fun i : Fin a.length => a.get i).Separable ∧
    (characteristic_polynomial_height_and_lattice_definitions fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def decidability_with_computable_oracle_height_and_lattice_definitions_3 : Prop :=
  infinite_place_bound_computable → ∀ C : ℕ × ℕ → ℕ, Computable C → uniform_discriminant_bound_height_and_lattice_definitions_3 (fun n d => C (n, d)) →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, valid_polynomial_input a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ iterate_head_value a init m)

def decidability_with_computable_pair_height_and_lattice_definitions_2 : Prop :=
  ∀ N : ℕ → ℕ → ℕ, Computable₂ N → finite_nonnegativity_property N →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, valid_polynomial_input a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ iterate_head_value a init m)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
