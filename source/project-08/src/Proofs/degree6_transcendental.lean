module
public import Proofs.complexity_bound_helpers

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Polynomial valuation_height_bounds_4.heights_valuations_kahler

def squarefree_degree2_transcendental_extension : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → 0 < f.natDegree → entropy_axioms_full (X ^ 2 - C f) t y → transcendental_extension_with_trivial_residues_heights_valuations_kahler k K

def degree6_squarefree_valuation_conditions : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → y ^ 2 = aeval t f → y ≠ 0 →
      kaehler_differential_condition_heights_valuations_kahler k t y⁻¹ ∧ kaehler_differential_condition_heights_valuations_kahler k t (t * y⁻¹)

def degree6_combined_transcendental_and_rank_bound : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → entropy_axioms_full (X ^ 2 - C f) t y → transcendental_extension_with_trivial_residues_heights_valuations_kahler k K ∧ 2 ≤ complexity_degree k K

def main_implication_chain_quadratic_field_height_bounds_2 : Prop :=
  integral_basis_existence_heights_valuations_kahler_3 → basis_properties_conjecture → squarefree_degree2_transcendental_extension → degree6_squarefree_valuation_conditions → degree6_combined_transcendental_and_rank_bound

def collatz_from_degree6_hypotheses : Prop :=
  existence_of_special_pair → degree6_combined_transcendental_and_rank_bound → ∀ G : ℕ → ℕ, zero_set_cardinality_bound_heights_valuations_kahler G → squarefree_degree6_root_bound (G 7)

end valuation_height_bounds_4.quadratic_field_height_bounds
