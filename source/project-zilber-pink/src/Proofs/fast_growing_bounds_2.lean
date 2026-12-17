import Proofs.fast_growing_bounds_algebraic_2
import Proofs.lie_algebra_data

set_option autoImplicit false
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic

def rational_bounded_by (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ s ∧ q.den ≤ s

def coefficients_bounded_by_fast_growing_bounds_algebraic {n g m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ} (c : automorphic_forms_lie_algebra.group_action_separation_structure L J₀ g m) (s : ℕ) : Prop :=
  g ≤ s ∧ m ≤ s ∧ (∀ i a b, rational_bounded_by s (c.ρ i a b)) ∧ ∀ k a b, rational_bounded_by s (c.z k a b)

def main_growth_bound_statement_fast_growing_bounds_algebraic : Prop := ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s g m : ℕ)
  (c : automorphic_forms_lie_algebra.group_action_separation_structure L J₀ g m), J₀ ∈ special_mu_set L → choice_admissibility L s → witt_eval2_map_commute L J₀ Γ s → coefficients_bounded_by_fast_growing_bounds_algebraic c s → (∃ J ∈ affine_set L J₀, ∀ i, |J i| ≤ s) →
    bounded_finiteness_of_irreducible_components L J₀ Γ fun δ => ack 12 (δ + s + 1)

end fast_growing_bounds_algebraic
