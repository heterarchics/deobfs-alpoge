module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
open MvPolynomial

def tower_function_power_four_g_plus_one (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def tower_function_power_eight_g_plus_one (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def height_bound_existence_property_bounded_complexity_framework : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (x : E.K), bounded_dependence_with_constant g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), bounded_height_number_field_structure g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, bounded_height_number_field_structure (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def coefficient_divisibility_mod_remainder : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, bounded_height_number_field_structure g (W.coeff i)) → ∀ j, bounded_height_number_field_structure ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def pigeonhole_linear_dependence : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, bounded_height_number_field_structure s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def ball_containment_and_tower_bounds : Prop := coefficient_divisibility_mod_remainder → pigeonhole_linear_dependence →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, bounded_height_number_field_structure g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, bounded_height_number_field_structure (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → bounded_algebraic_dependence (tower_function_power_eight_g_plus_one g) z

def growth_rate_dominance : Prop := ∀ G G', Lift G G' → ∀ g, tower_function_power_eight_g_plus_one g ≤ G' g

def main_theorem_hypothesis_chain_bounded_complexity_framework : Prop := height_bound_existence_property_bounded_complexity_framework → coefficient_divisibility_mod_remainder → pigeonhole_linear_dependence → ball_containment_and_tower_bounds → growth_rate_dominance → universal_sum_bound

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
