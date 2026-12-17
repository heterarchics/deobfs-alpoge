module
public import Proofs.variable_type_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure.decomposition_data_divisor_weight_renamings

open MvPolynomial NumberField Height Module bounded_height_framework_2.height_bound_conjectures bounded_height_framework_2.V.primcodable_structure

def card_bound_property : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, bounded_height_number_field_conditions s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (affine_cover_data_vanishing_ideal_cone_geometry k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, bounded_height_number_field_conditions g (lift_edge_polynomial (n := n) T E i)

def existence_of_solution_variable_type_construction : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), jacobian_nondegeneracy_algebraic_independence_bounding T E ρ → ∃ v, trivial_square_zero_spec (lift_edge_polynomial T E) (eval_total_var T ρ x) v

def solution_formula_property : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : variable_type_sum k n T → affine_cover_data_vanishing_ideal_cone_geometry k n T → L), jacobian_nondegeneracy_algebraic_independence_bounding T E ρ →
    trivial_square_zero_spec (lift_edge_polynomial T E) (eval_total_var T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      cauchy_determinant (eval_total_var T ρ x) v (map_sum_to_total T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - cons_zero_extend ρ (a i))⁻¹

def height_bound_property_variable_type_construction : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (eval_total_var T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + sum_log_heights ρ) + n * (k + 2) * finrank ℚ L

end bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure.decomposition_data_divisor_weight_renamings
