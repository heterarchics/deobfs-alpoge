module
public import Proofs.parametrized_height_bounds_2

@[expose] public section

namespace bounded_height_framework_2.V.bounded_height_number_field_conditions.uniform_filtration_lift_structure

open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework_2.V.primcodable_structure

def bound_formula_d_b (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def shifted_count_evaluation (G : ℕ → ℕ) : ℕ → ℕ := iterated_99_composition (iterated_99_composition^[3] G)

def ninety_nine_iterate (G : ℕ → ℕ) : ℕ → ℕ := (shifted_count_evaluation G)^[99]

def linear_bound_expression (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def exponential_bound_expression (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (bound_formula_d_b d (linear_bound_expression E g d Δ B) + 1) ^ (g + 1)

def iterated_exponential_bound_lift_preserves_height_bound_2 (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := exponential_bound_expression (ninety_nine_iterate G) g d Δ B

def bounded_finite_set_property_lift_preserves_height_bound_2 (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : affine_cover_data_matrix_quadratic_forms.abelian_variety_data P m 0 f),
    pair_good_condition g P T → construction_good_condition g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, bounded_rational_expression g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | zero_preserving_map P.x y ∧ ¬ has_small_degree_annihilator (E g) (y ∘ T) ∧ P.defect_sum y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | zero_preserving_map P.x y ∧ ¬ has_small_degree_annihilator (E g) (y ∘ T) ∧ P.defect_sum y ≤ B}.ncard ≤
        K g d Δ B

end bounded_height_framework_2.V.bounded_height_number_field_conditions.uniform_filtration_lift_structure
