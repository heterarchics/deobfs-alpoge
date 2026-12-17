module
public import Proofs.elliptic_integral_points
public import Proofs.discriminant_height_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

def integral_points_count_bound (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def scaling_height_bound_integral_point_heights_2 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F), c ≠ 0 →
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → G 0 < (elliptic_curve_integral_points a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + G (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def integral_points_field_count_bound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (elliptic_curve_integral_points a b c).encard ≤ G (finrank ℚ F + H)

def binary_form_representations_bound (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) →
    {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + H) ∧
      (G n * H ^ G n < |m| → {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G n)

def form_solutions_number_field_bound (G : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → ∀ (F : Type) [Field F] [NumberField F] (φ : F[X]) (m : F),
  squarefree_degree_n_or_n_minus_one n φ → m ≠ 0 → {p : F × F | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m}.encard ≤ G (n + finrank ℚ F)

def lift_implies_all_bounds : Prop := ∀ G G' : ℕ → ℕ, level_relation 1 G G' →
  (unconditional_height_bound_implicit_height_bound_framework G → integral_points_count_bound (G' 0) ∧ scaling_height_bound_integral_point_heights_2 G' ∧ binary_form_representations_bound G') ∧
    (degree_constrained_height_bound G → integral_points_field_count_bound G') ∧ (zero_set_cardinality_bound_heights_valuations_kahler G → form_solutions_number_field_bound G')

def point_height_inequality : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ht x + ht y ≤ 100 * (1 + ht a + ht b + normalized_log_height_integral_point_heights a b x) ∧
      ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ 100 * (1 + normalized_log_height_integral_point_heights a b x)

def small_height_point_existence : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), general_height_bound_framework N Q err →
  ∀ (k : ℕ) (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), Q (10 ^ 4 * (k + 1)) (finrank ℚ F) →
    c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
    (2 * N (10 ^ 4 * (k + 1)) + 20 : ℕ) < T.encard → ∃ p ∈ T, normalized_log_height_integral_point_heights a b p.1 ≤ (ht a + ht b + ht c) / (k + 1) +
      2 * max 0 (err (10 ^ 4 * (k + 1)) (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + 10

def resultant_divisibility_bound (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ),
  squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ G n * H ^ G n ∧
    ∀ x y : ℤ, (IsCoprime x y → ∀ q : ℤ, q ∣ homogeneous_form_eval_integral_point_heights (n - 1) φ.derivative x y →
      q ∣ homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ G n * H ^ G n *
      max |homogeneous_form_eval_integral_point_heights (n - 1) φ.derivative x y| |homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * φ.derivative) x y|

def large_set_small_solution (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (r : ℕ) (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → G (n + r) < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ G (n + r) * H ^ G (n + r) * |m|

def main_conjunction_integral_point_heights : Prop := valuation_bounds_on_elliptic_points → height_properties_and_invariance → point_height_inequality → small_height_point_existence
def lift_integral_points_transfer : Prop := height_properties_and_invariance → point_height_inequality → small_height_point_existence → ∀ G G' : ℕ → ℕ, Lift G G' →
  discriminant_and_height_bound G → unconditional_height_bound_implicit_height_bound_framework G → integral_points_count_bound (G' 0) ∧ scaling_height_bound_integral_point_heights_2 G'
def lift_field_integral_points_transfer : Prop := height_properties_and_invariance → point_height_inequality → small_height_point_existence → ∀ G G' : ℕ → ℕ, Lift G G' →
  discriminant_and_height_bound G → degree_constrained_height_bound G → integral_points_field_count_bound G'
def lift_resultant_bound_transfer_integral_point_heights_2 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → resultant_divisibility_bound G'
def lift_preserves_minimal_polynomial_property_integral_point_heights_2 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → resultant_divisibility_bound G → unconditional_height_bound_implicit_height_bound_framework G → large_set_small_solution G'
def lift_preserves_property_forward : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → large_set_small_solution G → binary_form_representations_bound G'
def lift_preserves_property_with_hypotheses : Prop := existence_of_derivation_extension → hahn_order_valuation_subrings → ∀ G G' : ℕ → ℕ, Lift G G' → zero_set_cardinality_bound_heights_valuations_kahler G →
  form_solutions_number_field_bound G'

end valuation_height_bounds_4.Integral
