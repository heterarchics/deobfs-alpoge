module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

def gen_bound_four_g_plus_one_pow_four (g : ℕ) : ℕ := (4 * (g + 1)) ^ 4

def height_pred_closed_under_add_mul_heights_valuations_kahler_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (g : ℕ) (H : ℝ) (a b : K), homogeneous_eval_membership_relation F t y g H a → homogeneous_eval_membership_relation F t y g H b →
    homogeneous_eval_membership_relation F t y (gen_bound_four_g_plus_one_pow_four g) (gen_bound_four_g_plus_one_pow_four g * (1 + H)) (a + b) ∧
      homogeneous_eval_membership_relation F t y (gen_bound_four_g_plus_one_pow_four g) (gen_bound_four_g_plus_one_pow_four g * (1 + H)) (a * b)

def height_pred_closed_under_inverse : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ) (a : K), entropy_axioms_full P t y → bounded_bivariate_polynomial P g → bounded_level_bound P ≤ H →
    homogeneous_eval_membership_relation F t y g H a → homogeneous_eval_membership_relation F t y (gen_bound_four_g_plus_one_pow_four g) (gen_bound_four_g_plus_one_pow_four g * (1 + H)) a⁻¹

def height_pred_closed_under_derivation : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a : K), entropy_axioms_full P t y → D t = 1 →
    bounded_bivariate_polynomial P g → bounded_level_bound P ≤ H → homogeneous_eval_membership_relation F t y g H a →
      homogeneous_eval_membership_relation F t y (gen_bound_four_g_plus_one_pow_four^[3] (g + 1)) (gen_bound_four_g_plus_one_pow_four^[3] (g + 1) * (1 + H)) (D a)

def transcendental_element_degree_bound_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), entropy_axioms_full P t y → bounded_bivariate_polynomial P g → homogeneous_eval_membership_relation F t y g H a →
    Transcendental F a → FiniteDimensional F⟮a⟯ K ∧ finrank F⟮a⟯ K ≤ 2 * (g + 1) ^ 3

def bounded_exceptional_valuations_count : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), entropy_axioms_full P t y → bounded_bivariate_polynomial P g → homogeneous_eval_membership_relation F t y g H a →
    {O : upper_range_set F K | ¬ (a ∈ O.1 ∧ ht (valuation_apply_x O a) ≤
      gen_bound_four_g_plus_one_pow_four g * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y)))}.encard ≤ gen_bound_four_g_plus_one_pow_four g

def vanishing_valuations_count_bound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), entropy_axioms_full P t y → bounded_bivariate_polynomial P g → homogeneous_eval_membership_relation F t y g H a →
    a ≠ 0 → {O : upper_range_set F K | valuation_apply_x O a = 0}.encard ≤ 4 * (g + 1) ^ 3

def large_height_valuations_count_bound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a b : K), entropy_axioms_full P t y →
    D t = 1 → bounded_bivariate_polynomial P g → bounded_level_bound P ≤ H → homogeneous_eval_membership_relation F t y g H a → homogeneous_eval_membership_relation F t y g H b → D a ≠ 0 →
      {O : upper_range_set F K | (gen_bound_four_g_plus_one_pow_four^[2] g : ℝ) * (1 + H + ht (valuation_apply_x O a)) <
        ht (valuation_apply_x O b)}.encard ≤ gen_bound_four_g_plus_one_pow_four^[2] g

def non_stable_valuations_count_bound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ), entropy_axioms_full P t y → D t = 1 → bounded_bivariate_polynomial P g →
    {O : upper_range_set F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ gen_bound_four_g_plus_one_pow_four g

def height_closure_chain : Prop := height_pred_closed_under_add_mul_heights_valuations_kahler_3 → height_pred_closed_under_inverse → height_pred_closed_under_derivation
def main_to_exceptional_valuations : Prop := ultrafilter_limit_field_axioms → bounded_exceptional_valuations_count
def main_degree_to_vanishing_valuations : Prop := ultrafilter_limit_field_axioms → transcendental_element_degree_bound_heights_valuations_kahler → vanishing_valuations_count_bound
def main_degree_to_large_height_valuations : Prop := ultrafilter_limit_field_axioms → transcendental_element_degree_bound_heights_valuations_kahler → large_height_valuations_count_bound
def dual_uniqueness_galois_implies_valuation_bounds : Prop := ultrafilter_limit_field_axioms → vanishing_valuations_count_bound → non_stable_valuations_count_bound

def lift_preserves_height_predicate_property : Prop := height_pred_closed_under_add_mul_heights_valuations_kahler_3 → height_pred_closed_under_inverse → height_pred_closed_under_derivation → bounded_exceptional_valuations_count →
  vanishing_valuations_count_bound → large_height_valuations_count_bound → non_stable_valuations_count_bound → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G'

end valuation_height_bounds_4.heights_valuations_kahler
