module
public import Proofs.collinear_cospherical_decomposition_2

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField IsDedekindDomain Module Real diophantine_approximation_height_bounds
open valuation_height_bounds_4.mordell_heights_and_laurent_derivatives valuation_height_bounds_4.collinear_cospherical_decomposition

def height_bound_triple_transform : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
    ht z ≤ ht (row_update_pair a b c z) + 4 * (1 + ht a + ht b + ht c)

def mobius_transform_preserves_structure : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
    a ≠ b → a ≠ c → b ≠ c → Set.InjOn (row_update_pair a b c) {c}ᶜ ∧
      (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
        row_update_pair (row_update_pair a b c a') (row_update_pair a b c b') (row_update_pair a b c c') (row_update_pair a b c z) =
          row_update_pair a' b' c' z) ∧
      (a ∈ S → b ∈ S → c ∈ S → is_square_conjugate_pair σ S → is_square_conjugate_pair σ (row_update_pair a b c '' (S \ {c}))) ∧
      ∀ B, bounded_quadratic_roots σ S B → bounded_quadratic_roots σ (row_update_pair a b c '' (S \ {c})) B

def house_and_integral_denominator_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), house x ≤ Height.mulHeight₁ x ∧
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ (D : ℝ) ≤ Height.mulHeight₁ x

def polynomial_evaluation_height_bound_quadratic_field_height_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : MvPolynomial (Fin 2) ℤ) (a : ℕ) (L : ℝ) (z w : K),
    1 ≤ L → (∀ i, P.degreeOf i ≤ a) → (∀ μ, |(P.coeff μ : ℝ)| ≤ L) →
      ht (MvPolynomial.aeval ![z, w] P) ≤ a * (ht z + ht w) + log (((a : ℝ) + 1) ^ 2 * L)

def auxiliary_polynomial_existence_quadratic_field_height_bounds : Prop :=
  ∀ a M : ℕ, 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧
        (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
        ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 12 * a * (ht z + J) + (4 * a + 1)

def auxiliary_poly_implication : Prop := house_and_integral_denominator_bound → polynomial_evaluation_height_bound_quadratic_field_height_bounds → auxiliary_polynomial_existence_quadratic_field_height_bounds

def discriminant_height_bound_quadratic_field_height_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), finrank ℚ K = 2 → (∀ q : ℚ, x ≠ q) →
    log |(discr K : ℝ)| ≤ 8 * ht x + 2

def discriminant_bound_implication_quadratic_field_height_bounds : Prop := house_and_integral_denominator_bound → discriminant_height_bound_quadratic_field_height_bounds

def cardinality_bound_function (j : ℕ) : ℕ := 30 * 9 ^ (7 * j)

def bounded_height_cardinality : Prop :=
  ∀ (j : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    {z : K | ht z ≤ j}.encard ≤ cardinality_bound_function j

def cardinality_bound_implication : Prop := house_and_integral_denominator_bound → bounded_height_cardinality

def auxiliary_polynomial_evaluation_bound (N k d t n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, distinct_nonzero_tuple e →
    ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → MvPolynomial.eval x G ≠ 0 →
        ∑ i, normalized_log_height_height_bounds_special_sets (inverse_differences e (x i)) ≤ extended_height_sum e x +
          1 / ((t : ℝ) + 1) * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) + (log |(discr L : ℝ)| / d + C)

def eval_bound_existence_quadratic_field_height_bounds_3 : Prop :=
  auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c → ∀ N k d t : ℕ, ∃ n C : ℕ, auxiliary_polynomial_evaluation_bound N k d t n C

def evaluation_difference_bound_quadratic_field_height_bounds : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e e' : Fin N → L) (x : Fin k → L),
    distinct_nonzero_tuple e → distinct_nonzero_tuple e' → (∀ i a, x i ≠ e a) →
      extended_height_sum e x ≤ bad_height_sum e + bad_height_sum e' +
          ∑ i, (normalized_log_height_height_bounds_special_sets (inverse_differences e (x i)) - defect_at_b e e' (x i)) ∧
        normalized_log_height_height_bounds_special_sets (prepend_one_append e x) ≤ sum_of_heights_height_bounds_special_sets e + ∑ i, ht (x i)

def sum_bound_linear : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L), distinct_nonzero_tuple e →
    bad_height_sum e ≤ (4 * N + 2) * sum_of_heights_height_bounds_special_sets e + 2 * N ^ 2

def element_separation_bound (M d t R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K), finrank ℚ K = d →
    distinct_nonzero_tuple e → distinct_nonzero_tuple e' → R < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      defect_at_b e e' x ≤ 1 / ((t : ℝ) + 1) *
        (ht x + sum_of_heights_height_bounds_special_sets e + sum_of_heights_height_bounds_special_sets e' + log |(discr K : ℝ)|) + C

def lift_preserves_separation : Prop :=
  evaluation_difference_bound_quadratic_field_height_bounds → sum_bound_linear → ∀ M d t n C : ℕ,
    auxiliary_polynomial_evaluation_bound M ((4 * M + 3) * (t + 1)) d t n C →
      element_separation_bound M d t (n + M) (4 * M ^ 2 + C)

def sparse_exceptional_set_polynomial (B M n R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (e : Fin M → K) (J : ℝ),
    finrank ℚ K = 2 → is_square_conjugate_pair σ S → bounded_quadratic_roots σ S B → distinct_nonzero_tuple e → (∀ i, e i ∈ S) →
      1 ≤ J → (∀ i, ht (e i) ≤ J) →
        ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
          {z ∈ S | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧
            ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              ht (row_update_pair (e a) (e b) (e c) z) ≤ (ht z + J) / 68 + C)}.encard ≤ R

def sparse_set_implication : Prop :=
  auxiliary_polynomial_existence_quadratic_field_height_bounds → polynomial_nonvanishing_height → mobius_height_inequality → discriminant_height_bound_quadratic_field_height_bounds → ∀ B m t R C : ℕ,
    B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → element_separation_bound (m ^ 2) 2 t R C →
      sparse_exceptional_set_polynomial B (m ^ 2) (2 * m) R (C + 10)

def triple_with_polynomial_bound (B n N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    is_square_conjugate_pair σ S → bounded_quadratic_roots σ S B → N < S.encard →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
        (∀ i, P.degreeOf i ≤ n) ∧
        {z ∈ row_update_pair a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def bound_expression_mrc (M R C : ℕ) : ℕ := R + M ^ 4 + cardinality_bound_function (138 * C + 136) + M + 3

def main_conjecture : Prop :=
  height_bound_triple_transform → mobius_transform_preserves_structure → bounded_height_cardinality → ∀ B M n R C : ℕ,
    sparse_exceptional_set_polynomial B M n R C → triple_with_polynomial_bound B n (bound_expression_mrc M R C)

end valuation_height_bounds_4.quadratic_field_height_bounds
