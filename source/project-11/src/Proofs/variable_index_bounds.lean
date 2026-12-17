import Proofs.admissible_prime_approximation

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open MvPolynomial

abbrev variable_index_type_bounds_group (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev auxiliary_index_type_bounds_group (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def zero_marker : variable_index_type_bounds_group ι φ s := Sum.inr (Sum.inl ())

def variable_entry (j : Fin s) (f : φ) (a : Fin 4) : variable_index_type_bounds_group ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def scaling_factor_bounds_group (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def small_error_bound_bounds_group (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def large_threshold_bounds_group (k : ℕ) : ℕ := 1000 * k ^ 8

def linear_factor_bounds_group (k : ℕ) : ℕ := 4 * k

def ceiling_weighted_value (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(scaling_factor_bounds_group n k : ℝ) * τ l⌉₊

def max_weight (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def homogenize_from_univariate (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (variable_index_type_bounds_group ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (zero_marker : variable_index_type_bounds_group ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def normalized_bound (n k : ℕ) : ℝ := (1 / (scaling_factor_bounds_group n k : ℝ) + small_error_bound_bounds_group k) / linear_factor_bounds_group k

def real_evaluation_map (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : variable_index_type_bounds_group ι φ s → ℝ
  | Sum.inl l => ceiling_weighted_value n k τ l * normalized_bound n k
  | Sum.inr (Sum.inl _) => normalized_bound n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (linear_factor_bounds_group k : ℝ)),
      max_weight (ceiling_weighted_value n k τ) (u j f) * normalized_bound n k,
      (1 / 4 + small_error_bound_bounds_group k) / linear_factor_bounds_group k,
      (1 / (scaling_factor_bounds_group n k : ℝ) + 2 * small_error_bound_bounds_group k) / linear_factor_bounds_group k] : Fin 4 → ℝ) a

def normalized_gamma_shift (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / linear_factor_bounds_group k

def conditional_variable_embedding (s : ℕ) (j : ℕ) (f : φ) : variable_index_type_bounds_group ι φ s :=
  if h : j < s then variable_entry ⟨j, h⟩ f 0 else zero_marker

def weighted_product_evaluation_bounds_group [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def logarithmic_threshold_count (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((scaling_factor_bounds_group n k : ℝ) * Real.log q)⌉₊

def natural_log_evaluation (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def integer_encoding_map (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    variable_index_type_bounds_group ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ natural_log_evaluation q z u j f,
      ((q : ℤ) ^ logarithmic_threshold_count n k q J * (q : ℤ) ^ (natural_log_evaluation q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ logarithmic_threshold_count n k q J * (q : ℤ) ^ (natural_log_evaluation q z u j f + 1) -
        ((q : ℤ) ^ logarithmic_threshold_count n k q J * (q : ℤ) ^ (natural_log_evaluation q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def natural_degree_map (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    variable_index_type_bounds_group ι φ s → ℕ
  | Sum.inl l => logarithmic_threshold_count n k q J * ceiling_weighted_value n k τ l
  | Sum.inr (Sum.inl _) => logarithmic_threshold_count n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![natural_log_evaluation q z u j f,
      logarithmic_threshold_count n k q J * max_weight (ceiling_weighted_value n k τ) (u j f),
      natural_log_evaluation q z u j f + 1, logarithmic_threshold_count n k q J + 1] : Fin 4 → ℕ) a

def polynomial_relation_generator (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : auxiliary_index_type_bounds_group κ φ s → MvPolynomial (variable_index_type_bounds_group ι φ s) ℤ
  | Sum.inl i => homogenize_from_univariate (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![homogenize_from_univariate (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) (u j f)) (u j f) -
        X (variable_entry j f 0) * X (variable_entry j f 1),
      X (variable_entry j f 2) * X zero_marker + X (variable_entry j f 3) * X (variable_entry j f 0) - 1] :
      Fin 2 → MvPolynomial (variable_index_type_bounds_group ι φ s) ℤ) a

end

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
