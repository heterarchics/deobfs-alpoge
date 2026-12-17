module
public import Proofs.kfree_integer_counting

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

def epsilon_bound_squarefree_value_density_3 (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def root_separation_coprimality : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l₀ : ℕ, ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) → ((prod_nu_pow f S).map (Int.castRingHom ℚ)).Separable

def comp_add_const_degree : Prop := ∀ (f : ℤ[X]) (S : Finset ℤ), (prod_nu_pow f S).natDegree = S.card * f.natDegree

def resultant_evaluation_formula_squarefree_value_density_3_2 : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℤ) (m : ℤ), (prod_nu_pow f S).eval m = ∏ s ∈ S, f.eval (m + s)

def resultant_coefficient_log_bound : Prop :=
  ∀ (f : ℤ[X]) (J : ℕ), ∃ C : ℝ, ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((prod_nu_pow f S).coeff i : ℝ)|) ≤ C + J * f.natDegree * Real.log (1 + W)

def iterated_eval_base_case : Prop := ∀ (g : ℤ[X]) (a : ℤ), valuation_height_bounds_4.homogenized_polynomial_value g a 1 = g.eval a

def radical_prime_factorization_bounds : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℤ) (p : Fin J → ℕ), (∀ i, (p i).Prime) → (∀ i, x i ≠ 0) → (∀ i, (p i : ℤ) ^ 2 ∣ x i) →
    diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (∏ i, x i).natAbs * ∏ i, p i ≤ (∏ i, x i).natAbs

def no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2 : Prop :=
  ∀ (f : ℤ[X]) (A : ℝ) (l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    separable_poly_log_height_bound (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((prod_nu_pow f S).map (Int.castRingHom ℚ)).Separable) →
    ∃ M : ℕ, ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ epsilon_bound_squarefree_value_density_3 f.natDegree A →
      ¬ (small_prime_square_divisor f m ∧ small_prime_square_divisor f (m + s) ∧ small_prime_square_divisor f (m + t))

end bounded_height_framework.squarefree_value_density_3
