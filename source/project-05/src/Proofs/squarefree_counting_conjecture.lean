module
public import Proofs.resultant_height_bounds_2
public import Proofs.squarefree_sieve_density
public import Proofs.root_density_singular_series

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

def uniform_batier_prop : Prop := ∀ n t : ℕ, 2 ≤ n → ∃ A : ℝ, 0 ≤ A ∧ separable_poly_log_height_bound n (1 / ((t : ℝ) + 1)) A

def separable_counting_conjecture : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → dirichlet_series_root_count f k = valuation_height_bounds_4.squarefree_value_density.singular_series_univariate f k

def squarefree_iff_x : Prop := ∀ n : ℤ, Squarefree n ↔ k_free_integer 2 n

def kfree_count_constant_polynomial : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 → ∀ k : ℕ, 2 ≤ k → ∀ X : ℕ,
    (count_kfree_evals f k X : ℝ) = dirichlet_series_root_count f k * X

def squarefree_basic_lemmas : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 →
    (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def local_condition_implies : Prop :=
  ∀ f : ℤ[X], (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) → locally_squarefree_mod_primes f

def uniform_height_bound_conjecture_squarefree_value_density_3 : Prop :=
  uniform_batier_prop → ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * valuation_height_bounds_4.homogenized_polynomial_value f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤
          H ^ A * (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ)

def uniform_implies_main : Prop := uniform_batier_prop → valuation_height_bounds_4.three_ideal_height_bound

end bounded_height_framework.squarefree_value_density_3
