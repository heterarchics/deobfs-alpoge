module
public import Proofs.counting_error_bounds

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd MeasureTheory

def counting_conjecture : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V → ∀ m : ℕ, 1 ≤ m → ∀ A b : ℤ,
    |(({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * elliptic_curve_discriminant A B ∧
        ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - fiber_discriminant_volume σ V A / m| ≤ 2

def weight_function_shape : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V →
    (∀ a : ℝ, 0 ≤ fiber_discriminant_volume σ V a ∧ fiber_discriminant_volume σ V a ≤ V ^ ((1 : ℝ) / 2)) ∧
    ∃ c : ℝ, MonotoneOn (fiber_discriminant_volume σ V) (Set.Iic c) ∧ AntitoneOn (fiber_discriminant_volume σ V) (Set.Ici c)

def exponential_sum_bound_weierstrass_curve_modular_arithmetic : Prop :=
  ∀ (g : ℝ → ℝ) (M c : ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ M) → MonotoneOn g (Set.Iic c) →
    AntitoneOn g (Set.Ici c) → ∀ m : ℕ, 1 ≤ m → ∀ a l r : ℤ,
      |∑ A ∈ Finset.Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Finset.Icc l r, g A) / m| ≤ 4 * M

def bivariate_counting_conjecture : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V Z : ℝ, 1 ≤ V → V ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ,
    |(({q : ℤ × ℤ | q ∈ integer_discriminant_set σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) :
        ℝ) - unit_discriminant_volume σ * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def main_implication_chain_weierstrass_curve_modular_arithmetic : Prop :=
  counting_conjecture → weight_function_shape → exponential_sum_bound_weierstrass_curve_modular_arithmetic → sum_approximates_volume → volume_asymptotic_formula → tail_volume_bound_abc_discriminant_gcd_3 →
    set_finiteness → bivariate_counting_conjecture

def lattice_point_existence_valuation_height_bounds_5 : Prop :=
  ∀ V Z : ℝ, 0 < V → V ≤ Z → 1 ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ, ∀ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧ ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]) →
    |(S.card : ℝ) - archimedean_constant * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      16 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def main_estimate_implication : Prop := bivariate_counting_conjecture → volume_asymptotic_formula → lattice_point_existence_valuation_height_bounds_5

def moebius_function_bounds : Prop :=
  ∀ (m k l : ℕ) (φ : ℤ → ℤ → ℝ), periodic_mod_m m φ →
    ∑ a ∈ Finset.range (m * k), ∑ b ∈ Finset.range (m * l), φ a b =
      k * l * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b

def multiplicative_sum_product : Prop :=
  ∀ (m n : ℕ) (φ ψ : ℤ → ℤ → ℝ), 1 ≤ m → 1 ≤ n → m.Coprime n → periodic_mod_m m φ →
    periodic_mod_m n ψ →
    avg_function_over_range (m * n) (fun A B => φ A B * ψ A B) = avg_function_over_range m φ * avg_function_over_range n ψ

def local_density_prime_ge5 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n ≤ M →
    avg_function_over_range (p ^ M) (fun A B => indicator_prop (coprime_power_divides p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ n

def local_density_from_periodicity_weierstrass_curve_modular_arithmetic_2 : Prop := moebius_function_bounds → local_density_prime_ge5

def local_density_trivial_bound : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ i j M : ℕ, i ≤ M → j ≤ M →
    avg_function_over_range (p ^ M) (fun A B => indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p i j A B)) = 1 / (p : ℝ) ^ (i + j)

def local_density_shifted_prime_ge5 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n + 6 ≤ M →
    avg_function_over_range (p ^ M) (fun A B => indicator_prop (p_exact_divisibility_cond p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (n + 5)

def shifted_density_implication : Prop := moebius_function_bounds → local_density_prime_ge5 → local_density_shifted_prime_ge5

def local_density_small_primes_bound : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ k M : ℕ, k ≤ M →
    avg_function_over_range (p ^ M)
        (fun A B => indicator_prop (not_highly_divisible p A B ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant A B)) ≤
      (p : ℝ) ^ 12 / (p : ℝ) ^ k

def divisor_sum_euler_product : Prop :=
  ∀ (R : Type) [CommSemiring R] (g : ℕ → ℕ → R), (∀ p, g p 0 = 1) → ∀ M : ℕ, M ≠ 0 →
    ∑ n ∈ M.divisors, n.factorization.prod g =
      ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
