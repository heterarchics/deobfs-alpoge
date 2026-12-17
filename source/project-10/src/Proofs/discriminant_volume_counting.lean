module
public import Proofs.cardinality_bound_abc

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds MeasureTheory

def volume_asymptotic_formula : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    volume (signed_discriminant_region σ 1) ≠ ⊤ ∧ 0 < unit_discriminant_volume σ ∧ unit_discriminant_volume σ ≤ 1 ∧
    ∀ X : ℝ, 0 < X → (volume (signed_discriminant_region σ X)).toReal = unit_discriminant_volume σ * X ^ ((5 : ℝ) / 6)

def tail_volume_bound_abc_discriminant_gcd_3 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 < X → X ≤ Z →
    volume {p : ℝ × ℝ | p ∈ signed_discriminant_region σ X ∧ Z < |p.1| ^ 3} ≤
      ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6))

def fiber_count_approximation : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 0 ≤ X → ∀ A : ℤ,
    {B : ℤ | 0 < σ * elliptic_curve_discriminant A B ∧ ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ X}.Finite ∧
    |(({B : ℤ | 0 < σ * elliptic_curve_discriminant A B ∧ ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
      fiber_discriminant_volume σ X A| ≤ 2

def sum_approximates_volume : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        fiber_discriminant_volume σ X A - (volume (bounded_discriminant_region σ X Z)).toReal| ≤ 4 * X ^ ((1 : ℝ) / 2)

def set_finiteness : Prop := ∀ (σ : ℤ) (X Z : ℝ), (integer_discriminant_set σ X Z).Finite

def sl2z_matrix_congruence : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |(((integer_discriminant_set σ X Z).ncard : ℕ) : ℝ) - (volume (bounded_discriminant_region σ X Z)).toReal| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + X ^ ((1 : ℝ) / 2))

def first_implication_chain_abc_discriminant_gcd : Prop := fiber_count_approximation → sum_approximates_volume → set_finiteness → sl2z_matrix_congruence

def mobius_inversion_formula_abc_discriminant_gcd : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 ≤ Z → ∀ M : ℕ, X < ((M : ℝ) + 1) ^ 12 →
    (({q : ℤ × ℤ | q ∈ integer_discriminant_set σ X Z ∧ no_high_power_divisibility q.1 q.2}.ncard : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.moebius d *
        (((integer_discriminant_set σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ)

def zeta_partial_sum_convergence_abc_discriminant_gcd_2 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / zeta_sum_10| ≤
      1 / (M : ℝ) ^ 9

def coprime_count_asymptotic_abc_discriminant_gcd_3 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 1 ≤ X →
    |(({q : ℤ × ℤ | q ∈ integer_discriminant_set σ X (X ^ 2) ∧ no_high_power_divisibility q.1 q.2}.ncard : ℕ) : ℝ) -
        unit_discriminant_volume σ / zeta_sum_10 * X ^ ((5 : ℝ) / 6)| ≤
      (512 * unit_discriminant_volume σ + 20) * X ^ ((2 : ℝ) / 3)

def second_implication_chain_abc_discriminant_gcd_2 : Prop :=
  volume_asymptotic_formula → tail_volume_bound_abc_discriminant_gcd_3 → sl2z_matrix_congruence → set_finiteness → mobius_inversion_formula_abc_discriminant_gcd →
    zeta_partial_sum_convergence_abc_discriminant_gcd_2 → coprime_count_asymptotic_abc_discriminant_gcd_3

def cardinality_upper_bound_abc_discriminant_gcd (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ 0 < σ * elliptic_curve_discriminant q.1 q.2 ∧
      ((σ * elliptic_curve_discriminant q.1 q.2 : ℤ) : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def bound_transfer_abc_discriminant_gcd_3 : Prop := ∀ C : ℕ → ℕ, cardinality_bound_with_z_parameter C → cardinality_upper_bound_abc_discriminant_gcd C

def final_deduction : Prop :=
  ∀ C : ℕ → ℕ, coprime_count_asymptotic_abc_discriminant_gcd_3 → volume_asymptotic_formula → set_finiteness → cardinality_upper_bound_abc_discriminant_gcd C →
    signed_card_asymptotic (constant_plus_param C)

end valuation_height_bounds_4.abc_discriminant_gcd
