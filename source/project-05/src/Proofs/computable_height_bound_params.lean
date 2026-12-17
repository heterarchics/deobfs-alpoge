module
public import Proofs.height_approximation_conditions
public import Proofs.resultant_separability

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_value_density_3

def exponential_bound_param (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def linear_bound_param (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def composite_bound_param_computable_height_bound_parameters (r H A : ℕ) : ℕ := linear_bound_param (2 * H + 2) (exponential_bound_param r H A)

def root_norm_le_coeff_bound : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ (H : ℝ) + 1

def separable_discriminant_shift : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (f.map (Int.castRingHom ℚ)).Separable → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ((2 * H + 2 : ℕ) : ℤ) < |s - t|) → ((prod_nu_pow f S).map (Int.castRingHom ℚ)).Separable

def coefficient_majorant_polynomials : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((prod_nu_pow f S).coeff i : ℝ)|) ≤
      J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W)

def auxiliary_quantity_lower_bound : Prop :=
  ∀ r H A : ℕ, 1 ≤ r →
    2 * ((A : ℝ) * (1 + 3 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 3 * r * Real.log 2)) <
        Real.log (exponential_bound_param r H A) ∧
      12 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 12 * r * Real.log 3 + 1 < Real.log (exponential_bound_param r H A)

def evaluation_logarithmic_bounds : Prop :=
  ∀ (f : ℤ[X]) (H A l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    separable_poly_log_height_bound (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((prod_nu_pow f S).map (Int.castRingHom ℚ)).Separable) →
    ∀ m s t : ℕ, exponential_bound_param f.natDegree H A ≤ m → l₀ < s → s + l₀ < t →
      (t : ℝ) ≤ (m : ℝ) ^ epsilon_bound_squarefree_value_density_3 f.natDegree A → ¬ (small_prime_square_divisor f m ∧ small_prime_square_divisor f (m + s) ∧ small_prime_square_divisor f (m + t))

open scoped Classical in
def cardinality_bound_from_gap_condition_computable_height_bound_parameters_3 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ (linear_bound_param l₀ M : ℝ) * (X : ℝ) ^ (1 - η)

def main_conjunction : Prop := height_bound_condition_computable_height_bound_parameters composite_bound_param_computable_height_bound_parameters

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
