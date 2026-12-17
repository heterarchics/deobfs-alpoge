module
public import Proofs.diophantine_approx_bound_5
public import Proofs.naive_height_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_bound_conjectures

open NumberField Height IsDedekindDomain Real Module Polynomial bounded_height_framework_2.height_valuation_decomposition

def main_multivariable_approximation (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)

def adjusted_density_condition (N s : ℕ) : Prop := if N ∣ s then main_multivariable_approximation N (s - 1) else main_multivariable_approximation N s

def nth_power_locus {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}

def uniform_bounded_n_power_locus : Prop :=
  ∀ N s d : ℕ, adjusted_density_condition N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (nth_power_locus N f).encard ≤ B

section Roots

variable {L : Type} [Field L] {k : ℕ}

def cons_zero_extend (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ

def good_tuple_condition_height_bound_conjectures_2 (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (cons_zero_extend ρ)

def prod_x_minus_elements (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - cons_zero_extend ρ a)

def vandermonde_like_product (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - cons_zero_extend ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - cons_zero_extend ρ p.1)⁻¹ - (x - cons_zero_extend ρ p.2)⁻¹)

variable [NumberField L]

def log_height_of_inverses (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - cons_zero_extend ρ a)⁻¹

def sum_log_heights (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)

def separating_valuations_height_bound_conjectures_2 (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ local_deficiency v (cons_zero_extend ρ a - cons_zero_extend ρ b) ≠ 0}

def nonvanishing_set_of_rho (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, local_deficiency v (x - cons_zero_extend ρ a) ≠ 0}

def sum_of_weights_over_set (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, mean_log_abs_norm v

end Roots

def bounded_finite_set_property_height_bound_conjectures_2 (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, prod_x_minus_elements ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * prod_x_minus_elements ρ x) →
      X.card ≤ B

def matrix_split_data (N k e : ℕ) : Prop := ∃ B : ℕ, bounded_finite_set_property_height_bound_conjectures_2 N k e B

def bounded_set_with_height_condition (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ →
    ∀ (x₀ : L) (Y : Finset L), prod_x_minus_elements ρ x₀ ≠ 0 →
      (∀ x ∈ Y, prod_x_minus_elements ρ x ≠ 0 ∧ (∃ z : L, z ^ N * prod_x_minus_elements ρ x₀ = prod_x_minus_elements ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + sum_log_heights ρ + e)) →
      Y.card ≤ B

end bounded_height_framework_2.height_bound_conjectures
