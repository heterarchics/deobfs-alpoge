import Proofs.minkowski_reduced_basis

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField MvPolynomial Module IsDedekindDomain

def approximation_by_surjective_eval {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) →
    ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ

def m3_bound_coefficient (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F)

def different_radical_ideal (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical

def divisibility_ideal_closure_properties : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, approximation_by_surjective_eval m (c : R)) ∧
  (∀ x y : R, approximation_by_surjective_eval m x → approximation_by_surjective_eval m y → approximation_by_surjective_eval m (x + y) ∧ approximation_by_surjective_eval m (x - y) ∧ approximation_by_surjective_eval m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → approximation_by_surjective_eval m x → approximation_by_surjective_eval m' x

def different_kahler_vanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0

def different_ideal_power_divisibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  approximation_by_surjective_eval m (δ ^ m ^ 3 * x)

def kahler_zero_implies_two_div : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 → approximation_by_surjective_eval 2 x

def kahler_differential_ideal_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ different_radical_ideal F → ¬ v.asIdeal ^ (e + 1) ∣ different_radical_ideal F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) →
  KaehlerDifferential.D ℤ (𝓞 F) x = 0

end bounded_height_framework.algebraic_number_theory_minkowski
