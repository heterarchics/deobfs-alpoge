import Proofs.bounded_height_covering

namespace bounded_height_framework.E.weak_weight_structure
open NumberField IsDedekindDomain

def coprime_log_identity : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → diophantine_approximation_height_bounds.ht ((a : ℚ) / c) = Real.log c

def prime_ideal_valuation_characterization_primitive_recursive_computability_2 : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def abs_norm_injective_on_height_one : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def coprime_log_inequality_primitive_recursive_computability : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    diophantine_approximation_height_bounds.normalized_varying_places_height ((a : ℚ) / c) ≤ Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c))

def conditional_coprime_log_inequality_prop : Prop := prime_ideal_valuation_characterization_primitive_recursive_computability_2 → abs_norm_injective_on_height_one → coprime_log_inequality_primitive_recursive_computability

def monotone_in_threshold_prop : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → diophantine_approximation_height_bounds.cone_small_valuation d ε A → diophantine_approximation_height_bounds.cone_small_valuation d ε A'

def exponential_bound_from_coprime_prop : Prop :=
  coprime_log_identity → coprime_log_inequality_primitive_recursive_computability → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → diophantine_approximation_height_bounds.cone_small_valuation 1 ε A → diophantine_approximation_height_bounds.abc_inequality ε ((3 ^ A : ℕ) : ℝ)

end bounded_height_framework.E.weak_weight_structure
