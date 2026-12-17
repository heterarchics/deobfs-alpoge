import Proofs.abc_conjecture_formulation

section

namespace diophantine_approximation_height_bounds

open NumberField Height IsDedekindDomain Real Module

def radical_diophantine_approximation_height_bounds (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def abc_inequality (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) ^ (1 + ε)

def abc_conjecture : Prop := ∀ ε > 0, ∃ K, abc_inequality ε K

def effective_abc_conjecture : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, abc_inequality (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def normalized_varying_places_height (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def good_point_structure_auxiliary_data_good_points (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * normalized_varying_places_height x + A * (1 + log |(discr F : ℝ)|)

def uniform_bounded_height (ε : ℝ) : Prop := ∀ d, ∃ A, good_point_structure_auxiliary_data_good_points d ε A

def bounded_height_for_all_epsilon : Prop := ∀ ε > 0, uniform_bounded_height ε

def exists_computable_approximant_two_arg : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, good_point_structure_auxiliary_data_good_points d (1 / (n + 1)) (A d n)

def exists_computable_approximant_one_arg : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, good_point_structure_auxiliary_data_good_points d ε (A d)

end diophantine_approximation_height_bounds
