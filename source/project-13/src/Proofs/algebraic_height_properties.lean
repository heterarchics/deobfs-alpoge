import Proofs.monomial_system_indices

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def normalized_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def ideal_log_norm_sum {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def height_axioms_prop_algebraic_height_and_house_bound_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  log_house (x * y) ≤ log_house x + log_house y ∧ log_house (x + y) ≤ max (log_house x) (log_house y) + 1 ∧ log_house (-x) = log_house x ∧ 0 ≤ log_house x ∧
  (y ≠ 0 → log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y) ∧
  (x ≠ 0 → 0 ≤ normalized_norm x ∧ normalized_norm x ≤ finrank ℚ F * log_house x) ∧
      (x ≠ 0 → y ≠ 0 → normalized_norm (x * y) = normalized_norm x + normalized_norm y) ∧
  ∀ n : ℤ, log_house (n : 𝓞 F) = negation_vector n ∧ normalized_norm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def height_log_norm_identity : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    normalized_norm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def ideal_factorization_bound_algebraic_height_and_house_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - ideal_log_norm_sum I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def good_curve_structure : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  diophantine_approximation_height_bounds.ht (y + 1) ≤ diophantine_approximation_height_bounds.ht y + Real.log 2 ∧ diophantine_approximation_height_bounds.ht (2 * y) ≤ diophantine_approximation_height_bounds.ht y + Real.log 2 ∧
  diophantine_approximation_height_bounds.ht y⁻¹ = diophantine_approximation_height_bounds.ht y ∧ diophantine_approximation_height_bounds.ht (y ^ 2) = 2 * diophantine_approximation_height_bounds.ht y ∧ diophantine_approximation_height_bounds.ht (-y) = diophantine_approximation_height_bounds.ht y

end bounded_height_framework.F
