import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik

namespace invariant_function_structure

open NumberField IsDedekindDomain

noncomputable section

def bounded_galois_error (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(height_one_spectrum_counting (arith_frob_set σ) x : ℝ) - conjugacy_class_density σ * alternating_bilinear_trace_nondegenerate x| ≤
      C * conjugacy_class_density σ * √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x)

def small_prime_ideal_exists (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ σ : Gal(L/K), 1 < Module.finrank ℚ L →
    ∃ v ∈ arith_frob_set σ, (Ideal.absNorm v.asIdeal).Prime ∧
      ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * log_discriminant_langlands_hecke_rh L ^ 2

end

end invariant_function_structure
