module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def sum_abs_norms_div_degree {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def good_reduction_set {F : Type} [Field F] [NumberField F] (n : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (valuation_log_at v j = 1 ∨ valuation_log_at v j = 2 ∨ valuation_log_at v (j - 1728) = 1)}

def bounded_valuation_set {F : Type} [Field F] [NumberField F] (n M : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -valuation_log_at v j ∧ -valuation_log_at v j < M}

def height_bound_conjecture_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (j : F) (n M : ℕ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 →
    0 < M → normalized_varying_places_height (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + sum_abs_norms_div_degree (good_reduction_set n j) +
      sum_abs_norms_div_degree (bounded_valuation_set n M j) + 2 * log 1728

def height_bound_from_small_prime_sums : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), height_bound_condition_valuation_height_bounds_5 F κ c → 0 ≤ κ →
    ∀ (j : F) (n M : ℕ) (ε : ℝ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 → 0 < M →
    sum_abs_norms_div_degree (good_reduction_set n j) + sum_abs_norms_div_degree (bounded_valuation_set n M j) ≤ ε * (ht j + 1) →
    κ * (5 / 6 + 1 / M + ε) < 1 →
    ht j ≤ (κ * (log n + ε + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + ε))

end valuation_height_bounds_4
