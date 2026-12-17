module
public import Proofs.elliptic_curve_height_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module

def injective_parametrization_of_elliptic_curve : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b x y : K) (t : Fin 4 → K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → valuation_height_bounds_4.four_root_symmetric_relations a x y t → Function.Injective t

def conditional_injective_parametrization : Prop := valuation_height_bounds_4.four_point_difference_identities → injective_parametrization_of_elliptic_curve

def valuation_inequality_on_differences : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : Fin 4 → F), Function.Injective t →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), j ≠ k →
      ∀ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1), (t 0 - t 3) * (t 1 - t 2)],
        (∑ i, min (valuation_height_bounds_4.local_deficiency v (t (i + 1) - t (i + 2))) (valuation_height_bounds_4.local_deficiency v (t (i + 3) - t (i + 2))) ≤
          valuation_height_bounds_4.local_deficiency v q + 2 * valuation_height_bounds_4.local_deficiency v (t j - t k)) ∧
        ∑ i, min (valuation_height_bounds_4.local_deficiency v (t (i + 1) - t (i + 2))) (valuation_height_bounds_4.local_deficiency v (t (i + 3) - t (i + 2))) ≤
          2 * valuation_height_bounds_4.local_deficiency v q

def valuation_bounds_on_elliptic_coefficients : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : F) (t : Fin 4 → F), y ^ 2 = x ^ 3 + a * x + b →
    valuation_height_bounds_4.four_root_symmetric_relations a x y t → Function.Injective t → ∀ v : HeightOneSpectrum (𝓞 F),
      (a ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        2 * valuation_height_bounds_4.local_deficiency v q ≤ valuation_height_bounds_4.local_deficiency v (48 * a)) ∧
      (b ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        3 * valuation_height_bounds_4.local_deficiency v q ≤ valuation_height_bounds_4.local_deficiency v (1728 * b)) ∧
      (x ≠ 0 → ∃ j k : Fin 4, j ≠ k ∧ 2 * valuation_height_bounds_4.local_deficiency v (t j - t k) ≤ valuation_height_bounds_4.local_deficiency v (48 * x))

def conditional_valuation_bounds_on_elliptic : Prop := valuation_height_bounds_4.four_point_difference_identities → valuation_bounds_on_elliptic_coefficients

def valuation_factors_through_rational_prime : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ p : ℕ, p.Prime ∧
    0 < valuation_height_bounds_4.local_deficiency v (p : F) ∧
      ∀ z : ℤ, z ≠ 0 → valuation_height_bounds_4.local_deficiency v (z : F) = padicValInt p z * valuation_height_bounds_4.local_deficiency v (p : F)

def main_implication_chain_elliptic_valuation_ramification_chain : Prop :=
  injective_parametrization_of_elliptic_curve → valuation_inequality_on_differences → valuation_bounds_on_elliptic_coefficients → valuation_factors_through_rational_prime → valuation_height_bounds_4.valuation_sum_bound_valuation_height_bounds_5

end bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7
