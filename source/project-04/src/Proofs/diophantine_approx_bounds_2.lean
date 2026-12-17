module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve

def diophantine_approximation_property_diophantine_approximation_and_torsion (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, cone_small_valuation d (1 / (n + 1)) (A d n)

def growth_bound_property_diophantine_approximation_and_torsion (K : ℕ → ℕ) : Prop := ∀ n : ℕ, abc_inequality (1 / (n + 1)) (K n)

def constant_eighty : ℕ := 80

def linear_transform_A (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 43 * A d 3599 + 3800

def scaled_offset_computation (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := 85 * g + linear_transform_A A d * (g + 1)

def bound_27_pow_dH_pow_d (d H : ℕ) : ℕ := (2 * 27 ^ (d * H)) ^ d

def bound_d_times_odd_pow (d c : ℕ) : ℕ := d * (2 * c + 1) ^ (d + 1)

def bound_27_pow_composed_with_scaled_offset (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  bound_27_pow_dH_pow_d d (scaled_offset_computation A d g)

def bound_odd_pow_composed (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := bound_d_times_odd_pow d (bound_27_pow_composed_with_scaled_offset A d g)

def bound_2_pow_1800_times_k_pow_13 (k : ℕ) : ℕ := 2 ^ 1800 * k ^ 13

def bound_K_82_plus_one (K : ℕ → ℕ) : ℕ := bound_2_pow_1800_times_k_pow_13 (K 82) + 1

def three_pow_linear_transform_at_one (A : ℕ → ℕ → ℕ) : ℕ := 3 ^ linear_transform_A A 1

def height_bound_property_C (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ galois_equivariant_torsion_embedding W p → j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + C

def height_bound_property_B (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    13 ≤ p → ¬ galois_equivariant_torsion_embedding W p →
      ht (j_invariant_variant W) ≤ 85 * curve_conductor_height W + B (finrank ℚ F) * (1 + log |(discr F : ℝ)|)

def j_invariants_set (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Set F :=
  {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = j_invariant_variant W ∧
    (∀ v ∉ S, kodaira_type_indicator v W ≤ 1) ∧ p.Prime ∧ 13 ≤ p ∧ ¬ galois_equivariant_torsion_embedding W p}

def disc_and_norm_bound (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) : Prop :=
  (discr F).natAbs ≤ 2 ^ g ∧ ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g

def bounded_degree_integer_polynomial_annihilator {F : Type} [Field F] (d c : ℕ) (x : F) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, (P.coeff i).natAbs ≤ c) ∧
    Polynomial.aeval x P = 0

def height_bound_by_H (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    disc_and_norm_bound F S g → ∀ j ∈ j_invariants_set F S, ht j ≤ H (finrank ℚ F) g

def algebraic_bound_by_c (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    disc_and_norm_bound F S g → ∀ j ∈ j_invariants_set F S,
      bounded_degree_integer_polynomial_annihilator (finrank ℚ F) (c (finrank ℚ F) g) j

def cardinality_bound_by_m (m : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    disc_and_norm_bound F S g → (j_invariants_set F S).encard ≤ m (finrank ℚ F) g

def good_reduction_for_large_primes (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ curve_radical_bound W →
    p.Prime → 13 ≤ p → galois_equivariant_torsion_embedding (W.baseChange ℚ) p

def bounded_coprimality_discriminant_bound (M : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → p.Prime → 13 ≤ p →
    ¬ galois_equivariant_torsion_embedding (W.baseChange ℚ) p → W.c₄.natAbs ^ 3 ≤ M ∧ W.Δ.natAbs ≤ M

def height_bound_property_at_eighty : Prop := height_bound_property_C constant_eighty

def four_transformations_hold_diophantine_approximation_and_torsion_3 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, diophantine_approximation_property_diophantine_approximation_and_torsion A → height_bound_property_B (linear_transform_A A) ∧
    height_bound_by_H (scaled_offset_computation A) ∧
    algebraic_bound_by_c (bound_27_pow_composed_with_scaled_offset A) ∧ cardinality_bound_by_m (bound_odd_pow_composed A)

def discriminant_and_bound_hold_diophantine_approximation_and_torsion_3 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, diophantine_approximation_property_diophantine_approximation_and_torsion A →
    bounded_coprimality_discriminant_bound (three_pow_linear_transform_at_one A) ∧ good_reduction_for_large_primes (three_pow_linear_transform_at_one A + 1)

def sequence_property_implies_bound_diophantine_approximation_and_torsion_3 : Prop :=
  ∀ K : ℕ → ℕ, growth_bound_property_diophantine_approximation_and_torsion K → good_reduction_for_large_primes (bound_K_82_plus_one K)

def primitive_recursive_bound : Prop :=
  Computable bound_2_pow_1800_times_k_pow_13 ∧ ∀ A : ℕ → ℕ → ℕ, Computable₂ A → Computable (linear_transform_A A) ∧
    Computable₂ (scaled_offset_computation A) ∧ Computable₂ (bound_27_pow_composed_with_scaled_offset A) ∧
    Computable₂ (bound_odd_pow_composed A)

end valuation_height_bounds_4.diophantine_approximation_and_torsion
