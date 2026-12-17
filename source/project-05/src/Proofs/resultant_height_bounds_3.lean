module
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField Real Polynomial diophantine_approximation_height_bounds

def resultant_height_bound_general (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ)

def resultant_height_bound_variant (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (radical_diophantine_approximation_height_bounds (homogenized_polynomial_value f a b).natAbs : ℝ)

def eval_height_bound_valuation_height_bounds_5_3 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (radical_diophantine_approximation_height_bounds (f.eval m).natAbs : ℝ)

def diophantine_approximation_bound_valuation_height_bounds_5_2 (D C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      height_bound_property_valuation_height_bounds_5_3 F (1 / ((D f.natDegree H n : ℝ) + 1)) B →
        vojta_inequality_for_field F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (B + C f.natDegree H n)

def multiplicative_height_bound_valuation_height_bounds_5 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    main_theorems_and_valuation_conditions (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => (A f.natDegree H d n : ℝ) * (1 + L))

def additive_height_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    main_theorems_and_valuation_conditions (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => L / d + (C f.natDegree H d n : ℝ))

def height_inequality_bound_valuation_height_bounds_5_2 (F : Type) [Field F] [NumberField F] (K : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * normalized_varying_places_height x + K n

def diophantine_approximation_simple (F : Type) [Field F] [NumberField F] (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    vojta_inequality_for_field F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (C f.natDegree H n)

end valuation_height_bounds_4
