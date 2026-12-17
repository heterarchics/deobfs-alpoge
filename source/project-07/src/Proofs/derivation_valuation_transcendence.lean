module
public import Proofs.taylor_resultant_shift
public import Proofs.derivation_valuation_extension
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial

def power_series_determinant_relation : Prop := ∀ (R : Type) [CommRing R] (D : ℕ) (f : PowerSeries R) (P Q : R[X]), Q.coeff 0 = 1 →
  (∀ n < 2 * D, PowerSeries.coeff n ((Q : PowerSeries R) * f) = P.coeff n) →
    let M : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) R := Matrix.of fun r c =>
      (Sum.elim (fun i : Fin D => X ^ (i : ℕ) * Q) (fun i : Fin D => X ^ (i : ℕ) * P) r).coeff
        (Sum.elim (fun j : Fin D => (j : ℕ)) (fun j : Fin D => D + (j : ℕ)) c)
    (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = M.det ∨
      (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = -M.det

def derivation_is_ring_homomorphism : Prop := ∀ (k k₀ : Type) [Field k] [CharZero k] [Field k₀] [Algebra k k₀] (g : ℕ)
  (D : Fin g → Derivation k k₀ k₀),
    (∀ f h : k₀, derived_automorphism (fun a => D a) (f * h) = derived_automorphism (fun a => D a) f * derived_automorphism (fun a => D a) h) ∧
    (∀ f h : k₀, derived_automorphism (fun a => D a) (f + h) = derived_automorphism (fun a => D a) f + derived_automorphism (fun a => D a) h) ∧
    ∀ c : k, derived_automorphism (fun a => D a) (algebraMap k k₀ c) = PowerSeries.C (MvPolynomial.C (algebraMap k k₀ c))

def iterated_derivation_recurrence_valuation_transcendence_main : Prop := ∀ (A : Type) [Field A] [CharZero A] (g : ℕ) (D : Fin g → A → A) (f : A) (m : ℕ),
  MvPolynomial.C ((m : A) + 1) * taylor_coefficient_poly D f (m + 1) = ∑ a, MvPolynomial.X a * taylor_coefficient_poly D (D a f) m

def adjoin_range_is_algebraic : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (g : ℕ) (t : Fin g → L),
  (∀ j, t j ≠ 0) → ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range (product_ratio_shift t))) (t j)

def derivation_valuation_bound_valuation_transcendence_main : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (ψ : K →ₐ[k] L) (δ : Derivation k L L) (O : ValuationSubring L), (∀ f ∈ O, O.valuation (δ f) < 1) →
    ∀ s t : K, not_in_prime_condition k K (O.comap (ψ : K →+* L)) (s • KaehlerDifferential.D k K t) →
      O.valuation (ψ s * δ (ψ t)) < 1

def derivation_preserves_valuation_subring_valuation_transcendence_main : Prop := ∀ (Ω L : Type) [Field Ω] [CharZero Ω] [Field L] [Algebra Ω L]
  [Algebra (RatFunc Ω) L] [IsScalarTower Ω (RatFunc Ω) L] [FiniteDimensional (RatFunc Ω) L] (δ : Derivation Ω L L),
    δ (algebraMap (RatFunc Ω) L RatFunc.X) = 1 → ∀ O : ValuationSubring L, (∀ c : Ω, algebraMap Ω L c ∈ O) →
      O.valuation (algebraMap (RatFunc Ω) L RatFunc.X)⁻¹ < 1 → ∀ f ∈ O, O.valuation (δ f) < 1

def valuation_aeval_bounds : Prop :=
  bounded_height_framework.V.main_implication_framework.algebraic_element_valuation_transfer → bounded_height_framework.V.main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → derivation_preserves_valuation_subring_valuation_transcendence_main

def resultant_homogeneous_degree_valuation_transcendence_main : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n → (shifted_resultant n v H₁ H₂).IsHomogeneous (n * n)

def resultant_vanishing_property : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  (∀ c : k, fixed_point_under_shift (shifted_resultant n v H₁ H₂) (c • v)) ∧
    ∀ w : Fin g → k, fixed_point_under_shift H₁ w → fixed_point_under_shift H₂ w →
      fixed_point_under_shift (shifted_resultant n v H₁ H₂) w

def resultant_zero_set_extension : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  (g n l : ℕ) (H : Fin l → MvPolynomial (Fin g) k) (W : Submodule k (Fin g → k)) (v : Fin g → k) (i₁ : Fin l),
    (∀ j, (H j).IsHomogeneous n) →
    (∀ y : Fin g → Ω, (∀ j, MvPolynomial.aeval y (H j) = 0) ↔ y ∈ scalar_extension_submodule_valuation_transcendence_main Ω W) →
    MvPolynomial.eval v (H i₁) ≠ 0 →
    ∀ y : Fin g → Ω, (∀ κ, MvPolynomial.aeval y (linear_combination_resultants n v (H i₁) H κ) = 0) ↔
      y ∈ scalar_extension_submodule_valuation_transcendence_main Ω (W ⊔ Submodule.span k {v})

def linear_form_power_characterization : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  (g N : ℕ) (R : MvPolynomial (Fin g) k) (l : Fin g → k), l ≠ 0 → R.IsHomogeneous N →
    (∀ w : Fin g → k, ∑ i, l i * w i = 0 → fixed_point_under_shift R w) →
    (∀ y : Fin g → Ω, MvPolynomial.aeval y R = 0 ↔
      y ∈ scalar_extension_submodule_valuation_transcendence_main Ω (Submodule.span k {w : Fin g → k | ∑ i, l i * w i = 0})) →
    ∃ c : k, c ≠ 0 ∧ R = MvPolynomial.C c * (∑ i, MvPolynomial.C (l i) * MvPolynomial.X i) ^ N

end bounded_height_framework.valuation_transcendence_main
