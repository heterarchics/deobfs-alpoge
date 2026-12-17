import Proofs.mordell_weil_height_scheme
import Proofs.spec_valuation_integral_scheme

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open smooth_proper_integral_curve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

def counterexample_prop : Prop := ∃ (C : smooth_proper_integral_curve ℚ) (O : ValuationSubring ℚ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ ∧ 3 ≤ C.genus_2 ∧ bounded_formally_smooth_locus C O 1 t i ∧ ¬bounded_formally_smooth_locus C O 0 t i

namespace full_equivalence_data

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

structure derivation_structure_main_implication_chain_3 (ψ : K) (a : O[X]) : Prop where
  fin : Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)
  fraction_ring_representation : IsFractionRing (convex_closure O ψ) K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] convex_closure O ψ)
  shift_deriv : ∃ δ : Derivation O (convex_closure O ψ) (convex_closure O ψ), δ ≠ 0 ∧ derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧
    ∀ (k : Type) [Field k] [Algebra O k], Nonempty ({p : convex_closure O ψ →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0})

def transcendental_pair_condition (x y : K) (a : F[X]) : Prop := Transcendental F x ∧ adjoin F {x, y} = ⊤ ∧ y ^ 2 = aeval x a ∧ y ∉ F⟮x⟯

end

def valuation_ring_membership_prop : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → transcendental_pair_condition x y (a.map O.subtype) → Squarefree a →
    ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y

def formally_unramified_implies_structure_prop : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → transcendental_pair_condition x y (a.map O.subtype) → Squarefree a →
  (∃ n, IsUnit (a.coeff n)) → Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) → derivation_structure_main_implication_chain_3 O x a

def degree_eight_rational_polynomial_prop : Prop := ∀ a : ℚ[X], Squarefree a → a.natDegree = 8 → ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K)
  (x y : K), transcendental_pair_condition x y a ∧ transcendental_pair_condition x⁻¹ (y / x ^ 4) a.reverse ∧ purely_transcendental ℚ K ∧
    LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
      ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ intermediate_submodule_field_extension_valuation ℚ K

def valuation_family_main_theorem : Prop := ∃ (O : ValuationSubring ℚ) (_ : IsDiscreteValuationRing O) (a : O[X]), O ≠ ⊤ ∧ IsUnit (2 : O) ∧
  a.Monic ∧ a.natDegree = 8 ∧ Squarefree (a.map O.subtype) ∧ Squarefree a ∧ Squarefree a.reverse ∧
  Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) ∧ IsCoprime a.reverse a.reverse.derivative ∧
  (∀ (k : Type) [Field k] [Algebra O k] (c : k), aeval c a = 0 → aeval c a.derivative = 0 → c = 0) ∧
  ¬IsUnit (a.coeff 0) ∧ ¬IsUnit (a.coeff 1)

def formally_smooth_derivation_equiv : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  derivation_is_jacobian δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime],
    Algebra.FormallySmooth A (Localization.AtPrime p) ↔ ∃ b, δ b ∉ p

def affine_cover_pair : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B),
  CategoryTheory.CategoryStruct.comp j t = spec (algebraMap O B) → δ ≠ 0 → derivation_is_jacobian δ → derivation_formally_unramified δ →
    ∃ θ, derivation_condition_on_open t j.opensRange θ

def curve_valuation_cardinality_prop : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (x : K) (a a' : O[X]), purely_transcendental F K → Transcendental F x → derivation_structure_main_implication_chain_3 O x a → derivation_structure_main_implication_chain_3 O x⁻¹ a' →
  IsCoprime a' a'.derivative → ∃ (C : smooth_proper_integral_curve F) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳), Nonempty (C.field ≃ₐ[F] K) ∧ ∀ ν : ℕ, bounded_formally_smooth_locus C O ν t i ↔
      ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ ν

def valuation_ring_membership_alias : Prop := valuation_ring_membership_prop
def main_implication_chain_main_implication_chain_3 : Prop := derivation_interpolation_data.every_presentation_admits_compatible_derivation → valuation_ring_membership_prop → formally_unramified_implies_structure_prop
def condition_4 : Prop := extended_structure_field_extension_valuation → degree_eight_rational_polynomial_prop
def dvr_polynomial_existence_alias : Prop := valuation_family_main_theorem
def derivation_smoothness_implication : Prop := derivation_interpolation_data.frobenius_energy_measure → derivation_interpolation_data.cramer_rule_determinant → derivation_interpolation_data.local_smoothness_from_nonzero_derivation → formally_smooth_derivation_equiv
def computable_witness_evaluation : Prop := derivation_interpolation_data.cramer_rule_determinant → affine_cover_pair
def curve_valuation_cardinality_implication : Prop := extended_structure_field_extension_valuation → formally_smooth_derivation_equiv → affine_cover_pair → curve_valuation_cardinality_prop
def five_hypothesis_implication_main_implication_chain_3 : Prop := extended_structure_field_extension_valuation → formally_unramified_implies_structure_prop → degree_eight_rational_polynomial_prop → valuation_family_main_theorem → curve_valuation_cardinality_prop → counterexample_prop

end full_equivalence_data

end bounded_height_framework.scheme_height_bounds
