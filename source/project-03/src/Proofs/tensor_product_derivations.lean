module
public import Proofs.kahler_differential_rank
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open valuation_height_bounds_3.heights_valuations_kahler (transcendental_extension_with_trivial_residues_heights_valuations_kahler)
open scoped TensorProduct

def tensor_product_is_domain_prop : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → IsDomain (L ⊗[k] K)

def property_p_transitive : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → ∀ [IsDomain (L ⊗[k] K)], transcendental_extension_with_trivial_residues_heights_valuations_kahler L (FractionRing (L ⊗[k] K))

def property_q_combining_derivations : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  [IsDomain (L ⊗[k] K)] (D₁ : Derivation k L L) (D₂ : Derivation k K K),
    ∃ D : Derivation k (FractionRing (L ⊗[k] K)) (FractionRing (L ⊗[k] K)),
      (∀ c : L, D (algebraMap (L ⊗[k] K) _ (c ⊗ₜ 1)) = algebraMap (L ⊗[k] K) _ (D₁ c ⊗ₜ 1)) ∧
      ∀ f : K, D (algebraMap (L ⊗[k] K) _ (1 ⊗ₜ f)) = algebraMap (L ⊗[k] K) _ (1 ⊗ₜ D₂ f)

end bounded_height_framework.valuation_transcendence_main
