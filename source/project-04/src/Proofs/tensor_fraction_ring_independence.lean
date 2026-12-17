module
public import Proofs.valuation_transcendence_7

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace bounded_height_framework.valuation_transcendence_main

namespace tensor_fraction_ring_independence

open IntermediateField

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem linear_independent_tensor_product_include_right {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L fun i => ((1 : L) ⊗ₜ[k] f i : L ⊗[k] K) := by
  have hs : LinearIndepOn k id (Set.range f) := (linearIndepOn_id_range_iff hf.injective).mpr hf
  let b := Module.Basis.extend hs
  have hmem : ∀ i, f i ∈ hs.extend (Set.subset_univ _) := fun i => hs.subset_extend _ ⟨i, rfl⟩
  let g : ι → hs.extend (Set.subset_univ _) := fun i => ⟨f i, hmem i⟩
  have hg : Function.Injective g := fun i j hij => hf.injective (congrArg Subtype.val hij)
  have := (Algebra.TensorProduct.basis L b).linearIndependent.comp g hg
  convert this using 1
  funext i
  simp [g, b, Algebra.TensorProduct.basis_apply]

variable [IsDomain (L ⊗[k] K)]

def mvPolynomial_quotient_to_fraction_ring (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)] :
    K →ₐ[k] FractionRing (L ⊗[k] K) :=
  (IsScalarTower.toAlgHom k (L ⊗[k] K) (FractionRing (L ⊗[k] K))).comp Algebra.TensorProduct.includeRight

theorem alg_hom_to_fraction_ring_tensor_spec (f : K) :
    mvPolynomial_quotient_to_fraction_ring k K L f = algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) (1 ⊗ₜ f) := rfl

theorem tensor_element_in_adjoin_range (z : L ⊗[k] K) :
    algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) z ∈ adjoin L (Set.range (mvPolynomial_quotient_to_fraction_ring k K L)) := by
  induction z with
  | tmul c f =>
    have h : (c ⊗ₜ[k] f : L ⊗[k] K) = (c ⊗ₜ[k] (1 : K)) * ((1 : L) ⊗ₜ[k] f) := by simp
    rw [h, map_mul]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (subset_adjoin _ _ ⟨f, rfl⟩)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem adjoin_range_eq_top_tensor_fraction_ring_independence : adjoin L (Set.range (mvPolynomial_quotient_to_fraction_ring k K L)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (L ⊗[k] K) x
  exact div_mem (tensor_element_in_adjoin_range a) (tensor_element_in_adjoin_range b)

theorem linear_independent_alg_hom_to_fraction_ring {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L (mvPolynomial_quotient_to_fraction_ring k K L ∘ f) := by
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom L (L ⊗[k] K) (FractionRing (L ⊗[k] K))).toLinearMap :=
    IsFractionRing.injective (L ⊗[k] K) (FractionRing (L ⊗[k] K))
  have h := (linear_independent_tensor_product_include_right (L := L) hf).map' _ (LinearMap.ker_eq_bot.mpr hinj)
  exact h

end tensor_fraction_ring_independence

open tensor_fraction_ring_independence in
theorem final_implication_chain_valuation_transcendence_main_2 : tensor_fraction_ring_independence := by
  intro hD hC hT k K L _ _ _ _ _ _ hK
  have : IsDomain (L ⊗[k] K) := hD k K L hK
  refine ⟨FractionRing (L ⊗[k] K), inferInstance, inferInstance, inferInstance, inferInstance, mvPolynomial_quotient_to_fraction_ring k K L,
    hC k K L hK, adjoin_range_eq_top_tensor_fraction_ring_independence, fun _ _ hf => linear_independent_alg_hom_to_fraction_ring hf, fun D₁ D₂ => ?_⟩
  obtain ⟨D, h₁, h₂⟩ := hT k K L D₁ D₂
  exact ⟨D, h₁, h₂⟩

end bounded_height_framework.valuation_transcendence_main
