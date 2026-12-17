module
public import Proofs.separable_polynomial_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
open Polynomial

namespace monic_linear_factorization

theorem monic_splits_factors_as_linear {L : Type} [Field L] (g : L[X]) (hm : g.Monic) (hs : g.Splits)
    (hn : g.roots.Nodup) :
    ∃ e : Fin g.natDegree → L, Function.Injective e ∧ g = ∏ j, (X - C (e j)) := by
  classical
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  let σ : Fin g.natDegree ≃ g.roots.toFinset := (finCongr hcard.symm).trans g.roots.toFinset.equivFin.symm
  refine ⟨fun j => (σ j : L), Subtype.val_injective.comp σ.injective, ?_⟩
  have H_product_rule : ∏ j, (X - C ((σ j : L))) = ∏ a ∈ g.roots.toFinset, (X - C a) := by
    rw [← Finset.prod_coe_sort g.roots.toFinset]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [H_product_rule, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  exact hs.eq_prod_roots_of_monic hm

end monic_linear_factorization

theorem frame_instance_frame_height_scaling : monic_linear_factorization := by
  intro F _ _ f hm hs
  let L := SplittingField f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (f.map (algebraMap F L)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F L).injective f
  obtain ⟨e, he, H_product_rule⟩ := monic_linear_factorization.monic_splits_factors_as_linear (f.map (algebraMap F L)) (hm.map _)
    (SplittingField.splits f) (nodup_roots (hs.map))
  exact ⟨L, inferInstance, inferInstance, inferInstance, e ∘ Fin.cast map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.symm,
    he.comp (Fin.cast_injective _), by
      refine H_product_rule.trans ?_
      exact (Fintype.prod_equiv (finCongr map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.symm) _ _ (fun _ => rfl)).symm⟩

end bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
