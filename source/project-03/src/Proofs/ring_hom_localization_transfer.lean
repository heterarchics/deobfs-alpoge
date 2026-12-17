module

public import Proofs.ideal_flat_base_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (T : Type) [CommRing T] [Algebra B T]

private theorem adjoin_ratios_is_top_valuation_ring_division_transfer (y : ι → K) (o : ι) :
    Algebra.adjoin B (Set.range fun a => (⟨y a / y o, ratio_in_valuation_ring_graded_localization_algebra y a o⟩ : adjoin_subalgebra B y o)) = ⊤ := by
  apply Subalgebra.map_injective (f := (adjoin_subalgebra B y o).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

private theorem transition_map_at_same_index_is_one {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    tensor_right_unit B T hy o o = 1 := by
  have h : ratio_is_unit B hy o o = 1 := Units.ext (Subtype.ext (div_self (hy o)))
  simp [tensor_right_unit, h]

private theorem tensor_map_range_eq_transition {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    (Algebra.TensorProduct.map (AlgHom.id T T) (gen_algebra_inclusion_hom B y o)).range =
      ratio_subalgebra_descent_data_frobenius_lifting T (tensor_right_unit B T hy o) o := by
  rw [← Algebra.map_top,
    ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ (adjoin_ratios_is_top_valuation_ring_division_transfer y o),
    AlgHom.map_adjoin, Set.image_image, ← Set.range_comp, ratio_subalgebra_descent_data_frobenius_lifting, transition_map_at_same_index_is_one, inv_one]
  congr 2
  funext a
  simp only [mul_one]
  rfl

theorem ring_hom_extension_property_assembly : ring_hom_extension_property := by
  intro B K ι T A _ _ _ _ _ _ y hy o x e hc he
  let _ := x.toAlgebra
  let _ : Algebra B A := (x.comp (algebraMap B T)).toAlgebra
  have : IsScalarTower B T A := IsScalarTower.of_algebraMap_eq' rfl
  let g : adjoin_subalgebra B y o →ₐ[B] A := { e with commutes' := he }
  let f := (AlgHom.liftEquiv B T (adjoin_subalgebra B y o) A g).comp
    ((AlgEquiv.ofInjective _ (hc o)).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (tensor_map_range_eq_transition T hy o).symm).toAlgHom)
  exact ⟨f.toRingHom, f.commutes⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
