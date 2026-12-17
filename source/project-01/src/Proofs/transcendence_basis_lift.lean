module
public import Proofs.height_one_valuation_tower
public import Proofs.compatible_valuation_extension
public import Proofs.exterior_power_derivations

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds

open NumberField
open scoped TensorProduct

public theorem transcendence_basis_lift_main : transcendence_basis_lift := by
  intro L K _ _ _ _ L₁ _ _ _ g x hK hx
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  have hT : IsField (K ⊗[L] L₁) :=
    valuation_ramification_tensor_field.tensor_product_is_field fun y hy => hK y hy.isAlgebraic
  letI : Field (K ⊗[L] L₁) := hT.toField
  letI i₁ : Algebra L₁ (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeRight : L₁ →ₐ[L] K ⊗[L] L₁).toRingHom.toAlgebra
  letI iK : Algebra K (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[L] L₁).toAlgebra
  have hpq : (algebraMap L₁ (K ⊗[L] L₁)).comp (algebraMap L L₁) =
      (algebraMap K (K ⊗[L] L₁)).comp (algebraMap L K) := by
    ext l
    change (1 : K) ⊗ₜ[L] algebraMap L L₁ l = algebraMap L K l ⊗ₜ[L] (1 : L₁)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := K), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (Set.range (algebraMap L₁ (K ⊗[L] L₁)) ∪
      Set.range (algebraMap K (K ⊗[L] L₁))) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul k l =>
      have h : k ⊗ₜ[L] l = algebraMap K (K ⊗[L] L₁) k * algebraMap L₁ (K ⊗[L] L₁) l := by
        change k ⊗ₜ[L] l = (k ⊗ₜ[L] (1 : L₁)) * ((1 : K) ⊗ₜ[L] l)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h]
      exact mul_mem (Subfield.subset_closure (Or.inr ⟨k, rfl⟩)) (Subfield.subset_closure (Or.inl ⟨l, rfl⟩))
    | add a b ha hb => exact add_mem ha hb
  have hcomp := height_one_spectrum_transfer.height_one_spectrum_transfer_2.field_extension_compatibility (algebraMap L₁ (K ⊗[L] L₁))
    (algebraMap K (K ⊗[L] L₁)) hK hpq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  refine ⟨K ⊗[L] L₁, inferInstance, i₁, iK, hcomp, ?_⟩
  haveI : @IsScalarTower L K (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by rw [Algebra.TensorProduct.algebraMap_apply]; rfl
  haveI : @IsScalarTower L L₁ (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by
      rw [Algebra.TensorProduct.algebraMap_apply]; exact (RingHom.congr_fun hpq l).symm
  have htop := height_one_spectrum_transfer.exterior_power_derivations.adjoin_range_is_top_exterior_power_derivations (algebraMap L L₁) hcomp
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K (K ⊗[L] L₁))
      (IsScalarTower.toAlgHom L L₁ (K ⊗[L] L₁))) :=
    valuation_ramification_tensor_field.ring_hom_from_field_injective hT (Algebra.TensorProduct.productMap _ _).toRingHom
  exact determinant_bound_composition.transcendence_basis_preserved_adjoin_transitivity_valuation x hx hinj htop

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
