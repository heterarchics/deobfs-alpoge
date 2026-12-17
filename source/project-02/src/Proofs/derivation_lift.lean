import Proofs.valuation_derivation_data
import Proofs.ultraproduct_reduction_compat

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

theorem main_result_151 (_ : level2_prop_with_ultraproduct_algebraic_closure) : derivation_lift_to_limit := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc d
  obtain ⟨δ, hδ⟩ : ∃ δ : Ω → Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k) :=
    ⟨fun z => ℓ fun k => d k (Function.surjInv hl.1 z k), fun w => (ultraproduct_reduction_compatibility.map_eq_iff_x hl).2
      (((ultraproduct_reduction_compatibility.map_eq_iff_x hl).1 (Function.surjInv_eq hl.1 (ℓ w))).mono fun k h => by simp only [h])⟩
  refine ⟨Derivation.mk' ⟨⟨δ, fun a b => ?_⟩, fun c a => ?_⟩ fun a b => ?_, hδ⟩
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨b, rfl⟩ := hl.1 b
    rw [← map_add, hδ, hδ, hδ, ← map_add]
    exact congrArg ℓ (funext fun k => map_add (d k) _ _)
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨c, rfl⟩ := he.1 c
    simp only [Algebra.smul_def, RingHom.id_apply, hc, ← map_mul, hδ]
    exact congrArg ℓ (funext fun k => by simp [← Algebra.smul_def])
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨b, rfl⟩ := hl.1 b
    change δ _ = _ * δ _ + _ * δ _
    simp only [← map_mul, hδ, ← map_add]
    exact congrArg ℓ (funext fun k => by simp)

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
