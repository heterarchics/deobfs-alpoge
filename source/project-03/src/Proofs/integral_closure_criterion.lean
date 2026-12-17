module

public import Proofs.integral_closure_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation

public theorem public_theorem : integrally_closed_criterion_integral_closure_bound := by
  intro K _ _ ι μ w v _ boolean_component_weight nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have a_jl_decomposition : adjoin_range_bounded_integral_presentation v ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (boolean_component_weight k).1)
  have hAC : adjoin_range_bounded_integral_presentation v ≤ (integralClosure (adjoin_range_bounded_integral_presentation w) K).restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (boolean_component_weight k).2)
  let toC : adjoin_range_bounded_integral_presentation v →+* integralClosure (adjoin_range_bounded_integral_presentation w) K :=
    { toFun := fun a => ⟨a, hAC a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (adjoin_range_bounded_integral_presentation v) (gen w) := (Subalgebra.inclusion a_jl_decomposition).toAlgebra
  haveI : FaithfulSMul (adjoin_range_bounded_integral_presentation v) (gen w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective a_jl_decomposition)
  haveI : IsIntegrallyClosedIn (adjoin_range_bounded_integral_presentation v) (gen w) := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subalgebra.inclusion_injective a_jl_decomposition, fun {x} hx => ?_⟩
    have hxC : IsIntegral (integralClosure (adjoin_range_bounded_integral_presentation w) K) (x : K) :=
      IsIntegral.map_of_comp_eq toC (algebraMap (gen w) K) (RingHom.ext fun _ => rfl) hx
    have hxB : IsIntegral (adjoin_range_bounded_integral_presentation w) (x : K) :=
      isIntegral_trans (A := integralClosure (adjoin_range_bounded_integral_presentation w) K) _ hxC
    exact ⟨⟨x, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat x x.2 hxB⟩, Subtype.ext rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (adjoin_range_bounded_integral_presentation v) (gen w)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound
