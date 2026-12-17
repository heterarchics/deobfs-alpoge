import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace specialization_injectivity

theorem injectivity_on {K : Type} [Field K] {C : smooth_proper_integral_curve K} {x y : C.pointed_stalk_hom} (h : x.sequence_term = y.sequence_term) : x = y := by
  obtain ⟨e, he⟩ := pole_instance.opaque_main_result_conclusion K C
  refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
  rw [he, he, h]

theorem scaled_approximating_set {X : Scheme.{0}} [IsIntegral X] {E K : Type} [Field E] [Field K] (σ : E →+* K) {n : ℕ}
    {q : Spec (.of E) ⟶ X} {s : Fin n → X.functionField} {a : Fin n → E} (h : nonvanishing_at_points q s a) :
    nonvanishing_at_points (spec σ ≫ q) s (σ ∘ a) := by
  obtain ⟨a0, u, hu⟩ := h
  refine ⟨fun e => a0 (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm)), u, fun i => ?_⟩
  exact (((pole_instance.stalk_specialization X E q).2.2 K σ).2 _ _).2 ⟨_, hu i, rfl⟩

end specialization_injectivity
open specialization_injectivity

theorem level9_prop_implies_good_configuration (_h : level9_prop_structure) : good_configuration_one_point_action_gl_transform := by
  intro Φ m F K _ _ _ _ _ _ P w C p x ⟨E, _, _, _, σ, t, i, a, b, hi, morphism_evaluation_at_points, ha, hb, hw⟩ hp hx
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have e : spec (algebraMap F K) = spec (algebraMap E K) ≫ spec (algebraMap F E) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap.symm
  have hp' : IsPullback p C.hom P.C.hom (spec (algebraMap E K) ≫ spec (algebraMap F E)) := e ▸ hp
  obtain ⟨j, hj, jp⟩ : ∃ j : C.X ⟶ σ.C.X, IsPullback j C.hom σ.C.hom (spec (algebraMap E K)) ∧ j ≫ σ.p = p :=
    ⟨_, hp'.of_right' σ.change, IsPullback.lift_fst _ _ _ _⟩
  have jp' : ∀ z, σ.p (j z) = p z := fun z => by rw [← jp, Scheme.Hom.comp_apply]
  obtain ⟨-, c, hc, -⟩ := (pole_instance.base_change_compatibility_condition_holds F K P.C).2 C p hp
  have one : ∀ y : C.pointed_stalk_hom, p y.sequence_term = P.x.sequence_term → y = c P.x := fun y hy =>
    injectivity_on (show y.sequence_term ∈ ({(c P.x).sequence_term} : Set C.X) from hc P.x ▸ hy)
  have ex : x = admissible_curve_pullback_valuation.pullback_lift_point hj σ.x := (one x hx).trans (one _ (by
    rw [← jp', admissible_curve_pullback_valuation.pullback_lift_projection hj, σ.point])).symm
  have xj : x.1 ≫ j ≫ i = spec (algebraMap E K) ≫ σ.x.1 ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ex]
    congr 1
    exact hj.lift_fst _ _ _
  refine ⟨_, j ≫ i, hj.paste_horiz hi, ?_, E, inferInstance, inferInstance, algebraMap E K, a, b, ?_, ?_, hw⟩
  · ext z
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, morphism_evaluation_at_points, Set.mem_preimage, jp', Set.mem_preimage]
  · exact xj ▸ scaled_approximating_set _ ha
  · exact xj ▸ scaled_approximating_set _ hb

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
