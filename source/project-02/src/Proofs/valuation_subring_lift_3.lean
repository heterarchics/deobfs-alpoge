import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace valuation_lift_proper_morphism

theorem lift {X T : Scheme.{0}} (π : X ⟶ T) [IsProper π] {L : Type} [Field L] (O : ValuationSubring L)
    (p : Spec (.of L) ⟶ X) (t : Spec (.of O) ⟶ T) (h : p ≫ π = spec (algebraMap O L) ≫ t) :
    ∃ l : Spec (.of O) ⟶ X, spec (algebraMap O L) ≫ l = p ∧ l ≫ π = t := by
  let S : ValuativeCommSq π := { R := O, K := L, i₁ := p, i₂ := t, commSq := ⟨h⟩ }
  have h_module : ValuativeCriterion π := by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) π := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := h_module S
  let M : S.commSq.LiftStruct := default
  exact ⟨M.l, M.fac_left, M.fac_right⟩

theorem of_target {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (O : ValuationSubring L)
    (l : Spec (.of O) ⟶ X) : witt_congruence_pair (spec (algebraMap O L) ≫ l) O (l (closedPoint O)) := by
  have homogeneous_submodule_as_span : derivative_region (spec (algebraMap O L) ≫ l) ⤳ l (closedPoint O) := (specializes_closedPoint _).map l.continuous
  refine ⟨homogeneous_submodule_as_span, ?_⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨U, hyU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  have hg : genericPoint X ∈ U := ((genericPoint_spec X).specializes (Set.mem_univ _)).mem_open U.2 hyU
  have hpU := homogeneous_submodule_as_span.mem_open U.2 hyU
  have htop : (⊤ : (Spec (.of O)).Opens) ≤ l ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem l hyU).ge
  refine ⟨((Scheme.ΓSpecIso (.of O)).hom (l.appLE U ⊤ htop a) : L), Subtype.property _, ?_⟩
  rw [valuation_subring_germ_compat.stalk_to_function_field_germ_compat U hyU hg a, (pole_instance.stalk_specialization X L _).2.1 U hg a _ hpU,
    ← ((pole_instance.quasi_theta_properties_2 (Spec (.of O)) ⊤ L).1 _).2.2 X l U htop a _ trivial]
  refine ⟨trivial, ?_⟩
  have e := congrArg (fun k => k.hom (l.appLE U ⊤ htop a))
    (Scheme.germ_stalkClosedPointTo_Spec (R := .of O) (S := .of L) (CommRingCat.ofHom (algebraMap O L)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact e

end valuation_lift_proper_morphism

theorem valuation_subring_unique_point_from_level_5 (_h : condition_level_5_ultraproduct_valuation_hierarchy) : special_inverse_set := by
  intro K L _ _ _ _ Φ d S W hW
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = (S.p ≫ Φ.π) ≫ Φ.b := ⟨_, Spec.map_preimage _⟩
  let c : ℚ →+* W := φ.hom.codRestrict W fun q => by rw [eq_ratCast]; exact hW q
  have hc : (algebraMap W K).comp c = φ.hom := rfl
  obtain ⟨t, ht, -⟩ := valuation_lift_proper_morphism.lift Φ.b W (S.p ≫ Φ.π) (spec c) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_hom, hφ])
  refine ⟨t (closedPoint W), fun U hU => ?_⟩
  let i : W →+* U := ((algebraMap K L).comp W.subtype).codRestrict U fun a => hU a a.2
  have hi : (algebraMap U L).comp i = (algebraMap K L).comp (algebraMap W K) := rfl
  obtain ⟨l, hl, hπ⟩ := valuation_lift_proper_morphism.lift Φ.π U S.q (spec i ≫ t) (by
    rw [S.base, ← ht, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hi])
  have e : Φ.π (l (closedPoint U)) = t (spec i (closedPoint U)) :=
    (Scheme.Hom.comp_apply l Φ.π _).symm.trans (hπ ▸ Scheme.Hom.comp_apply (spec i) t _)
  refine ⟨l (closedPoint U), hl ▸ valuation_lift_proper_morphism.of_target U l, ?_, fun index_map_fin2_to_fin7 => ?_⟩
  · rw [e]
    exact (specializes_closedPoint _).map t.continuous
  · have : IsLocalHom (CommRingCat.ofHom i).hom := ⟨fun a h => by
      obtain ⟨u, hu⟩ := h.exists_right_inv
      have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
      have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
      have : algebraMap K L (a : K)⁻¹ ∈ U := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
      exact .of_mul_eq_one ⟨_, (index_map_fin2_to_fin7 _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩
    exact e.trans (congrArg t Spec_closedPoint)

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
