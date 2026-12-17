import Proofs.valuation_derivation_data
import Proofs.ultraproduct_reduction_compat

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

open ultraproduct_reduction_compatibility in
theorem valuation_secondary_result (h : level4_prop_with_derivation_solution_lifting) : ultraproduct_valuation_hierarchy.entropy_structure := by
  classical
  intro Φ y hy
  obtain ⟨χ, hχ⟩ := Φ.elim_2 y
  obtain ⟨u, hu⟩ := ((pole_instance.ratio_subalgebra_smooth _).2.2 χ y hχ).1 hy
  obtain ⟨N, hN⟩ := pole_instance.bounded_specialization_prop _ _ χ.δ χ.derivation_is_jacobian_2 u
  refine ⟨_, χ.ι u, N, hu, fun K L _ _ _ _ d S hq => ?_⟩
  have mU := Φ.X.basicOpen_le _ hq
  obtain ⟨t, ρ, -, r1, r2, real_inequality_convexity⟩ := modular_form_axioms_imply_specialization pole_instance _ χ.toaffine_cover_pair _ _ _ _ S.base mU
  have un : regular_and_invertible (derivative_region S.q) (χ.ι (χ.δ u)) := ((pole_instance.val_ring_axioms _).2.2 _ χ.mem _ _ mU).2.2 hq
  have ne := (nonzero_iff (r1 _)).2 un
  refine ⟨ρ u, r1 u, ?_, fun top => hN K L t ρ ⟨r2, real_inequality_convexity.trans top⟩ ne, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.span_cone_pairing K L Φ d S
    obtain ⟨g_at_base, -, g2, -⟩ := hγ _ specializes_rfl
    have monic_polynomial_eval := ((opaque_property_implies pole_instance Φ.togeometric_setup_structure).2.2 _).2.2 S.off
    have neg_units_bounded := mul_closed_ultraproduct_reduction_compatibility (mul_closed_ultraproduct_reduction_compatibility un (χ.unit _ mU)) monic_polynomial_eval
    obtain ⟨e', he⟩ := ex neg_units_bounded.2.1
    have c0 := (pole_instance.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation (derivative_region S.q)).1
    have := g2 _ _ _ _ ((χ.slope u).trans (congrArg (· • Φ.θ) (by
      have := monic_polynomial_eval.1
      simp only [geometric_setup_structure.log_of_bounded]
      field_simp))) (r1 u) he
    intro z
    rw [z, zero_pow Φ.pos.ne'] at this
    exact pow_ne_zero _ (mul_ne_zero ((nonzero_iff he).2 neg_units_bounded) g_at_base) this.symm
  · obtain ⟨n, P, -⟩ := χ.derivation_is_jacobian_2
    refine ⟨Finset.univ.image (ρ ∘ P.val), (subset_adjoin K _).trans (real_inequality_convexity.ge.trans (adjoin_le_iff.2 ?_)), ?_⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, show ρ (algebraMap _ _ a) = _ from RingHom.congr_fun r2 a]
        exact IntermediateField.algebraMap_mem _ _
      | add p p' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X p i a =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact mul_mem a (subset_adjoin K _ (by simp))
    · let M := adjoin K (Set.range ρ)
      let ρ' : χ.B →+* M := ρ.codRestrict M fun b => subset_adjoin K _ ⟨b, rfl⟩
      have fin := (hN K M t ρ' ⟨RingHom.ext fun a => Subtype.ext (RingHom.congr_fun r2 a), lift_injective M (by
        rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩ fun z => ne (congrArg Subtype.val z)).1
      have e0 : K⟮ρ' u⟯.map M.val = K⟮ρ u⟯ := by rw [adjoin_map]; simp [ρ']
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := K⟮ρ' u⟯) (ρ' (P.val i))).ringHom_of_comp_eq
        ((K⟮ρ' u⟯.equivMap M.val).trans (equivOfEq e0)).toRingEquiv.toRingHom M.val.toRingHom (RingHom.injective _) rfl

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
