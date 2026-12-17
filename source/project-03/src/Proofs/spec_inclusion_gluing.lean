import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace spec_inclusion_compatibility

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K)

abbrev spec_inclusion_localization : Spec (.of ↥(convex_closure R φ ⊔ convex_closure R φ⁻¹)) ⟶ Spec (.of (convex_closure R φ)) :=
  spec (Subalgebra.inclusion (le_sup_left (a := convex_closure R φ) (b := convex_closure R φ⁻¹))).toRingHom

abbrev spec_inclusion_to_invertible_subalgebra : Spec (.of ↥(convex_closure R φ ⊔ convex_closure R φ⁻¹)) ⟶ Spec (.of (convex_closure R φ⁻¹)) :=
  spec (Subalgebra.inclusion (le_sup_right (a := convex_closure R φ) (b := convex_closure R φ⁻¹))).toRingHom

theorem spec_inclusion_compatibility_2 (A B : Subalgebra R K) :
    spec (Subalgebra.inclusion (le_sup_left (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R A) =
    spec (Subalgebra.inclusion (le_sup_right (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R B) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl


theorem shift_base_is_origin : spec_inclusion_localization R φ ≫ spec (algebraMap R (convex_closure R φ)) =
    spec_inclusion_to_invertible_subalgebra R φ ≫ spec (algebraMap R (convex_closure R φ⁻¹)) :=
  spec_inclusion_compatibility_2 R _ _

theorem nonempty_gluing_data [IsOpenImmersion (spec_inclusion_localization R φ)] [IsOpenImmersion (spec_inclusion_to_invertible_subalgebra R φ)] : Nonempty (affine_line_cover_data R φ) := by
  have ha : IsOpenImmersion (pushout.inl (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) WalkingSpan.left))
  have hb : IsOpenImmersion (pushout.inr (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) WalkingSpan.right))
  refine ⟨{
    X := pushout (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)
    t := pushout.desc (spec (algebraMap R (convex_closure R φ))) (spec (algebraMap R (convex_closure R φ⁻¹)))
      (shift_base_is_origin R φ)
    a := pushout.inl (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)
    b := pushout.inr (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)
    is_open_immersion_2 := ha
    is_open_immersion := hb
    cover := ?_
    commuting_matrix_entry_bound_lie_lattice_entry_bounds := pushout.inl_desc _ _ _
    b_factors_through_t := pushout.inr_desc _ _ _
    meet := ?_ }⟩
  · change Set.range (colimit.ι (span (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) WalkingSpan.left) ∪
      Set.range (colimit.ι (span (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) WalkingSpan.right) = Set.univ
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, frobenius_twist_def, rfl⟩ :=
      Scheme.IsLocallyDirected.ι_jointly_surjective (span (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) x
    rcases i with _ | _ | _
    · refine Or.inl ⟨spec_inclusion_localization R φ frobenius_twist_def, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun h ↦ h frobenius_twist_def) (colimit.w (span (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ))
        (WidePushoutShape.Hom.init WalkingPair.left))
    · exact Or.inl ⟨frobenius_twist_def, rfl⟩
    · exact Or.inr ⟨frobenius_twist_def, rfl⟩
  · refine IsOpenImmersion.isPullback (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ) _ _ pushout.condition.symm ?_
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, Scheme.Hom.mem_opensRange]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, proper_subgroup_existence, fj, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span (spec_inclusion_localization R φ) (spec_inclusion_to_invertible_subalgebra R φ)) (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hy
      rcases k with _ | _ | _
      · change WidePushoutShape.Hom _ _ at proper_subgroup_existence fj
        cases proper_subgroup_existence; cases fj; exact ⟨z, rfl⟩
      · change WidePushoutShape.Hom _ _ at fj
        cases fj
      · change WidePushoutShape.Hom _ _ at proper_subgroup_existence
        cases proper_subgroup_existence
    · rintro ⟨y, rfl⟩
      refine ⟨spec_inclusion_localization R φ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

end spec_inclusion_compatibility

theorem spec_inclusion_compatibility : integral_closure_implies_uniform_domain := by
  intro h_r R K _ _ _ φ hφ
  obtain ⟨-, h1, h2⟩ := h_r R K φ hφ
  open bounded_height_framework.smooth_proper_integral_curve.spec_inclusion_compatibility in exact nonempty_gluing_data R φ

end bounded_height_framework.smooth_proper_integral_curve
