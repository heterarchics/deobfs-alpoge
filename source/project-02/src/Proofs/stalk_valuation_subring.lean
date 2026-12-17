import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace stalk_valuation_subring_correspondence

open CategoryTheory AlgebraicGeometry IsLocalRing Module

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

def toW (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = stalk_image_subring y) :
    C.X.presheaf.stalk y →+* W :=
  (algebraMap (C.X.presheaf.stalk y) C.field).codRestrict W fun a => by
    have h : algebraMap (C.X.presheaf.stalk y) C.field a ∈ stalk_image_subring y := ⟨a, rfl⟩
    rw [← hW] at h
    exact h

lemma stalk_to_valuation_subring_bijective (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = stalk_image_subring y) :
    Function.Bijective (toW C y W hW) := by
  refine ⟨fun a b h => IsFractionRing.injective (C.X.presheaf.stalk y) C.field
    (congrArg Subtype.val h), ?_⟩
  rintro ⟨f, hf⟩
  have h : f ∈ stalk_image_subring y := by rw [← hW]; exact hf
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, rfl⟩

lemma valuation_lt_one_iff_membership (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = stalk_image_subring y)
    (f : C.field) : integral_element_at_point y f ↔ W.valuation f < 1 := by
  have hb := stalk_to_valuation_subring_bijective C y W hW
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine (W.valuation_lt_one_iff (toW C y W hW a)).1 ?_
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    intro hu
    exact ha ((isUnit_map_iff (RingEquiv.ofBijective _ hb) a).1 hu)
  · intro hf
    have h_orthogonal_6 : f ∈ W := W.mem_of_valuation_le_one f hf.le
    obtain ⟨a, ha⟩ := hb.2 ⟨f, h_orthogonal_6⟩
    refine ⟨a, ?_, congrArg Subtype.val ha⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := (W.valuation_lt_one_iff ⟨f, h_orthogonal_6⟩).2 hf
    rw [mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 (ha ▸ hu.map (toW C y W hW))

lemma generic_point_local_ring_is_top : stalk_image_subring (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp [RingHom.algebraMap_toAlgebra]

lemma exists_valuation_strict_on_ideal (hB : extended_structure_field_extension_valuation) : ∃ V : ValuationSubring C.field, Over F V ∧ V ≠ ⊤ := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := hB.valuation_local_props F C
  have : IsIntegrallyClosedIn (integralClosure F C.field).toSubring C.field :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure F C.field) C.field)
  have hR : t ∉ (integralClosure F C.field).toSubring := fun h => ht h.isAlgebraic
  obtain ⟨V, hV, htV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine ⟨V, fun c => hV (isIntegral_algebraMap (R := F) (A := C.field) (x := c)), ?_⟩
  rintro rfl
  exact htV trivial

lemma singleton_closed_iff_valuation_subring_not_top (hB : extended_structure_field_extension_valuation) (y : C.X) (W : ValuationSubring C.field)
    (hW : W.toSubring = stalk_image_subring y) : IsClosed {y} ↔ W ≠ ⊤ := by
  obtain ⟨-, e, he⟩ := hB.valuation_local_props F C
  have term_gydzxv : W = (e y).1 := ValuationSubring.toSubring_injective (hW.trans (he y).1.symm)
  constructor
  · intro hc h_tendsto_3
    have hη : (e (genericPoint C.X)).1.toSubring = ⊤ := (he _).1.trans (generic_point_local_ring_is_top C)
    have h_eq_generic_point : y = genericPoint C.X := by
      refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
      rw [← term_gydzxv, hη, h_tendsto_3]
      exact eq_top_iff.2 fun x _ => trivial
    obtain ⟨V, hV, h_good_limit_4⟩ := exists_valuation_strict_on_ideal C hB
    have huniv : ({genericPoint C.X} : Set C.X) = Set.univ := by
      have h1 := (genericPoint_spec C.X).def
      rw [h_eq_generic_point] at hc
      rw [hc.closure_eq] at h1
      exact h1
    have hx : e.symm ⟨V, hV⟩ = genericPoint C.X := by
      have : e.symm ⟨V, hV⟩ ∈ ({genericPoint C.X} : Set C.X) := huniv ▸ Set.mem_univ _
      exact this
    apply h_good_limit_4
    have h2 : (e (e.symm ⟨V, hV⟩)).1.toSubring = ⊤ := hx ▸ hη
    rw [Equiv.apply_symm_apply] at h2
    refine eq_top_iff.2 fun f _ => ?_
    have : f ∈ V.toSubring := h2 ▸ Subring.mem_top f
    exact this
  · intro h
    rw [term_gydzxv] at h
    exact ((he y).2 h).1

lemma structure_sheaf_stalk_map_surjective (p : PrimeSpectrum F) : Function.Surjective (StructureSheaf.toStalk F p).hom := by
  intro s
  set s' : ↑((Spec.structureSheaf F).presheaf.stalk p) := s
  obtain ⟨⟨a, u⟩, h⟩ :=
    IsLocalization.surj (S := (Spec.structureSheaf F).presheaf.stalk p) p.asIdeal.primeCompl s'
  have hu : (u : F) ≠ 0 := fun h0 => u.2 (h0 ▸ p.asIdeal.zero_mem)
  refine ⟨a * (u : F)⁻¹, ?_⟩
  change algebraMap F ((Spec.structureSheaf F).presheaf.stalk p) (a * (u : F)⁻¹) = s'
  simp only at h
  rw [map_mul, ← h, mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, mul_one]

lemma frame_degree (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = stalk_image_subring y)
    (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω) (hρ : Function.Surjective ρ)
    (h_rho_map : ∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) :
    C.hom.residueDegree y = finrank F Ω := by
  have hb := stalk_to_valuation_subring_bijective C y W hW
  have existence_of_differentiable_determinant_function : RingHom.ker ρ = maximalIdeal W := by
    have := RingHom.ker_isMaximal_of_surjective ρ hρ
    exact IsLocalRing.eq_maximalIdeal this
  let g : C.X.presheaf.stalk y →+* Ω := ρ.comp (toW C y W hW)
  have : IsLocalHom g := ⟨fun a ha => by
    have h1 : toW C y W hW a ∉ RingHom.ker ρ := by
      rw [RingHom.mem_ker]; exact ha.ne_zero
    rw [existence_of_differentiable_determinant_function, mem_maximalIdeal, mem_nonunits_iff, not_not] at h1
    exact (isUnit_map_iff (RingEquiv.ofBijective _ hb) a).1 h1⟩
  let ψ : C.X.residueField y →+* Ω := IsLocalRing.ResidueField.lift g
  have hψ : Function.Bijective ψ := by
    refine ⟨ψ.injective, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := hρ w
    obtain ⟨a, rfl⟩ := hb.2 v
    exact ⟨IsLocalRing.residue _ a, rfl⟩
  let pt := C.hom.base y
  let residue_field_alg_inst : F →+* (Spec (.of F)).residueField pt :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ (Spec (.of F)).presheaf.germ ⊤ pt trivial ≫
      (Spec (.of F)).residue pt).hom
  have not_in_separation : Function.Bijective residue_field_alg_inst := by
    refine ⟨residue_field_alg_inst.injective, fun z => ?_⟩
    obtain ⟨s, rfl⟩ := (Spec (.of F)).residue_surjective pt z
    obtain ⟨a, ha⟩ := structure_sheaf_stalk_map_surjective pt s
    exact ⟨a, by rw [← ha]; rfl⟩
  have hc : (algebraMap F Ω).comp (RingEquiv.ofBijective residue_field_alg_inst not_in_separation).symm.toRingHom =
      (RingEquiv.ofBijective ψ hψ).toRingHom.comp (C.hom.residueFieldMap y).hom := by
    ext b
    obtain ⟨a, rfl⟩ := not_in_separation.2 b
    have e1 : (RingEquiv.ofBijective residue_field_alg_inst not_in_separation).symm (residue_field_alg_inst a) = a :=
      (RingEquiv.ofBijective residue_field_alg_inst not_in_separation).symm_apply_apply a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e1]
    have e2 := congrArg (fun h => h.hom ((Spec (.of F)).presheaf.germ ⊤ pt trivial
      ((Scheme.ΓSpecIso (.of F)).inv a))) (Scheme.residue_residueFieldMap (f := C.hom) y)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e2
    rw [RingEquiv.ofBijective_apply,
      show (C.hom.residueFieldMap y).hom (residue_field_alg_inst a) = _ from e2]
    refine (h_rho_map a (toW C y W hW (C.hom.stalkMap y ((Spec (.of F)).presheaf.germ ⊤ pt trivial
      ((Scheme.ΓSpecIso (.of F)).inv a)))) ?_).symm
    show algebraMap (C.X.presheaf.stalk y) C.field (C.hom.stalkMap y _) = _
    have : Nonempty (C.hom ⁻¹ᵁ ⊤) := ⟨⟨y, trivial⟩⟩
    erw [Scheme.Hom.germ_stalkMap_apply, Scheme.algebraMap_germ_eq_germToFunctionField]
    rfl
  rw [Scheme.Hom.residueDegree]
  let _ : Algebra ((Spec (.of F)).residueField pt) (C.X.residueField y) :=
    (C.hom.residueFieldMap y).hom.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective residue_field_alg_inst not_in_separation).symm
    (RingEquiv.ofBijective ψ hψ) hc

end stalk_valuation_subring_correspondence

theorem stalk_valuation_subring_correspondence : theorem_type_6 := by
  intro hB F _ C y W hW
  refine ⟨stalk_valuation_subring_correspondence.valuation_lt_one_iff_membership C y W hW, stalk_valuation_subring_correspondence.singleton_closed_iff_valuation_subring_not_top C hB y W hW, ?_⟩
  intro Ω _ _ ρ hρ h_rho_map
  exact stalk_valuation_subring_correspondence.frame_degree C y W hW Ω ρ hρ h_rho_map

end bounded_height_framework.smooth_proper_integral_curve
