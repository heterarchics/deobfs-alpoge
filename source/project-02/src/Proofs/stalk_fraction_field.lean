import Proofs.valuation_ring_axiom_levels

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.proper_morphism_affine_chart_localization
open CategoryTheory AlgebraicGeometry smooth_proper_integral_curve

variable {F : Type} [Field F] (M : proper_integral_group_object_etale_derivations_galois_spectrum F)

def pair_shift : M.X.presheaf.stalk (genericPoint M.X) ⟶ .of F := CommRingCat.ofHom M.ι

def scaled_y0 : Spec (.of F) ⟶ M.X :=
  Spec.map (pair_shift M) ≫ M.X.fromSpecStalk (genericPoint M.X)

def center_subring (y : M.X) : M.X.presheaf.stalk y ⟶ .of F :=
  M.X.presheaf.stalkSpecializes ((genericPoint_spec M.X).specializes trivial) ≫
    pair_shift M

theorem stalk_to_fraction_field_eq_comap (y : M.X) (a : M.X.presheaf.stalk y) : center_subring M y a = M.ι (algebraMap _ _ a) := rfl

theorem spec_map_stalk_compose_fromSpec (y : M.X) : Spec.map (center_subring M y) ≫ M.X.fromSpecStalk y = scaled_y0 M := by
  rw [center_subring, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, scaled_y0]

theorem one_relation_implies_mem {y : M.X} {x : F} : x ∈ M.computable_with_exp_bound y ↔ ∃ a, center_subring M y a = x := by
  simp [proper_integral_group_object_etale_derivations_galois_spectrum.computable_with_exp_bound, stalk_image_subring, ← stalk_to_fraction_field_eq_comap]

theorem stalk_to_fraction_field_injective (y : M.X) : Function.Injective (center_subring M y) :=
  M.ι.injective.comp (IsFractionRing.injective (M.X.presheaf.stalk y) M.X.functionField)

def ev {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Γ(M.X, U) ⟶ .of F :=
  M.X.presheaf.germ U _ h ≫ pair_shift M

theorem ev_spec_map_fromSpec {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) :
    Spec.map (ev M h) ≫ hU.fromSpec = scaled_y0 M := by
  rw [ev, Spec.map_comp, Category.assoc, scaled_y0, ← hU.fromSpecStalk_eq_fromSpecStalk h]
  rfl

theorem ev_range_eq_image {U : M.X.Opens} (h : genericPoint M.X ∈ U) : M.ι '' degree_submodule U = (ev M h).hom.range := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨h, a, rfl⟩, rfl⟩

theorem ev_injective {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Function.Injective (ev M h) :=
  M.ι.injective.comp (germ_injective_of_isIntegral M.X _ h)

theorem push_single_eval (p : Spec (.of F)) : scaled_y0 M p = genericPoint M.X := by
  rw [scaled_y0, Scheme.Hom.comp_apply]
  convert Scheme.fromSpecStalk_closedPoint (X := M.X) (x := genericPoint M.X)
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum M.X.functionField) _ _)

instance : IsDominant (scaled_y0 M) := by
  refine ⟨Dense.mono (s₁ := {genericPoint M.X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨IsLocalRing.closedPoint F, push_single_eval M _⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec M.X).def

instance : M.X.IsSeparated := ⟨by
  rw [← Limits.terminal.comp_from M.b]
  infer_instance⟩

theorem compatibility_iff_commute {F' : Type} [Field F'] (i : F →+* F') (M' : proper_integral_group_object_etale_derivations_galois_spectrum F') (π : M'.X ⟶ M.X) (y : M'.X) :
    (∀ a : M.X.presheaf.stalk (π y), M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))) ↔
      scaled_y0 M' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ scaled_y0 M := by
  rw [← spec_map_stalk_compose_fromSpec M' y, ← spec_map_stalk_compose_fromSpec M (π y), Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h
    ext a
    exact h a
  · intro h a
    exact congrArg (fun f => f.hom a) h

def val_subring_condition (W : ValuationSubring F) (y : M.X) : Prop := valuation_dominance_condition_main_multivariable_approximation W (M.computable_with_exp_bound y : Set F)

theorem degree_sublattice_existence (y : M.X) : ∃ W, val_subring_condition M W y := by
  let A : LocalSubring F := .range (center_subring M y).hom
  obtain ⟨W, hW⟩ := A.exists_le_valuationSubring
  obtain ⟨h, hl⟩ := LocalSubring.le_def.1 hW
  have e : ∀ x, x ∈ M.computable_with_exp_bound y ↔ x ∈ A.toSubring := fun x => by
    rw [one_relation_implies_mem]; rfl
  refine ⟨W, fun x hx => h ((e x).1 hx), fun f hf h1 => ?_⟩
  have hu : IsUnit (Subring.inclusion h ⟨f, (e f).1 hf⟩) := (W.valuation_eq_one_iff ⟨f, h ((e f).1 hf)⟩).2 h1
  obtain ⟨u, hu⟩ := (hl.1 _ hu).exists_right_inv
  have : f * u = 1 := congrArg Subtype.val hu
  rw [← eq_inv_of_mul_eq_one_right this]
  exact (e _).2 u.2

theorem valuation_unit_preserved_under_ring_hom {K : Type} [Field K] (W : ValuationSubring F) (i : K →+* F) {f : K}
    (h : (W.comap i).valuation f = 1) : W.valuation (i f) = 1 := by
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => by simp [e] at h
  have h1 : f ∈ W.comap i := ((W.comap i).valuation_le_one_iff f).1 h.le
  have h2 : f⁻¹ ∈ W.comap i := ((W.comap i).valuation_le_one_iff _).1 (by simp [h])
  have h3 := (W.valuation_le_one_iff _).2 h1
  have h4 := (W.valuation_le_one_iff (i f⁻¹)).2 h2
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using pair_zero_eq_encode_decode_state)] at h4
  exact le_antisymm h3 h4

theorem point_in_affine_open_via_valuation_subring {W : ValuationSubring F} {y : M.X} (h : val_subring_condition M W y) {U : M.X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint M.X ∈ U) (hA : M.ι '' degree_submodule U ⊆ W) : y ∈ U := by
  have d : valuation_dominance_condition_main_multivariable_approximation (W.comap M.ι) (stalk_image_subring y) := by
    refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf h1 => ?_⟩
    obtain ⟨g, hg, e⟩ := h.2 _ ⟨f, hf, rfl⟩ (valuation_unit_preserved_under_ring_hom W _ h1)
    rwa [M.ι.injective (e.trans (map_inv₀ _ _).symm)] at hg
  obtain ⟨h1, -, h2⟩ := generic_point_regular_function_valuation ℚ M.X M.b U hη
  have hs : degree_submodule U ⊆ W.comap M.ι := fun x hx => hA ⟨x, hx, rfl⟩
  obtain ⟨x, hx, formal_derivative_of_bivariate_poly⟩ := (h2 hU).2 _ hs
  exact ((spec_map_valuation_centered ℚ M.X M.b (W.comap M.ι) fun a => hs (h1 a)).unique formal_derivative_of_bivariate_poly d) ▸ hx

theorem val_subring_condition.mem_3 {M : proper_integral_group_object_etale_derivations_galois_spectrum F} {W : ValuationSubring F} {y : M.X} (h : val_subring_condition M W y) {U : M.X.Opens} {A : Subring F}
    (hU : M.good_parametrization_structure U A) (hA : A ≤ W.toSubring) : y ∈ U := point_in_affine_open_via_valuation_subring M h hU.1 hU.2.1 (hU.2.2.1 ▸ hA)

theorem affine_open_contains_evaluation_range {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) : M.good_parametrization_structure U (ev M h).hom.range := by
  refine ⟨hU, h, ev_range_eq_image M h, fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩⟩
  · have hx' : x ∈ M.ι '' degree_submodule U := by rw [ev_range_eq_image M h]; exact hx
    obtain ⟨g, hg, rfl⟩ := hx'
    exact ⟨g, ((generic_point_regular_function_valuation ℚ M.X M.b U h).2.1 g).1 hg y hy, rfl⟩
  · obtain ⟨W, hW⟩ := degree_sublattice_existence M y
    refine point_in_affine_open_via_valuation_subring M hW hU h ?_
    rw [ev_range_eq_image M h]
    exact fun x hx => hW.1 (hy hx)

theorem admissible_schemes_isomorphic {X : Scheme.{0}} {B : CommRingCat.{0}} (a : Spec B ⟶ X) [IsOpenImmersion a] :
    ∃ e : Γ(X, a.opensRange) ⟶ B, Function.Bijective e ∧ Spec.map e ≫ (isAffineOpen_opensRange a).fromSpec = a := by
  let j := IsOpenImmersion.isoOfRangeEq a (isAffineOpen_opensRange a).fromSpec
    (by rw [IsAffineOpen.range_fromSpec]; rfl)
  obtain ⟨e, he⟩ := Spec.map_surjective j.hom
  have : IsIso (Spec.map e) := he ▸ inferInstance
  refine ⟨e, ?_, by rw [he]; exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  have : IsIso e := isIso_SpecMap_iff.1 this |> fun h => (ConcreteCategory.isIso_iff_bijective e).2 h
  exact ConcreteCategory.bijective_of_isIso e

theorem closed_open_immersion_compatibility {P : Scheme.{0}} (c : M.X ⟶ P) [IsClosedImmersion c] {B : CommRingCat.{0}} (a : Spec B ⟶ P)
    [IsOpenImmersion a] (φ : B ⟶ .of F) (h : Spec.map φ ≫ a = scaled_y0 M ≫ c) :
    M.good_parametrization_structure (c ⁻¹ᵁ a.opensRange) φ.hom.range := by
  have hV := isAffineOpen_opensRange a
  have hU : IsAffineOpen (c ⁻¹ᵁ a.opensRange) := hV.preimage c
  have hη : genericPoint M.X ∈ c ⁻¹ᵁ a.opensRange := by
    obtain ⟨p⟩ : Nonempty (Spec (.of F)) := inferInstance
    refine ⟨Spec.map φ p, ?_⟩
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, push_single_eval]
  obtain ⟨e, he, ha⟩ := admissible_schemes_isomorphic a
  have key : c.app a.opensRange ≫ ev M hη = e ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ha, h,
      c.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec c hV hU, ← Category.assoc, ev_spec_map_fromSpec]
  convert affine_open_contains_evaluation_range M hU hη using 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := he.2 b
    exact ⟨_, congrArg (fun f => f.hom b) key⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := c.app_surjective _ hV b
    exact ⟨_, congrArg (fun f => f.hom b) key.symm⟩

theorem spec_open_immersion_existence {U : M.X.Opens} {A : Subring F} (h : M.good_parametrization_structure U A) : ∃ χ : Spec (.of A) ⟶ M.X,
    IsOpenImmersion χ ∧ Set.range χ = U ∧ Spec.map (CommRingCat.ofHom A.subtype) ≫ χ = scaled_y0 M := by
  obtain ⟨hU, hη, hA, -⟩ := h
  rw [ev_range_eq_image M hη] at hA
  have hA := SetLike.coe_injective hA
  subst hA
  let e : Γ(M.X, U) ≅ .of (ev M hη).hom.range := (RingEquiv.ofBijective (ev M hη).hom.rangeRestrict
    ⟨fun a b h => ev_injective M hη (congrArg Subtype.val h), (ev M hη).hom.rangeRestrict_surjective⟩).toCommRingCatIso
  refine ⟨Spec.map e.hom ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, (Spec.map e.hom).surjective.range_comp, hU.range_fromSpec]
  · rw [← Category.assoc, ← Spec.map_comp, ← ev_spec_map_fromSpec M hU hη]
    rfl

end bounded_height_framework.filter_structure_shift_lift_convexity.proper_morphism_affine_chart_localization
