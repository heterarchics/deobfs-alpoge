import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace base_change_over_spec

section

open CartesianMonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : geometrically_integral_proper_over_spec k}

abbrev gen (R k : Type) [Field k] [CommRing R] [Algebra R k] : Spec (.of k) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R k))

abbrev over_spec_R_from_N (𝒩 : smooth_model_structure A R) : Over (Spec (.of R)) := Over.mk 𝒩.hom

abbrev ef (k : Type) [Field k] [Algebra R k] (X : Over (Spec (.of R))) : Over (Spec (.of k)) :=
  Over.mk (pullback.snd X.hom (gen R k))

def hom_to_matroid (X : Over (Spec (.of R))) : Over.mk ((ef k X).hom ≫ gen R k) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (𝒩 : smooth_model_structure A R)

def scaled_base_point {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P : Over.mk y ⟶ A.toOver) :
    Over.mk (y ≫ gen R k) ⟶ over_spec_R_from_N 𝒩 :=
  Over.homMk (P.left ≫ 𝒩.build_monic_poly) (by
    have h := Over.w P
    simp only [Over.mk_hom] at h ⊢
    rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, h])

lemma away_ring_hom_ext {T : Over (Spec (.of k))} {u v : T ⟶ A.toOver}
    (h : u.left ≫ 𝒩.build_monic_poly = v.left ≫ 𝒩.build_monic_poly) : u = v :=
  Over.OverMorphism.ext (𝒩.isPullback.hom_ext h (by rw [Over.w u, Over.w v]))

lemma lift_morphism_injective {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {P Q : Over.mk y ⟶ A.toOver}
    (h : scaled_base_point 𝒩 P = scaled_base_point 𝒩 Q) : P = Q :=
  away_ring_hom_ext 𝒩 (congrArg CommaMorphism.left h)

def product_at_index_definition {X : Over (Spec (.of R))} (h : X ⟶ over_spec_R_from_N 𝒩) : ef k X ⟶ A.toOver :=
  Over.homMk (𝒩.isPullback.lift (pullback.fst _ _ ≫ h.left) (pullback.snd _ _) (by
    have e := Over.w h
    simp only [Over.mk_hom] at e
    rw [Category.assoc, e]; exact pullback.condition)) (𝒩.isPullback.lift_snd _ _ _)

@[simp] lemma descend_morphism_composition_law {X : Over (Spec (.of R))} (h : X ⟶ over_spec_R_from_N 𝒩) :
    (product_at_index_definition 𝒩 h).left ≫ 𝒩.build_monic_poly = pullback.fst _ _ ≫ h.left := by
  simp [product_at_index_definition]

lemma lift_descend_identity {X : Over (Spec (.of R))} (h : X ⟶ over_spec_R_from_N 𝒩) : scaled_base_point 𝒩 (product_at_index_definition 𝒩 h) = hom_to_matroid X ≫ h := by
  ext; simp [scaled_base_point, hom_to_matroid]

variable {𝒩}

lemma floor_div_unique (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ over_spec_R_from_N 𝒩}
    (h : hom_to_matroid (k := k) X ≫ f = hom_to_matroid X ≫ g) : f = g := by
  have h' : pullback.fst X.hom (gen R k) ≫ f.left = pullback.fst _ _ ≫ g.left :=
    congrArg CommaMorphism.left h
  obtain ⟨F, -, hF⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) (product_at_index_definition 𝒩 f).left (Over.w (product_at_index_definition 𝒩 f))
  apply Over.OverMorphism.ext
  rw [hF f.left ⟨Over.w f, (descend_morphism_composition_law 𝒩 f).symm⟩,
    hF g.left ⟨Over.w g, h'.symm.trans (descend_morphism_composition_law 𝒩 f).symm⟩]

lemma smooth_descend_injective (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ over_spec_R_from_N 𝒩}
    (h : product_at_index_definition 𝒩 f = product_at_index_definition 𝒩 g) : f = g :=
  floor_div_unique hN (by rw [← lift_descend_identity, ← lift_descend_identity, h])

lemma smooth_descend_surjective_base_change_over_spec (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {X : Over (Spec (.of R))} [Smooth X.hom]
    (u : ef k X ⟶ A.toOver) : ∃ f : X ⟶ over_spec_R_from_N 𝒩, product_at_index_definition 𝒩 f = u := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) u.left (Over.w u)
  exact ⟨Over.homMk F h1, away_ring_hom_ext 𝒩 (by rw [descend_morphism_composition_law]; exact h2)⟩

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : geometrically_integral_proper_over_spec k}

instance smooth_tensor_product {S : Scheme.{0}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]; infer_instance

instance smooth_tensor_unit_hom {S : Scheme.{0}} : Smooth (𝟙_ (Over S)).hom := by
  rw [Over.tensorUnit_hom]
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

instance smooth_group_object_hom (𝒩 : smooth_model_structure A R) : Smooth (over_spec_R_from_N 𝒩).hom := 𝒩.smooth

variable {𝒩 : smooth_model_structure A R}

lemma evaluation_preserves_mul_and_one (hB : ring_hom_group_scheme_pullback_iso) [law : GrpObj (over_spec_R_from_N 𝒩)] (hL : coupling_measure_structure 𝒩 law)
    {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P Q : Over.mk y ⟶ A.toOver) :
    scaled_base_point 𝒩 (P * Q) = scaled_base_point 𝒩 P * scaled_base_point 𝒩 Q ∧ scaled_base_point 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (Over.mk 𝒩.hom)) Y y (y ≫ gen R k) rfl
  have key : ∀ P : Over.mk y ⟶ A.toOver, B (P ≫ φ.hom.hom) = scaled_base_point 𝒩 P := fun P => by
    apply Over.OverMorphism.ext
    rw [hB]
    exact (Category.assoc _ _ _).trans (congrArg (Over.Hom.left P ≫ ·) hφ)
  refine ⟨?_, ?_⟩
  · rw [← key, ← key, ← key, MonObj.mul_comp, map_mul]
  · rw [← key, MonObj.one_comp, map_one]

lemma evaluation_composed_with_multiplication (hB : ring_hom_group_scheme_pullback_iso) [law : GrpObj (over_spec_R_from_N 𝒩)] (hL : coupling_measure_structure 𝒩 law) :
    hom_to_matroid (k := k) (over_spec_R_from_N 𝒩 ⊗ over_spec_R_from_N 𝒩) ≫ μ = scaled_base_point 𝒩 (product_at_index_definition 𝒩 (fst _ _) * product_at_index_definition 𝒩 (snd _ _)) := by
  rw [(evaluation_preserves_mul_and_one hB hL _ _).1, lift_descend_identity, lift_descend_identity, CategoryTheory.Hom.mul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id]

lemma unique_by_step (hN : 𝒩.unique_extension_property_neron_model_extension_sets) (hB : ring_hom_group_scheme_pullback_iso) (l₁ l₂ : GrpObj (over_spec_R_from_N 𝒩))
    (h₁ : coupling_measure_structure 𝒩 l₁) (h₂ : coupling_measure_structure 𝒩 l₂) : l₁ = l₂ := by
  apply GrpObj.ext
  apply MonObj.ext
  apply floor_div_unique (k := k) hN
  rw [evaluation_composed_with_multiplication (law := l₁) hB h₁, evaluation_composed_with_multiplication (law := l₂) hB h₂]

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : geometrically_integral_proper_over_spec k}
  {𝒩 : smooth_model_structure A R}

def base_change_morphism_base_change_over_spec {X Z : Over (Spec (.of R))} (h : X ⟶ Z) : ef k X ⟶ ef k Z :=
  Over.homMk (pullback.lift (pullback.fst X.hom (gen R k) ≫ h.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition)) (pullback.lift_snd _ _ _)

lemma evaluation_naturality_x {X Z : Over (Spec (.of R))} (h : X ⟶ Z) (f : Z ⟶ over_spec_R_from_N 𝒩) :
    product_at_index_definition 𝒩 (h ≫ f) = base_change_morphism_base_change_over_spec h ≫ product_at_index_definition 𝒩 f :=
  away_ring_hom_ext 𝒩 (by
    simp only [base_change_morphism_base_change_over_spec, Over.comp_left, Over.homMk_left, Category.assoc, descend_morphism_composition_law]
    rw [pullback.lift_fst_assoc, Category.assoc])

def ext' (hN : 𝒩.unique_extension_property_neron_model_extension_sets) (X : Over (Spec (.of R))) [Smooth X.hom] (u : ef k X ⟶ A.toOver) :
    X ⟶ over_spec_R_from_N 𝒩 :=
  (smooth_descend_surjective_base_change_over_spec hN u).choose

lemma ext_evaluation_roundtrip (hN : 𝒩.unique_extension_property_neron_model_extension_sets) (X : Over (Spec (.of R))) [Smooth X.hom]
    (u : ef k X ⟶ A.toOver) : product_at_index_definition 𝒩 (ext' hN X u) = u :=
  (smooth_descend_surjective_base_change_over_spec hN u).choose_spec

def group_identity (hN : 𝒩.unique_extension_property_neron_model_extension_sets) : 𝟙_ _ ⟶ over_spec_R_from_N 𝒩 := ext' hN _ 1

def group_multiplication (hN : 𝒩.unique_extension_property_neron_model_extension_sets) : over_spec_R_from_N 𝒩 ⊗ over_spec_R_from_N 𝒩 ⟶ over_spec_R_from_N 𝒩 :=
  ext' hN _ (product_at_index_definition 𝒩 (fst _ _) * product_at_index_definition 𝒩 (snd _ _))

def group_inverse (hN : 𝒩.unique_extension_property_neron_model_extension_sets) : over_spec_R_from_N 𝒩 ⟶ over_spec_R_from_N 𝒩 := ext' hN _ (product_at_index_definition 𝒩 (𝟙 _))⁻¹

lemma identity_law (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {X : Over (Spec (.of R))} (h : X ⟶ 𝟙_ _) :
    product_at_index_definition 𝒩 (h ≫ group_identity hN) = 1 := by
  rw [evaluation_naturality_x, group_identity, ext_evaluation_roundtrip, MonObj.comp_one]

lemma multiplication_law (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {X : Over (Spec (.of R))} (h : X ⟶ over_spec_R_from_N 𝒩 ⊗ over_spec_R_from_N 𝒩) :
    product_at_index_definition 𝒩 (h ≫ group_multiplication hN) = product_at_index_definition 𝒩 (h ≫ fst _ _) * product_at_index_definition 𝒩 (h ≫ snd _ _) := by
  rw [evaluation_naturality_x, group_multiplication, ext_evaluation_roundtrip, MonObj.comp_mul, ← evaluation_naturality_x, ← evaluation_naturality_x]

lemma inverse_law (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {X : Over (Spec (.of R))} (h : X ⟶ over_spec_R_from_N 𝒩) :
    product_at_index_definition 𝒩 (h ≫ group_inverse hN) = (product_at_index_definition 𝒩 h)⁻¹ := by
  rw [evaluation_naturality_x, group_inverse, ext_evaluation_roundtrip, GrpObj.comp_inv, ← evaluation_naturality_x, Category.comp_id]

abbrev C_measure_equals (hN : 𝒩.unique_extension_property_neron_model_extension_sets) : GrpObj (over_spec_R_from_N 𝒩) where
  one := group_identity hN
  mul := group_multiplication hN
  inv := group_inverse hN
  one_mul := smooth_descend_injective hN (by
    rw [multiplication_law, whiskerRight_fst, whiskerRight_snd, identity_law, _root_.one_mul, leftUnitor_hom])
  mul_one := smooth_descend_injective hN (by
    rw [multiplication_law, whiskerLeft_fst, whiskerLeft_snd, identity_law, _root_.mul_one, rightUnitor_hom])
  mul_assoc := smooth_descend_injective hN (by
    rw [multiplication_law, whiskerRight_fst, whiskerRight_snd, multiplication_law, ← Category.assoc, multiplication_law,
      Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      multiplication_law, associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, _root_.mul_assoc])
  left_inv := smooth_descend_injective hN (by
    rw [multiplication_law, lift_fst, lift_snd, identity_law, ← Category.id_comp (group_inverse hN), inverse_law,
      inv_mul_cancel])
  right_inv := smooth_descend_injective hN (by
    rw [multiplication_law, lift_fst, lift_snd, identity_law, ← Category.id_comp (group_inverse hN), inverse_law,
      mul_inv_cancel])

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : geometrically_integral_proper_over_spec k}
  {𝒩 : smooth_model_structure A R}

def lift_to_base_change_over {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) : Over.mk y ⟶ ef k Z :=
  Over.homMk (pullback.lift L.left y (Over.w L)) (pullback.lift_snd _ _ _)

lemma lift_compose_eq_original {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) (f : Z ⟶ over_spec_R_from_N 𝒩) : scaled_base_point 𝒩 (lift_to_base_change_over L ≫ product_at_index_definition 𝒩 f) = L ≫ f := by
  ext
  simp only [scaled_base_point, lift_to_base_change_over, Over.comp_left, Over.homMk_left, Category.assoc, descend_morphism_composition_law]
  rw [pullback.lift_fst_assoc]

lemma separation_of_morphisms (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)}
    (P Q : Over.mk y ⟶ A.toOver) : letI := C_measure_equals hN; scaled_base_point 𝒩 (P * Q) = scaled_base_point 𝒩 P * scaled_base_point 𝒩 Q := by
  let := C_measure_equals hN
  have hP : lift_to_base_change_over (lift (scaled_base_point 𝒩 P) (scaled_base_point 𝒩 Q)) ≫ product_at_index_definition 𝒩 (fst _ _) = P :=
    lift_morphism_injective 𝒩 (by rw [lift_compose_eq_original, lift_fst])
  have hQ : lift_to_base_change_over (lift (scaled_base_point 𝒩 P) (scaled_base_point 𝒩 Q)) ≫ product_at_index_definition 𝒩 (snd _ _) = Q :=
    lift_morphism_injective 𝒩 (by rw [lift_compose_eq_original, lift_snd])
  have e : scaled_base_point 𝒩 P * scaled_base_point 𝒩 Q = scaled_base_point 𝒩 (lift_to_base_change_over (lift (scaled_base_point 𝒩 P) (scaled_base_point 𝒩 Q)) ≫ product_at_index_definition 𝒩 (group_multiplication hN)) :=
    (lift_compose_eq_original _ (group_multiplication hN)).symm
  rw [e, group_multiplication, ext_evaluation_roundtrip, MonObj.comp_mul, hP, hQ]

lemma separation_instance (hN : 𝒩.unique_extension_property_neron_model_extension_sets) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} :
    letI := C_measure_equals hN; scaled_base_point 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  let := C_measure_equals hN
  have e : (1 : Over.mk (y ≫ gen R k) ⟶ over_spec_R_from_N 𝒩) = scaled_base_point 𝒩 (lift_to_base_change_over (toUnit _) ≫ product_at_index_definition 𝒩 (group_identity hN)) :=
    (lift_compose_eq_original _ (group_identity hN)).symm
  rw [e, group_identity, ext_evaluation_roundtrip, MonObj.comp_one]

variable (𝒩) in
def group_obj_to_over_morphism [GrpObj (over_spec_R_from_N 𝒩)] : A.toOver ⟶ (map_graded_complex (algebraMap R k) (Grp.mk (over_spec_R_from_N 𝒩))).X :=
  Over.homMk 𝒩.isPullback.isoPullback.hom 𝒩.isPullback.isoPullback_hom_snd

lemma property_holds_base_change_over_spec (hB : ring_hom_group_scheme_pullback_iso) (hN : 𝒩.unique_extension_property_neron_model_extension_sets) : coupling_measure_structure 𝒩 (C_measure_equals hN) := by
  let := C_measure_equals hN
  have key : ∀ T : Over (Spec (.of k)),
      ∃ B : (T ⟶ (map_graded_complex (algebraMap R k) (Grp.mk (over_spec_R_from_N 𝒩))).X) ≃*
        (Over.mk (T.hom ≫ gen R k) ⟶ over_spec_R_from_N 𝒩),
        ∀ u : T ⟶ A.toOver, B (u ≫ group_obj_to_over_morphism 𝒩) = scaled_base_point 𝒩 (y := T.hom) u := by
    intro T
    obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (over_spec_R_from_N 𝒩)) T.left T.hom (T.hom ≫ gen R k) rfl
    refine ⟨B, fun u => Over.OverMorphism.ext ?_⟩
    rw [hB]
    simp only [group_obj_to_over_morphism, scaled_base_point, Over.homMk_left]
    exact congrArg (u.left ≫ ·) 𝒩.isPullback.isoPullback_hom_fst
  have cone_one_f : η ≫ group_obj_to_over_morphism 𝒩 = η[(map_graded_complex (algebraMap R k) (Grp.mk (over_spec_R_from_N 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (𝟙_ (Over (Spec (.of k))))
    apply B.injective
    rw [hB', MonObj.one_eq_one (M := A.toOver)]
    refine (separation_instance hN).trans ?_
    rw [MonObj.one_eq_one, map_one]
  have cone_mul_f : μ ≫ group_obj_to_over_morphism 𝒩 =
      (group_obj_to_over_morphism 𝒩 ⊗ₘ group_obj_to_over_morphism 𝒩) ≫ μ[(map_graded_complex (algebraMap R k) (Grp.mk (over_spec_R_from_N 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (A.toOver ⊗ A.toOver)
    apply B.injective
    have e1 : (μ : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← lift_fst_comp_snd_comp, ← CategoryTheory.Hom.mul_def, map_mul, hB', hB', hB', e1]
    exact separation_of_morphisms hN _ _
  exact ⟨Grp.homMk'' (A := Grp.mk A.toOver) (B := map_graded_complex (algebraMap R k) (Grp.mk (over_spec_R_from_N 𝒩)))
    (group_obj_to_over_morphism 𝒩) cone_one_f cone_mul_f, 𝒩.isPullback.isoPullback_hom_fst⟩

end

end base_change_over_spec

theorem main_result_3 : pullback_iso_implies_unique_group_law := by
  intro hB k R _ _ _ A 𝒩 hN
  exact ⟨base_change_over_spec.C_measure_equals hN, base_change_over_spec.property_holds_base_change_over_spec hB hN,
    fun l hl => base_change_over_spec.unique_by_step hN hB l _ hl (base_change_over_spec.property_holds_base_change_over_spec hB hN)⟩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
