import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Proofs.compatible_morphism_props

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F}

noncomputable abbrev geometric_fiber_over_algebraic_closure (A : proper_integral_group_object_etale_derivations_galois_spectrum K) : Scheme.{0} :=
  pullback A.X.hom (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q))

instance : IsIntegral (geometric_fiber_over_algebraic_closure A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def point_to_fiber (x : over_category_object_from_ring_hom a ⟶ A.X) : additive_monoid_hom_to_obj A a := Additive.ofMul x

theorem ring_hom_id_comp_algebra_map (K : intermediate_field_Q_galois_automorphisms_alg_closure) :
    (RingHom.id alg_closure_Q).comp (algebraMap K alg_closure_Q) = algebraMap K alg_closure_Q := rfl

noncomputable def lift_to_geometric_fiber (e : alg_closure_Q →+* Ω) (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (P : additive_monoid_hom_to_obj A a) :
    Spec (.of Ω) ⟶ geometric_fiber_over_algebraic_closure A :=
  pullback.lift P.to_left_component (spec_map_of_ring_hom_etale_derivations_galois_spectrum e) (by
    rw [polarization_base_change, spec_map_comp_etale_derivations_galois_spectrum, ha])

@[reassoc] theorem lift_fst_projection (e : alg_closure_Q →+* Ω) (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (P : additive_monoid_hom_to_obj A a) :
    lift_to_geometric_fiber e ha P ≫ pullback.fst _ _ = P.to_left_component := pullback.lift_fst _ _ _

@[reassoc] theorem lift_snd_projection (e : alg_closure_Q →+* Ω) (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (P : additive_monoid_hom_to_obj A a) :
    lift_to_geometric_fiber e ha P ≫ pullback.snd _ _ = spec_map_of_ring_hom_etale_derivations_galois_spectrum e := pullback.lift_snd _ _ _

theorem spec_map_id_is_identity (R : Type) [CommRing R] : spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id R) = 𝟙 _ := by
  simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]

variable {φ φ' : height_one_spectrum_adic A →+ height_one_spectrum_adic B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of alg_closure_Q))

noncomputable def over_morphism_from_compatible_map {e : alg_closure_Q →+* Ω} (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_of_ring_hom_etale_derivations_galois_spectrum e) :
    over_category_object_from_ring_hom a ⟶ Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = spec_map_of_ring_hom_etale_derivations_galois_spectrum a
    rw [reassoc_of% hs, spec_map_comp_etale_derivations_galois_spectrum, ha])

end Add

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F}

theorem separated_routine_equality {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of alg_closure_Q))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of alg_closure_Q) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def spec_map_to_fiber_point (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = spec_map_of_ring_hom_etale_derivations_galois_spectrum a) : additive_monoid_hom_to_obj A a :=
  point_to_fiber (Over.homMk m h)

theorem morphism_equality_on_fiber_points {f g : geometric_fiber_over_algebraic_closure A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : height_one_spectrum_adic A,
      lift_to_geometric_fiber (RingHom.id alg_closure_Q) (ring_hom_id_comp_algebra_map K) P ≫ f = lift_to_geometric_fiber
      (RingHom.id alg_closure_Q) (ring_hom_id_comp_algebra_map K) P ≫ g) : f = g := by
  refine separated_routine_equality (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = lift_to_geometric_fiber (RingHom.id alg_closure_Q) (ring_hom_id_comp_algebra_map K)
    (spec_map_to_fiber_point (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [lift_fst_projection]; rfl) (by rw [lift_snd_projection, spec_map_id_is_identity, hs])
  rw [e]
  exact H _

variable {φ φ' : height_one_spectrum_adic A →+ height_one_spectrum_adic B}

noncomputable def choose_morphism_from_embedding (h : compatible_morphism_def φ) : geometric_fiber_over_algebraic_closure A ⟶ B.X.left := h.choose

@[reassoc] theorem base_change_morphism_commutes (h : compatible_morphism_def φ) :
    choose_morphism_from_embedding h ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap F alg_closure_Q) :=
      h.choose_spec.1

theorem base_change_identity_is_phi (h : compatible_morphism_def φ) (P : height_one_spectrum_adic A) :
    lift_to_geometric_fiber (RingHom.id alg_closure_Q) (ring_hom_id_comp_algebra_map K) P ≫ choose_morphism_from_embedding h =
    (φ P).to_left_component :=
  (h.choose_spec.2 P _ (lift_fst_projection _ _ _) (by rw [lift_snd_projection, spec_map_id_is_identity])).symm

noncomputable def base_change_map (h : compatible_morphism_def φ) (e : alg_closure_Q →+* Ω)
    (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (hb : e.comp (algebraMap F alg_closure_Q) = b) (P : additive_monoid_hom_to_obj A a) : additive_monoid_hom_to_obj B b :=
  spec_map_to_fiber_point (lift_to_geometric_fiber e ha P ≫ choose_morphism_from_embedding h) (by
    rw [Category.assoc, base_change_morphism_commutes, lift_snd_projection_assoc, spec_map_comp_etale_derivations_galois_spectrum,
      hb])

theorem base_change_identity_recovers_phi (h : compatible_morphism_def φ) (P : height_one_spectrum_adic A) :
    base_change_map h (RingHom.id alg_closure_Q) (ring_hom_id_comp_algebra_map K)
    (ring_hom_id_comp_algebra_map F) P = φ P :=
  additive_monoid_hom_to_obj.ext (base_change_identity_is_phi h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of alg_closure_Q))

noncomputable def base_change_over_morphism (h : compatible_morphism_def φ)
    (x : Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ A.X) :
    Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap F alg_closure_Q)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ choose_morphism_from_embedding h) ((Category.assoc _ _ _).trans (by
    rw [base_change_morphism_commutes, pullback.lift_snd_assoc]; rfl))

theorem base_change_specialization_compat (h : compatible_morphism_def φ) {e : alg_closure_Q →+* Ω}
    (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (hb : e.comp (algebraMap F alg_closure_Q) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_of_ring_hom_etale_derivations_galois_spectrum e)
    (x : Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ A.X) :
    over_morphism_from_compatible_map t hb s hs ≫ base_change_over_morphism t h x =
      (base_change_map h e ha hb (point_to_fiber (over_morphism_from_compatible_map t ha s hs ≫ x))).to_monoid_hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ choose_morphism_from_embedding h = lift_to_geometric_fiber _ _ _ ≫ choose_morphism_from_embedding h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, lift_fst_projection]; rfl
  · rw [Category.assoc, pullback.lift_snd, lift_snd_projection, hs]

theorem base_change_preserves_product [LocallyOfFiniteType t] [IsReduced T] (h : compatible_morphism_def φ)
    (x y : Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ A.X) :
    base_change_over_morphism t h (x * y) = base_change_over_morphism t h x * base_change_over_morphism t h y := by
  apply Over.OverMorphism.ext
  refine separated_routine_equality t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id alg_closure_Q) := by rw [hs, spec_map_id_is_identity]
  have k : over_morphism_from_compatible_map t (ring_hom_id_comp_algebra_map F) s hs' ≫ base_change_over_morphism t h (x * y) =
      over_morphism_from_compatible_map t (ring_hom_id_comp_algebra_map F) s hs' ≫
        (base_change_over_morphism t h x * base_change_over_morphism t h y) := by
    rw [MonObj.comp_mul, base_change_specialization_compat t h (ring_hom_id_comp_algebra_map K),
      base_change_specialization_compat t h (ring_hom_id_comp_algebra_map K),
      base_change_specialization_compat t h (ring_hom_id_comp_algebra_map K), base_change_identity_recovers_phi,
        base_change_identity_recovers_phi, base_change_identity_recovers_phi, MonObj.comp_mul]
    exact congrArg additive_monoid_hom_to_obj.to_monoid_hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem base_change_additive (h : compatible_morphism_def φ) (e : alg_closure_Q →+* Ω)
    (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (hb : e.comp (algebraMap F alg_closure_Q) = b) (P Q : additive_monoid_hom_to_obj A a) :
    base_change_map h e ha hb (P + Q) = base_change_map h e ha hb P + base_change_map h e ha hb Q := by
  let u : geometric_fiber_over_algebraic_closure A ⟶ Spec (.of alg_closure_Q) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of alg_closure_Q) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (geometric_fiber_over_algebraic_closure A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (lift_to_geometric_fiber e ha P) (lift_to_geometric_fiber e ha Q)
    ((lift_snd_projection _ _ _).trans (lift_snd_projection _ _ _).symm)
  have hs : s ≫ t = spec_map_of_ring_hom_etale_derivations_galois_spectrum e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd_projection _ _ _)
  have hx : over_morphism_from_compatible_map t ha s hs ≫ x = P.to_monoid_hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (lift_fst_projection _ _ _))
  have hy : over_morphism_from_compatible_map t ha s hs ≫ y = Q.to_monoid_hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (lift_fst_projection _ _ _))
  have k := congrArg (over_morphism_from_compatible_map t hb s hs ≫ ·) (base_change_preserves_product t h x y)
  simp only [MonObj.comp_mul, base_change_specialization_compat t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def base_change_add_monoid_hom (h : compatible_morphism_def φ) (e : alg_closure_Q →+* Ω)
    (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (hb : e.comp (algebraMap F alg_closure_Q) = b) : additive_monoid_hom_to_obj A a →+ additive_monoid_hom_to_obj B b :=
  AddMonoidHom.mk' (base_change_map h e ha hb) (base_change_additive h e ha hb)

theorem base_change_naturality_in_target (h : compatible_morphism_def φ) {e : alg_closure_Q →+* Ω}
    (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (hb : e.comp (algebraMap F alg_closure_Q) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : alg_closure_Q →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K alg_closure_Q) = a') (h_b_elem : e'.comp (algebraMap F alg_closure_Q) = b')
      (P : additive_monoid_hom_to_obj A a) :
    additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B ψ hb' (base_change_add_monoid_hom h e ha hb P) = base_change_add_monoid_hom h e' ha'' h_b_elem
      (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A ψ ha' P) := by
  apply additive_monoid_hom_to_obj.ext
  change spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ ≫ lift_to_geometric_fiber _ _ _ ≫ choose_morphism_from_embedding h = lift_to_geometric_fiber _ _ _ ≫ choose_morphism_from_embedding h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, lift_fst_projection, lift_fst_projection]; rfl
  · rw [Category.assoc, lift_snd_projection, lift_snd_projection, spec_map_comp_etale_derivations_galois_spectrum, he]

theorem base_change_commutes_with_phi (h : compatible_morphism_def φ) {e : alg_closure_Q →+* Ω}
    (ha : e.comp (algebraMap K alg_closure_Q) = a)
    (hb : e.comp (algebraMap F alg_closure_Q) = b) (P : height_one_spectrum_adic A) :
    base_change_add_monoid_hom h e ha hb (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e ha P) = additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e hb (φ P) := by
  rw [← base_change_identity_recovers_phi h P]
  exact (base_change_naturality_in_target h (ring_hom_id_comp_algebra_map K) (ring_hom_id_comp_algebra_map F) e ha hb
    rfl ha hb P).symm

noncomputable def galois_action_endomorphism (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (g : field_fixing_subgroup K) :
    geometric_fiber_over_algebraic_closure A ⟶ geometric_fiber_over_algebraic_closure A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum
    (g.1 : alg_closure_Q →+* alg_closure_Q)) (by
    rw [Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, galois_action_preserves_algebra_map, pullback.condition])

theorem galois_action_compat_specialization (g : field_fixing_subgroup K) {e e' : alg_closure_Q →+* Ω}
    (he : e.comp (g.1 : alg_closure_Q →+* alg_closure_Q) = e')
    (ha : e.comp (algebraMap K alg_closure_Q) = a) (ha' : e'.comp (algebraMap K alg_closure_Q) = a)
      (P : additive_monoid_hom_to_obj A a) :
    lift_to_geometric_fiber e ha P ≫ galois_action_endomorphism A g = lift_to_geometric_fiber e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [galois_action_endomorphism, Category.assoc, pullback.lift_fst, lift_fst_projection, lift_fst_projection]
  · rw [galois_action_endomorphism, Category.assoc, pullback.lift_snd, lift_snd_projection_assoc, lift_snd_projection,
      spec_map_comp_etale_derivations_galois_spectrum, he]

theorem galois_action_on_scalar_multiple (h : compatible_morphism_def φ) {g : field_fixing_subgroup K} {g' : field_fixing_subgroup F}
    (hg : g.1 = g'.1) (P : height_one_spectrum_adic A) :
    lift_to_geometric_fiber (RingHom.id alg_closure_Q) (ring_hom_id_comp_algebra_map K)
      (g • P) ≫ galois_action_endomorphism A g ≫ choose_morphism_from_embedding h = (g' • φ P).to_left_component := by
  rw [← Category.assoc, galois_action_compat_specialization g (e' :=
    g.1) rfl (ring_hom_id_comp_algebra_map K) (galois_action_preserves_algebra_map g)]
  exact congrArg additive_monoid_hom_to_obj.to_left_component ((base_change_commutes_with_phi h (galois_action_preserves_algebra_map g)
    (hg ▸ galois_action_preserves_algebra_map g') P).trans (by
    apply additive_monoid_hom_to_obj.ext
    change spec_map_of_ring_hom_etale_derivations_galois_spectrum _ ≫ _ = spec_map_of_ring_hom_etale_derivations_galois_spectrum _ ≫ _
    rw [hg]))

theorem galois_endomorphism_commutes_with_target (h : compatible_morphism_def φ) {g : field_fixing_subgroup K}
    {g' : field_fixing_subgroup F} (hg : g.1 = g'.1) :
    (galois_action_endomorphism A g ≫ choose_morphism_from_embedding h) ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum
      (algebraMap F alg_closure_Q) := by
  rw [Category.assoc, base_change_morphism_commutes, galois_action_endomorphism, pullback.lift_snd_assoc,
    Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, hg,
    galois_action_preserves_algebra_map]

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure}

theorem tensor_product_with_algebraic_closure_is_reduced (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L alg_closure_Q) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := tensor_product_with_algebraic_closure_is_reduced (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L alg_closure_Q).hom

instance : Flat (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) := inferInstance

instance : Surjective (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) := inferInstance

theorem ring_hom_ext_of_agree_on_K {Ω : Type} [Field Ω] {e e' : alg_closure_Q →+* Ω}
    (h : e.comp (algebraMap K alg_closure_Q) = e'.comp (algebraMap K alg_closure_Q)) :
    ∃ g : field_fixing_subgroup K, e.comp (g.1 : alg_closure_Q →+* alg_closure_Q) = e' := by
  let _ : Algebra alg_closure_Q Ω := e.toAlgebra
  let φ : alg_closure_Q →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' alg_closure_Q).toRingEquiv, fun z hz =>
    (φ.restrictNormal' alg_closure_Q).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes alg_closure_Q x⟩

variable {A B : proper_integral_group_object_etale_derivations_galois_spectrum K} {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B}

theorem galois_action_fixes_alg_morphism (h : scalar_compatible_morphism φ) (g : field_fixing_subgroup K) :
    galois_action_endomorphism A g ≫ choose_morphism_from_embedding h.alg = choose_morphism_from_embedding h.alg :=
  morphism_equality_on_fiber_points ((galois_endomorphism_commutes_with_target h.alg rfl).trans
    (base_change_morphism_commutes h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, galois_action_on_scalar_multiple h.alg rfl,
      base_change_identity_is_phi, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem alg_morphism_equal_on_fibers (h : scalar_compatible_morphism φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ geometric_fiber_over_algebraic_closure A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ choose_morphism_from_embedding h.alg = b ≫ choose_morphism_from_embedding h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change spec_map_of_ring_hom_etale_derivations_galois_spectrum e₁ = _ at h₁
  change spec_map_of_ring_hom_etale_derivations_galois_spectrum e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := ring_hom_ext_of_agree_on_K (K := K) (e := e₁) (e' := e₂) (by
    have : spec_map_of_ring_hom_etale_derivations_galois_spectrum (e₁.comp (algebraMap K alg_closure_Q)) = spec_map_of_ring_hom_etale_derivations_galois_spectrum
      (e₂.comp (algebraMap K alg_closure_Q)) := by
      rw [← spec_map_comp_etale_derivations_galois_spectrum, ← spec_map_comp_etale_derivations_galois_spectrum, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ galois_action_endomorphism A g := pullback.hom_ext
    (by rw [galois_action_endomorphism, Category.assoc, pullback.lift_fst, e])
    (by rw [galois_action_endomorphism, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      spec_map_comp_etale_derivations_galois_spectrum])
  rw [this, Category.assoc, galois_action_fixes_alg_morphism h]

theorem morphism_extensionality_on_points {u v : A.X ⟶ B.X} (h : ∀ P : height_one_spectrum_adic A,
    P.to_monoid_hom ≫ u = P.to_monoid_hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)))]
  refine morphism_equality_on_fiber_points (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [lift_fst_projection_assoc, lift_fst_projection_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem exists_morphism_from_point_map (h : scalar_compatible_morphism φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).to_monoid_hom = P.to_monoid_hom ≫ f := by
  let p := pullback.fst A.X.hom (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q))
  have : IsLocallyNoetherian (geometric_fiber_over_algebraic_closure A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)))
  have k : pullback.fst p p ≫ choose_morphism_from_embedding h.alg = pullback.snd p p ≫ choose_morphism_from_embedding h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact alg_morphism_equal_on_fibers h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, base_change_morphism_commutes, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (choose_morphism_from_embedding h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = choose_morphism_from_embedding h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, base_change_morphism_commutes, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).to_left_component = P.to_left_component ≫ f
  rw [← base_change_identity_is_phi h.alg, ← hf, lift_fst_projection_assoc]

end

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A B : proper_integral_group_object_etale_derivations_galois_spectrum K}

theorem galois_spec_comp_algebraMap (g : field_fixing_subgroup K) :
    spec_map_of_ring_hom_etale_derivations_galois_spectrum (g.1 : alg_closure_Q →+* alg_closure_Q) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum
      (algebraMap K alg_closure_Q) = spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q) := by
  rw [spec_map_comp_etale_derivations_galois_spectrum, galois_action_preserves_algebra_map]

noncomputable def pullback_galois_action_etale_derivations_galois_spectrum (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (g : field_fixing_subgroup K) :
    pullback A.X.hom (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ pullback A.X.hom
      (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum
    (g.1 : alg_closure_Q →+* alg_closure_Q)) (by
    rw [Category.assoc, galois_spec_comp_algebraMap, pullback.condition])

noncomputable def point_to_pullback_lift (P : height_one_spectrum_adic A) :
    Spec (.of alg_closure_Q) ⟶ pullback A.X.hom (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) :=
  pullback.lift P.to_left_component (𝟙 _) ((polarization_base_change P).trans (Category.id_comp _).symm)

theorem galois_action_commutes_with_pullback_lift (g : field_fixing_subgroup K) (P : height_one_spectrum_adic A) :
    point_to_pullback_lift (g • P) ≫ pullback_galois_action_etale_derivations_galois_spectrum A g = spec_map_of_ring_hom_etale_derivations_galois_spectrum (g.1 : alg_closure_Q →+* alg_closure_Q) ≫
      point_to_pullback_lift P := by
  apply pullback.hom_ext
  · simp only [pullback_galois_action_etale_derivations_galois_spectrum, point_to_pullback_lift, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [pullback_galois_action_etale_derivations_galois_spectrum, point_to_pullback_lift, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem galois_equivariant_point_map {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} (h : compatible_morphism_def φ)
    (g : field_fixing_subgroup K) :
    compatible_morphism_def ((DistribSMul.toAddMonoidHom (height_one_spectrum_adic B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (height_one_spectrum_adic A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨pullback_galois_action_etale_derivations_galois_spectrum A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, pullback_galois_action_etale_derivations_galois_spectrum, pullback.lift_snd_assoc, Category.assoc,
      galois_spec_comp_algebraMap]
  · obtain rfl : s = point_to_pullback_lift (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, point_to_pullback_lift, pullback.lift_fst]) (by
        rw [h₂, point_to_pullback_lift, pullback.lift_snd])
    rw [← Category.assoc, galois_action_commutes_with_pullback_lift, Category.assoc,
      ← h _ (point_to_pullback_lift (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end
