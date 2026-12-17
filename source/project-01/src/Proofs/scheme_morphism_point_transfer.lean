import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.geometric_fiber_pullback
import Proofs.spectrum_map_comp

namespace axiom_bundle.good_pair_condition_algebraic_independence_heights_3

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F}

theorem scheme_morphism_equality {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def point_from_over_category (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = spec_map_of_ring_hom_abelian_variety_classification a) : valuation_ring_structure A a :=
  morphism_to_additive_family_element (Over.homMk m h)

theorem morphism_equality_via_points {f g : d_minus A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : main_structure_unitary_approximation_setup A, scaling_to_gamma (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) P ≫ f = scaling_to_gamma (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) P ≫ g) : f = g := by
  refine scheme_morphism_equality (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = scaling_to_gamma (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) (point_from_over_category (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [lift_to_spec_pullback_fst]; rfl) (by rw [lift_to_spec_pullback_snd, id_ring_hom_maps_to_identity, hs])
  rw [e]
  exact H _

variable {φ φ' : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}

noncomputable def additive_spec_hom_left_component (h : hodge_structure_props φ) : d_minus A ⟶ B.X.left := h.choose

@[reassoc] theorem choose_morphism_compatibility (h : hodge_structure_props φ) :
    additive_spec_hom_left_component h ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) := h.choose_spec.1

theorem choose_morphism_point_action (h : hodge_structure_props φ) (P : main_structure_unitary_approximation_setup A) : scaling_to_gamma (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) P ≫ additive_spec_hom_left_component h = (φ P).additive_spec_hom_left_component :=
  (h.choose_spec.2 P _ (lift_to_spec_pullback_fst _ _ _) (by rw [lift_to_spec_pullback_snd, id_ring_hom_maps_to_identity])).symm

noncomputable def transfer_point_along_ring_hom (h : hodge_structure_props φ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (P : valuation_ring_structure A a) : valuation_ring_structure B b :=
  point_from_over_category (scaling_to_gamma e ha P ≫ additive_spec_hom_left_component h) (by
    rw [Category.assoc, choose_morphism_compatibility, lift_to_spec_pullback_snd_assoc, zero_sum_existence.spectrum_map_comp, hb])

theorem transfer_identity_is_phi (h : hodge_structure_props φ) (P : main_structure_unitary_approximation_setup A) : transfer_point_along_ring_hom h (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) (id_comp_algebraMap_eq_algebraMap F) P = φ P :=
  valuation_ring_structure.ext (choose_morphism_point_action h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic))

noncomputable def val (h : hodge_structure_props φ) (x : Over.mk (t ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X) :
    Over.mk (t ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ additive_spec_hom_left_component h) ((Category.assoc _ _ _).trans (by
    rw [choose_morphism_compatibility, pullback.lift_snd_assoc]; rfl))

theorem val_compatibility_with_transfer (h : hodge_structure_props φ) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_of_ring_hom_abelian_variety_classification e)
    (x : Over.mk (t ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X) :
    lift_to_over_mk t hb s hs ≫ val t h x =
      (transfer_point_along_ring_hom h e ha hb (morphism_to_additive_family_element (lift_to_over_mk t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ additive_spec_hom_left_component h = scaling_to_gamma _ _ _ ≫ additive_spec_hom_left_component h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, lift_to_spec_pullback_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, lift_to_spec_pullback_snd, hs]

theorem valuation_val_mul [LocallyOfFiniteType t] [IsReduced T] (h : hodge_structure_props φ)
    (x y : Over.mk (t ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine scheme_morphism_equality t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = spec_map_of_ring_hom_abelian_variety_classification (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) := by rw [hs, id_ring_hom_maps_to_identity]
  have k : lift_to_over_mk t (id_comp_algebraMap_eq_algebraMap F) s hs' ≫ val t h (x * y) =
      lift_to_over_mk t (id_comp_algebraMap_eq_algebraMap F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, val_compatibility_with_transfer t h (id_comp_algebraMap_eq_algebraMap K), val_compatibility_with_transfer t h (id_comp_algebraMap_eq_algebraMap K),
      val_compatibility_with_transfer t h (id_comp_algebraMap_eq_algebraMap K), transfer_identity_is_phi, transfer_identity_is_phi, transfer_identity_is_phi, MonObj.comp_mul]
    exact congrArg valuation_ring_structure.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem transfer_preserves_addition (h : hodge_structure_props φ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (P Q : valuation_ring_structure A a) :
    transfer_point_along_ring_hom h e ha hb (P + Q) = transfer_point_along_ring_hom h e ha hb P + transfer_point_along_ring_hom h e ha hb Q := by
  let u : d_minus A ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (d_minus A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (scaling_to_gamma e ha P) (scaling_to_gamma e ha Q)
    ((lift_to_spec_pullback_snd _ _ _).trans (lift_to_spec_pullback_snd _ _ _).symm)
  have hs : s ≫ t = spec_map_of_ring_hom_abelian_variety_classification e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_to_spec_pullback_snd _ _ _)
  have hx : lift_to_over_mk t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (lift_to_spec_pullback_fst _ _ _))
  have hy : lift_to_over_mk t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (lift_to_spec_pullback_fst _ _ _))
  have k := congrArg (lift_to_over_mk t hb s hs ≫ ·) (valuation_val_mul t h x y)
  simp only [MonObj.comp_mul, val_compatibility_with_transfer t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : hodge_structure_props φ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) : valuation_ring_structure A a →+ valuation_ring_structure B b :=
  AddMonoidHom.mk' (transfer_point_along_ring_hom h e ha hb) (transfer_preserves_addition h e ha hb)

theorem ext_naturality (h : hodge_structure_props φ) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a') (h_b_elem : e'.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b') (P : valuation_ring_structure A a) :
    valuation_ring_structure.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' h_b_elem (valuation_ring_structure.map A ψ ha' P) := by
  apply valuation_ring_structure.ext
  change spec_map_of_ring_hom_abelian_variety_classification ψ ≫ scaling_to_gamma _ _ _ ≫ additive_spec_hom_left_component h = scaling_to_gamma _ _ _ ≫ additive_spec_hom_left_component h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, lift_to_spec_pullback_fst, lift_to_spec_pullback_fst]; rfl
  · rw [Category.assoc, lift_to_spec_pullback_snd, lift_to_spec_pullback_snd, zero_sum_existence.spectrum_map_comp, he]

theorem eq_of_map_f_eq (h : hodge_structure_props φ) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (P : main_structure_unitary_approximation_setup A) :
    ext h e ha hb (valuation_ring_structure.map A e ha P) = valuation_ring_structure.map B e hb (φ P) := by
  rw [← transfer_identity_is_phi h P]
  exact (ext_naturality h (id_comp_algebraMap_eq_algebraMap K) (id_comp_algebraMap_eq_algebraMap F) e ha hb rfl ha hb P).symm

noncomputable def iterated_power_tower_bounded_height_finiteness (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (g : stabilizer_of_intermediate_field K) : d_minus A ⟶ d_minus A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spec_map_of_ring_hom_abelian_variety_classification (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) (by
    rw [Category.assoc, zero_sum_existence.spectrum_map_comp, galois_aut_compatible, pullback.condition])

theorem pullback_lift_compat (g : stabilizer_of_intermediate_field K) {e e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (he : e.comp (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) = e')
    (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (ha' : e'.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : valuation_ring_structure A a) :
    scaling_to_gamma e ha P ≫ iterated_power_tower_bounded_height_finiteness A g = scaling_to_gamma e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [iterated_power_tower_bounded_height_finiteness, Category.assoc, pullback.lift_fst, lift_to_spec_pullback_fst, lift_to_spec_pullback_fst]
  · rw [iterated_power_tower_bounded_height_finiteness, Category.assoc, pullback.lift_snd, lift_to_spec_pullback_snd_assoc, lift_to_spec_pullback_snd, zero_sum_existence.spectrum_map_comp, he]

theorem g_action_commutes_with_iso (h : hodge_structure_props φ) {g : stabilizer_of_intermediate_field K} {g' : stabilizer_of_intermediate_field F} (hg : g.1 = g'.1) (P : main_structure_unitary_approximation_setup A) :
    scaling_to_gamma (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) (g • P) ≫ iterated_power_tower_bounded_height_finiteness A g ≫ additive_spec_hom_left_component h = (g' • φ P).additive_spec_hom_left_component := by
  rw [← Category.assoc, pullback_lift_compat g (e' := g.1) rfl (id_comp_algebraMap_eq_algebraMap K) (galois_aut_compatible g)]
  exact congrArg valuation_ring_structure.additive_spec_hom_left_component ((eq_of_map_f_eq h (galois_aut_compatible g) (hg ▸ galois_aut_compatible g') P).trans (by
    apply valuation_ring_structure.ext
    change spec_map_of_ring_hom_abelian_variety_classification _ ≫ _ = spec_map_of_ring_hom_abelian_variety_classification _ ≫ _
    rw [hg]))

theorem pullback_lift_projection_identity (h : hodge_structure_props φ) {g : stabilizer_of_intermediate_field K} {g' : stabilizer_of_intermediate_field F} (hg : g.1 = g'.1) :
    (iterated_power_tower_bounded_height_finiteness A g ≫ additive_spec_hom_left_component h) ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) := by
  rw [Category.assoc, choose_morphism_compatibility, iterated_power_tower_bounded_height_finiteness, pullback.lift_snd_assoc, Category.assoc, zero_sum_existence.spectrum_map_comp, hg,
    galois_aut_compatible]

end axiom_bundle.good_pair_condition_algebraic_independence_heights_3
