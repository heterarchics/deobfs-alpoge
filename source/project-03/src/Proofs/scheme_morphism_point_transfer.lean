import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.geometric_fiber_pullback
import Proofs.spectrum_map_comp

namespace kz_exponential_property.local_term_lattice_bound

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F}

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

noncomputable def point_from_over_category (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = spec_map_of_ring_hom_galois_stabilizer_spec a) : tree_truncation_data A a :=
  morphism_to_additive_family_element (Over.homMk m h)

theorem morphism_equality_via_points {f g : map_stab A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : main_structure_unitary_approximation_setup A, point_to_pullback_map (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) P ≫ f = point_to_pullback_map (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) P ≫ g) : f = g := by
  refine scheme_morphism_equality (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = point_to_pullback_map (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) (point_from_over_category (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [lift_to_spec_pullback_fst]; rfl) (by rw [lift_to_spec_pullback_snd, spec_map_id, hs])
  rw [e]
  exact H _

variable {φ φ' : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}

noncomputable def additive_spec_hom_left_component (h : alg_pullback_condition φ) : map_stab A ⟶ B.X.left := h.choose

@[reassoc] theorem choose_morphism_compatibility (h : alg_pullback_condition φ) :
    additive_spec_hom_left_component h ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) := h.choose_spec.1

theorem choose_morphism_point_action (h : alg_pullback_condition φ) (P : main_structure_unitary_approximation_setup A) : point_to_pullback_map (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) P ≫ additive_spec_hom_left_component h = (φ P).additive_spec_hom_left_component :=
  (h.choose_spec.2 P _ (lift_to_spec_pullback_fst _ _ _) (by rw [lift_to_spec_pullback_snd, spec_map_id])).symm

noncomputable def transfer_point_along_ring_hom (h : alg_pullback_condition φ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (P : tree_truncation_data A a) : tree_truncation_data B b :=
  point_from_over_category (point_to_pullback_map e ha P ≫ additive_spec_hom_left_component h) (by
    rw [Category.assoc, choose_morphism_compatibility, lift_to_spec_pullback_snd_assoc, spectrum_map_composition.spec_preserves_composition, hb])

theorem transfer_identity_is_phi (h : alg_pullback_condition φ) (P : main_structure_unitary_approximation_setup A) : transfer_point_along_ring_hom h (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) (id_comp_algebraMap_eq_algebraMap F) P = φ P :=
  tree_truncation_data.ext (choose_morphism_point_action h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic))

noncomputable def val (h : alg_pullback_condition φ) (x : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X) :
    Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ additive_spec_hom_left_component h) ((Category.assoc _ _ _).trans (by
    rw [choose_morphism_compatibility, pullback.lift_snd_assoc]; rfl))

theorem val_compatibility_with_transfer (h : alg_pullback_condition φ) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec e)
    (x : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X) :
    lift_to_over_mk t hb s hs ≫ val t h x =
      (transfer_point_along_ring_hom h e ha hb (morphism_to_additive_family_element (lift_to_over_mk t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ additive_spec_hom_left_component h = point_to_pullback_map _ _ _ ≫ additive_spec_hom_left_component h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, lift_to_spec_pullback_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, lift_to_spec_pullback_snd, hs]

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations [LocallyOfFiniteType t] [IsReduced T] (h : alg_pullback_condition φ)
    (x y : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine scheme_morphism_equality t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) := by rw [hs, spec_map_id]
  have k : lift_to_over_mk t (id_comp_algebraMap_eq_algebraMap F) s hs' ≫ val t h (x * y) =
      lift_to_over_mk t (id_comp_algebraMap_eq_algebraMap F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, val_compatibility_with_transfer t h (id_comp_algebraMap_eq_algebraMap K), val_compatibility_with_transfer t h (id_comp_algebraMap_eq_algebraMap K),
      val_compatibility_with_transfer t h (id_comp_algebraMap_eq_algebraMap K), transfer_identity_is_phi, transfer_identity_is_phi, transfer_identity_is_phi, MonObj.comp_mul]
    exact congrArg tree_truncation_data.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem transfer_preserves_addition (h : alg_pullback_condition φ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (P Q : tree_truncation_data A a) :
    transfer_point_along_ring_hom h e ha hb (P + Q) = transfer_point_along_ring_hom h e ha hb P + transfer_point_along_ring_hom h e ha hb Q := by
  let u : map_stab A ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (map_stab A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (point_to_pullback_map e ha P) (point_to_pullback_map e ha Q)
    ((lift_to_spec_pullback_snd _ _ _).trans (lift_to_spec_pullback_snd _ _ _).symm)
  have hs : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_to_spec_pullback_snd _ _ _)
  have hx : lift_to_over_mk t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (lift_to_spec_pullback_fst _ _ _))
  have hy : lift_to_over_mk t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (lift_to_spec_pullback_fst _ _ _))
  have k := congrArg (lift_to_over_mk t hb s hs ≫ ·) (valuation_preserves_multiplication_valuation_ring_hom_and_derivations t h x y)
  simp only [MonObj.comp_mul, val_compatibility_with_transfer t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : alg_pullback_condition φ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) : tree_truncation_data A a →+ tree_truncation_data B b :=
  AddMonoidHom.mk' (transfer_point_along_ring_hom h e ha hb) (transfer_preserves_addition h e ha hb)

theorem ext_naturality (h : alg_pullback_condition φ) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a') (h_b_elem : e'.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b') (P : tree_truncation_data A a) :
    tree_truncation_data.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' h_b_elem (tree_truncation_data.map A ψ ha' P) := by
  apply tree_truncation_data.ext
  change spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ point_to_pullback_map _ _ _ ≫ additive_spec_hom_left_component h = point_to_pullback_map _ _ _ ≫ additive_spec_hom_left_component h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, lift_to_spec_pullback_fst, lift_to_spec_pullback_fst]; rfl
  · rw [Category.assoc, lift_to_spec_pullback_snd, lift_to_spec_pullback_snd, spectrum_map_composition.spec_preserves_composition, he]

theorem ext_map_commutes_with_iso (h : alg_pullback_condition φ) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (hb : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = b) (P : main_structure_unitary_approximation_setup A) :
    ext h e ha hb (tree_truncation_data.map A e ha P) = tree_truncation_data.map B e hb (φ P) := by
  rw [← transfer_identity_is_phi h P]
  exact (ext_naturality h (id_comp_algebraMap_eq_algebraMap K) (id_comp_algebraMap_eq_algebraMap F) e ha hb rfl ha hb P).symm

noncomputable def level_weight (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (g : stabilizer_of_intermediate_field K) : map_stab A ⟶ map_stab A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spec_map_of_ring_hom_galois_stabilizer_spec (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) (by
    rw [Category.assoc, spectrum_map_composition.spec_preserves_composition, galois_aut_compatible, pullback.condition])

theorem pullback_lift_compat (g : stabilizer_of_intermediate_field K) {e e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (he : e.comp (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) = e')
    (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (ha' : e'.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : tree_truncation_data A a) :
    point_to_pullback_map e ha P ≫ level_weight A g = point_to_pullback_map e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [level_weight, Category.assoc, pullback.lift_fst, lift_to_spec_pullback_fst, lift_to_spec_pullback_fst]
  · rw [level_weight, Category.assoc, pullback.lift_snd, lift_to_spec_pullback_snd_assoc, lift_to_spec_pullback_snd, spectrum_map_composition.spec_preserves_composition, he]

theorem g_action_commutes_with_iso (h : alg_pullback_condition φ) {g : stabilizer_of_intermediate_field K} {g' : stabilizer_of_intermediate_field F} (hg : g.1 = g'.1) (P : main_structure_unitary_approximation_setup A) :
    point_to_pullback_map (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) (g • P) ≫ level_weight A g ≫ additive_spec_hom_left_component h = (g' • φ P).additive_spec_hom_left_component := by
  rw [← Category.assoc, pullback_lift_compat g (e' := g.1) rfl (id_comp_algebraMap_eq_algebraMap K) (galois_aut_compatible g)]
  exact congrArg tree_truncation_data.additive_spec_hom_left_component ((ext_map_commutes_with_iso h (galois_aut_compatible g) (hg ▸ galois_aut_compatible g') P).trans (by
    apply tree_truncation_data.ext
    change spec_map_of_ring_hom_galois_stabilizer_spec _ ≫ _ = spec_map_of_ring_hom_galois_stabilizer_spec _ ≫ _
    rw [hg]))

theorem pullback_lift_projection_identity (h : alg_pullback_condition φ) {g : stabilizer_of_intermediate_field K} {g' : stabilizer_of_intermediate_field F} (hg : g.1 = g'.1) :
    (level_weight A g ≫ additive_spec_hom_left_component h) ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) := by
  rw [Category.assoc, choose_morphism_compatibility, level_weight, pullback.lift_snd_assoc, Category.assoc, spectrum_map_composition.spec_preserves_composition, hg,
    galois_aut_compatible]

end kz_exponential_property.local_term_lattice_bound
