import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.spectrum_map_comp

namespace kz_exponential_property.local_term_lattice_bound

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F}

noncomputable abbrev map_stab (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Scheme.{0} :=
  pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))

instance : IsIntegral (map_stab A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def morphism_to_additive_family_element (x : spec a ⟶ A.X) : tree_truncation_data A a := Additive.ofMul x

theorem id_comp_algebraMap_eq_algebraMap (K : intermediate_field_Q_galois_stabilizer_arithmetic) : (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic := rfl

noncomputable def point_to_pullback_map (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : tree_truncation_data A a) :
    Spec (.of Ω) ⟶ map_stab A :=
  pullback.lift P.additive_spec_hom_left_component (spec_map_of_ring_hom_galois_stabilizer_spec e) (by rw [spectrum_map_composition.spectrum_map_coordinate_composition, spectrum_map_composition.spec_preserves_composition, ha])

@[reassoc] theorem lift_to_spec_pullback_fst (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : tree_truncation_data A a) :
    point_to_pullback_map e ha P ≫ pullback.fst _ _ = P.additive_spec_hom_left_component := pullback.lift_fst _ _ _

@[reassoc] theorem lift_to_spec_pullback_snd (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : tree_truncation_data A a) :
    point_to_pullback_map e ha P ≫ pullback.snd _ _ = spec_map_of_ring_hom_galois_stabilizer_spec e := pullback.lift_snd _ _ _

theorem spec_map_id (R : Type) [CommRing R] : spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id R) = 𝟙 _ := by simp [spec_map_of_ring_hom_galois_stabilizer_spec]

variable {φ φ' : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic))

noncomputable def lift_to_over_mk {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec e) :
    spec a ⟶ Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = spec_map_of_ring_hom_galois_stabilizer_spec a
    rw [reassoc_of% hs, spectrum_map_composition.spec_preserves_composition, ha])

end Add

end kz_exponential_property.local_term_lattice_bound
