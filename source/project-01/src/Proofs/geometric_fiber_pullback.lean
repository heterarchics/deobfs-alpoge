import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.spectrum_map_comp

namespace axiom_bundle.good_pair_condition_algebraic_independence_heights_3

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F}

noncomputable abbrev d_minus (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Scheme.{0} :=
  pullback A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))

instance : IsIntegral (d_minus A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def morphism_to_additive_family_element (x : spec a ⟶ A.X) : valuation_ring_structure A a := Additive.ofMul x

theorem id_comp_algebraMap_eq_algebraMap (K : field_structure_def) : (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic := rfl

noncomputable def scaling_to_gamma (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : valuation_ring_structure A a) :
    Spec (.of Ω) ⟶ d_minus A :=
  pullback.lift P.additive_spec_hom_left_component (spec_map_of_ring_hom_abelian_variety_classification e) (by rw [zero_sum_existence.spectrum_map_coordinate_composition, zero_sum_existence.spectrum_map_comp, ha])

@[reassoc] theorem lift_to_spec_pullback_fst (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : valuation_ring_structure A a) :
    scaling_to_gamma e ha P ≫ pullback.fst _ _ = P.additive_spec_hom_left_component := pullback.lift_fst _ _ _

@[reassoc] theorem lift_to_spec_pullback_snd (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (P : valuation_ring_structure A a) :
    scaling_to_gamma e ha P ≫ pullback.snd _ _ = spec_map_of_ring_hom_abelian_variety_classification e := pullback.lift_snd _ _ _

theorem id_ring_hom_maps_to_identity (R : Type) [CommRing R] : spec_map_of_ring_hom_abelian_variety_classification (RingHom.id R) = 𝟙 _ := by simp [spec_map_of_ring_hom_abelian_variety_classification]

variable {φ φ' : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic))

noncomputable def lift_to_over_mk {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_of_ring_hom_abelian_variety_classification e) :
    spec a ⟶ Over.mk (t ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = spec_map_of_ring_hom_abelian_variety_classification a
    rw [reassoc_of% hs, zero_sum_existence.spectrum_map_comp, ha])

end Add

end axiom_bundle.good_pair_condition_algebraic_independence_heights_3
