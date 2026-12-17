import Proofs.greedy_filter_computability
import Proofs.computable_noniso_enumeration
import Proofs.computable_ideal_enumeration_2

namespace computable_enumeration_number_fields

open CategoryTheory NumberField IntermediateField galois_stabilizer_spec matrix_quadratic_forms_2

theorem group_isomorphism_preserves_property {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} (f : A.toGrp ≅ B.toGrp) :
    isomorphic_divisor_classes A.forget_to_base_structure B.forget_to_base_structure :=
  ⟨(Grp.forget _).mapIso f, AddMonoidHom.mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    (fun P Q => MonObj.mul_comp P.hom Q.hom f.hom.hom.hom), fun _ => rfl⟩

theorem good_ring_implies_pairwise_nonisomorphic_lists {L b} (h : good_ring_def L b) : pairwise_disjoint_classification L b := by
  refine ⟨implies_computable_enumeration_number_fields_3 h.1, fun α _ δ d o => ?_⟩
  have e {x} {A : proper_integral_group_scheme ℚ⟮α⟯} : cone_lift_structure x A ↔ matrix_quadratic_forms_2.cone_lift_structure x A.forget_to_base_structure :=
    and_congr_right' (and_congr_right' valuation_ring_char_property)
  exact (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)).imp fun k A B p q =>
      ⟨fun f => k _ _ (e.1 p) (e.1 q) (group_isomorphism_preserves_property f)⟩

theorem main_conjecture_self_implication (h : matrix_quadratic_forms_2.computable_enumeration_existence) : computable_enumeration_existence := fun c => (h c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, good_ring_implies_pairwise_nonisomorphic_lists h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => good_ring_implies_pairwise_nonisomorphic_lists (h.2 b)⟩

end computable_enumeration_number_fields
