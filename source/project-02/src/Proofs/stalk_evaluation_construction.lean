import Proofs.germ_height_bound
import Proofs.stalk_definedness_generic_point

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open AlgebraicGeometry bounded_height_framework.distance_completeness bounded_height_framework.V.extended_scheme_height_properties

namespace point_to_germ_realization
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F] [Algebra k F]

def stalk_eval_ring_hom (P : V.pointed_stalk_hom F) : stalk_image_subring P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (stalk_to_function_field_injective_valuation_wronskian_derivation_main P.pt))).symm.toRingHom

theorem stalk_eval_ring_hom_applies_to_eval (P : V.pointed_stalk_hom F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ stalk_image_subring P.pt) : stalk_eval_ring_hom P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (stalk_to_function_field_injective_valuation_wronskian_derivation_main P.pt) a]

def mk_stalked_object_over_K (P : V.pointed_stalk_hom F) : bounded_height_framework.V.pointed_stalk_hom V.K F := ⟨stalk_image_subring P.pt, stalk_eval_ring_hom P⟩

theorem mk_stalked_object_val_eq_original (P : V.pointed_stalk_hom F) : (mk_stalked_object_over_K P).val = P.gen_element_of_index_schanuel_main_existence := by
  funext y
  rw [bounded_height_framework.V.pointed_stalk_hom.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [proper_integral_group_object_etale_derivations_galois_spectrum.pointed_stalk_hom.eval_algebra_map_eq_id]
    exact stalk_eval_ring_hom_applies_to_eval P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm

theorem mk_stalked_object_satisfies_condition (P : V.pointed_stalk_hom F) : height_bound_framework_2.is_closed_under_inverse (mk_stalked_object_over_K P) := by
  intro f _ hf
  rw [mk_stalked_object_val_eq_original] at hf
  exact (P.evaluation_nonzero_iff_valuation.1 hf).2.2

theorem subfield_closure_is_top_stalk_evaluation_construction (x : V.X) : Subfield.closure (stalk_image_subring x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

end point_to_germ_realization

theorem subfield_closure_instance : point_to_germ_realization := by
  intro k _ _ V F _ _ P
  exact ⟨point_to_germ_realization.mk_stalked_object_over_K P, point_to_germ_realization.mk_stalked_object_val_eq_original P, fun _ => Iff.rfl,
    point_to_germ_realization.mk_stalked_object_satisfies_condition P, point_to_germ_realization.subfield_closure_is_top_stalk_evaluation_construction P.pt⟩

end bounded_height_framework.V.height_bound_roth_theorem
