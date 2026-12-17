module
public import Proofs.ideal_sheaf_height_bounds
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory bounded_height_framework.V.extended_scheme_height_properties

namespace local_hom_valuation_divisibility
variable {k : Type} [Field k] {V : V_structure k} {F : Type} [Field F] [Algebra k F]

private theorem germ_const_maps_to_constant (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial]
  rfl

private def topointed_stalk_hom (P : V.pointed_stalk_hom F) : (vector_space_to_module V).pointed_stalk_hom F where
  pt := P.pt
  eval := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  isLocalHom := ⟨fun a ha => by
    have h : IsLocalRing.residue (V.X.presheaf.stalk P.pt) a ≠ 0 := fun h₀ => by
      have h₁ : (V.X.residue P.pt).hom a = 0 := h₀
      exact ha.ne_zero (show P.iso ((V.X.residue P.pt).hom a) = 0 by rw [h₁, map_zero])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h⟩
  eval_const c a h := by
    obtain rfl : a = V.X.presheaf.germ ⊤ P.pt trivial (V.const c) :=
      stalk_to_function_field_injective_valuation_wronskian_derivation_main (X := V.X) P.pt (h.trans (germ_const_maps_to_constant P.pt c).symm)
    exact P.forall_c_property c

private theorem valuation_divisibility_lemma (P : V.pointed_stalk_hom F) {ι E : Type} [AddCommGroup E] [Module V.K E]
    {e : E} {f : ι → V.K} (he : e ≠ 0)
    (hf : ∀ i, f i = 0 ∨ smooth_proper_scheme_over_field.regular_and_invertible (V := vector_space_to_module V) P.pt (f i)) {w : E}
    {a : ι → V.X.presheaf.stalk P.pt} (hw : w ≠ 0)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ i, f i • e = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w)
    (ha : ∃ i, IsUnit (a i)) :
    ∃ v : V.K, smooth_proper_scheme_over_field.regular_and_invertible (V := vector_space_to_module V) P.pt v ∧
      ∀ i, algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) = f i * v := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hα : smooth_proper_scheme_over_field.regular_and_invertible (V := vector_space_to_module V) P.pt
      (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀)) :=
    (smooth_proper_scheme_over_field.is_unit_iff_val_eq_zero (V := vector_space_to_module V) (x := P.pt)).2 hi₀
  set u := (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀))⁻¹ * f i₀ with h_u_exists_2
  have hwu : w = u • e := by
    rw [h_u_exists_2, mul_smul, bilinear_form_add_left_pointwise_product_bilinear_shift i₀, smul_smul, inv_mul_cancel₀ hα.1, one_smul]
  have hu : u ≠ 0 := fun h => hw (by rw [hwu, h, zero_smul])
  have hf₀ : f i₀ ≠ 0 := fun h => hu (by rw [h_u_exists_2, h, mul_zero])
  have hunit : smooth_proper_scheme_over_field.regular_and_invertible (V := vector_space_to_module V) P.pt (f i₀) := (hf i₀).resolve_left hf₀
  refine ⟨u⁻¹, ?_, fun i => ?_⟩
  · rw [h_u_exists_2, mul_inv, inv_inv]
    exact hα.mul hunit.inv_2
  · have h : f i • e = (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) * u) • e := by
      rw [bilinear_form_add_left_pointwise_product_bilinear_shift i, hwu, smul_smul]
    rw [smul_left_injective V.K he h, mul_inv_cancel_right₀ hu]

end local_hom_valuation_divisibility

open local_hom_valuation_divisibility in
theorem valuation_typeclass_instance : local_hom_valuation_divisibility := by
  intro k _ V F _ _ P
  refine ⟨topointed_stalk_hom P, rfl, ?_⟩
  intro ι E _ _ e f z he hf ⟨w, a, hw, bilinear_form_add_left_pointwise_product_bilinear_shift, ha, hz⟩
  obtain ⟨v, fatou_component, hav⟩ := valuation_divisibility_lemma P he hf hw bilinear_form_add_left_pointwise_product_bilinear_shift ha
  refine ⟨(topointed_stalk_hom P).extend_eval_to_K v, ((topointed_stalk_hom P).evaluation_nonzero_iff_valuation).2 fatou_component, funext fun i => ?_⟩
  have hreg : is_function_field_element P.pt (f i) :=
    (hf i).elim (fun h => h ▸ ⟨0, map_zero _⟩) (fun h => h.2.1)
  have complex_sign_to_zmod2 : (topointed_stalk_hom P).extend_eval_to_K (f i * v) = (topointed_stalk_hom P).eval (a i) := by
    rw [← hav i]
    exact (topointed_stalk_hom P).evaluation_agrees_with_map_on_stalk (a i)
  calc z i = (topointed_stalk_hom P).eval (a i) := hz i
    _ = (topointed_stalk_hom P).extend_eval_to_K (f i * v) := complex_sign_to_zmod2.symm
    _ = (topointed_stalk_hom P).extend_eval_to_K (f i) * (topointed_stalk_hom P).extend_eval_to_K v := smooth_proper_scheme_over_field.pointed_stalk_hom.evaluation_multiplicative_quadratic_form_evaluation_properties _ hreg fatou_component.2.1
    _ = ((topointed_stalk_hom P).extend_eval_to_K v • ((topointed_stalk_hom P).extend_eval_to_K ∘ f)) i := mul_comm _ _

end bounded_height_framework.distance_completeness
