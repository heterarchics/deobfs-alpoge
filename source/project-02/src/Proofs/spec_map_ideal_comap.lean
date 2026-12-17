import Proofs.hermite_norm_curve_props
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry smooth_proper_integral_curve

namespace main_result_246

lemma spec_map_as_ideal_comap {R S : CommRingCat} (φ : R ⟶ S) (p : Spec S) :
    (Spec.map φ p).asIdeal = Ideal.comap φ.hom p.asIdeal := by
  rw [Spec.map_base]
  rfl

end main_result_246

open main_result_246 in
theorem main_result_246 : scheme_point_ideal_equivalence_alias := by
  intro A _ 𝒳 f U hU _ y b hf
  constructor
  · rintro ⟨Y, u, v, z, hu, frame_derivative_formula, huv, hz, hX⟩
    have h_mem_u : z ∈ u ⁻¹ᵁ U := by
      change u z ∈ U
      rw [hz]; exact y.2
    obtain ⟨W, hW, h_witness_141, h_affine_basic_open_le⟩ := exists_isAffineOpen_mem_and_subset h_mem_u
    have hWU : W ≤ u ⁻¹ᵁ U := h_affine_basic_open_le
    let interleave_satisfaction : Γ(𝒳, U) ⟶ Γ(Y, W) := u.appLE U W hWU
    let mk_ring_element_from_cd : CommRingCat.of (quadric_ring b) ⟶ Γ(Y, W) := Spec.preimage (hW.fromSpec ≫ v)
    have eval_eq_value : Spec.map mk_ring_element_from_cd = hW.fromSpec ≫ v := Spec.map_preimage _
    have h_u_in_r : Spec.map interleave_satisfaction ≫ hU.fromSpec = hW.fromSpec ≫ u := IsAffineOpen.SpecMap_appLE_fromSpec u hU hW hWU
    let bound_value : W := ⟨z, h_witness_141⟩
    let w_is : Spec Γ(Y, W) := hW.primeIdealOf bound_value
    have hpW : hW.fromSpec w_is = z := hW.fromSpec_primeIdealOf bound_value
    have e1 : Spec.map interleave_satisfaction ≫ spec (algebraMap A Γ(𝒳, U)) = hW.fromSpec ≫ u ≫ f := by
      rw [← hf, ← Category.assoc, h_u_in_r, Category.assoc]
    have key : Spec.map (CommRingCat.ofHom (interleave_satisfaction.hom.comp (algebraMap A Γ(𝒳, U)))) =
        Spec.map (CommRingCat.ofHom (mk_ring_element_from_cd.hom.comp (algebraMap A (quadric_ring b)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, eval_eq_value, Category.assoc, ← huv]
      exact e1
    have h1 : Spec.map interleave_satisfaction w_is = hU.primeIdealOf y := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, h_u_in_r, Scheme.Hom.comp_apply, hpW]
      exact hz
    have h2 : v z = Spec.map mk_ring_element_from_cd w_is := by
      rw [eval_eq_value, Scheme.Hom.comp_apply, hpW]
    have := hu
    refine ⟨Γ(Y, W), inferInstance, interleave_satisfaction.hom, mk_ring_element_from_cd.hom, w_is.asIdeal,
      Etale.etale_appLE u hU hW hWU, ?_, ?_, inferInstance, ?_, ?_⟩
    · have := frame_derivative_formula
      have : Etale (Spec.map mk_ring_element_from_cd) := by rw [eval_eq_value]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
    · simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective key)
    · exact (spec_map_as_ideal_comap interleave_satisfaction w_is).symm.trans (congrArg PrimeSpectrum.asIdeal h1)
    · intro j
      have h3 := spec_map_as_ideal_comap mk_ring_element_from_cd w_is
      have := hX j
      rw [h2, h3] at this
      exact this
  · rintro ⟨B', _, interleave_satisfaction, mk_ring_element_from_cd, q', hu, frame_derivative_formula, huv, hq', hcomap, hX⟩
    let off_diagonal_block : Spec (.of B') := (show PrimeSpectrum B' from ⟨q', hq'⟩)
    have z_decomposition : off_diagonal_block.asIdeal = q' := rfl
    refine ⟨Spec (.of B'), spec interleave_satisfaction ≫ hU.fromSpec, spec mk_ring_element_from_cd, off_diagonal_block, ?_, ?_, ?_, ?_, ?_⟩
    · have : Etale (spec interleave_satisfaction) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hu
      infer_instance
    · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr frame_derivative_formula
    · rw [Category.assoc, hf]
      simp only [spec, ← Spec.map_comp]
      congr 1
      ext1
      exact huv
    · rw [Scheme.Hom.comp_apply]
      have : spec interleave_satisfaction off_diagonal_block = hU.primeIdealOf y :=
        PrimeSpectrum.ext (by rw [spec, spec_map_as_ideal_comap, z_decomposition]; exact hcomap)
      rw [this, hU.fromSpec_primeIdealOf]
    · intro j
      rw [spec, spec_map_as_ideal_comap, z_decomposition]
      exact hX j

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
