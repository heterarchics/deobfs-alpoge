import Proofs.modular_form_axioms

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry IntermediateField derivation_interpolation_data

private theorem spec_ring_hom_eval_eq (b : verification_structure_A) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (σ : X.functionField →+* L) {p : Spec (.of L) ⟶ X} {f z} (h : stalk_eval_at_point p f z) (e : p = spec σ ≫ generic_point_to_integral_scheme X) :
    σ f = z := by
  have v := ((b.stalk_specialization X X.functionField (generic_point_to_integral_scheme X)).2.2 L σ).2 f z
  erw [← e] at v
  obtain ⟨_, ⟨a, rfl, rfl⟩, rfl⟩ := v.1 h
  exact congrArg (fun φ => σ (φ.hom a)) (X.stalkClosedPointTo_fromSpecStalk (genericPoint X)).symm

private theorem curve_morphism_composite_identity {F : Type} [Field F] {C C' : smooth_proper_integral_curve F} (e : C'.field ≃ₐ[F] C.field) {f : C.X ⟶ C'.X}
    {g : C'.X ⟶ C.X} (hf : f ≫ C'.hom = C.hom) (hg : g ≫ C.hom = C'.hom)
    (hf' : generic_point_to_integral_scheme _ ≫ f = spec (e : C'.field →+* C.field) ≫ generic_point_to_integral_scheme _)
    (hg' : generic_point_to_integral_scheme _ ≫ g = spec (e.symm : C.field →+* C'.field) ≫ generic_point_to_integral_scheme _) : f ≫ g = 𝟙 _ := by
  have : IsDominant (generic_point_to_integral_scheme C.X) := ⟨(dense_iff_closure_eq.2 (genericPoint_spec C.X)).mono
    (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩
  refine ext_of_isDominant_of_isSeparated C.hom (by simp [hf, hg]) (generic_point_to_integral_scheme C.X) ?_
  rw [reassoc_of% hf', hg', ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    show (e : C'.field →+* C.field).comp e.symm = .id _ from RingHom.ext e.apply_symm_apply]
  simp

theorem ring_homomorphism_preservation : full_axioms_to_frame_compat_prop := fun b F _ C C' e => by
  obtain ⟨f, hf, hf'⟩ := b.extends_embedding_to_complex F C C' e
  obtain ⟨g, hg, hg'⟩ := b.extends_embedding_to_complex F C' C e.symm
  refine ⟨⟨f, g, curve_morphism_composite_identity e hf hg hf' hg', curve_morphism_composite_identity e.symm hg hf hg' hf'⟩, hf, fun x x' h => ?_⟩
  obtain ⟨r, hr⟩ := b.opaque_main_result_conclusion F C'
  let y : C'.pointed_stalk_hom := ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩
  have m (x : C'.pointed_stalk_hom) (u) : u ∈ (r x).1 ↔ u ∈ stalk_image_subring x.sequence_term := hr x ▸ Iff.rfl
  have l (u) (hu : u ∈ (r y).1) : e u ∈ stalk_image_subring x.sequence_term ∧ (regular_and_invertible x.sequence_term (e u) ↔ regular_and_invertible y.sequence_term u) := by
    obtain ⟨u', h1, h2, h3, -⟩ := (b.iterative_approx_estimates C.X C'.X f).2 x.sequence_term u ((m y u).1 hu)
    obtain rfl := spec_ring_hom_eval_eq b (e : C'.field →+* C.field) h1 hf'
    exact ⟨h2, h3⟩
  refine congrArg Subtype.val (r.injective (Subtype.ext (le_antisymm (fun u hu => (m _ _).2 ((h u).1 (l u hu).1))
    fun u hu => ((r y).1.mem_or_inv_mem u).elim id fun i => ?_)) : y = x')
  rcases eq_or_ne u 0 with rfl | u0
  · exact zero_mem _
  · simpa [m] using ((l _ i).2.1 ⟨by simpa, (l _ i).1, by simpa using (h u).2 ((m _ _).1 hu)⟩).2.2

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
