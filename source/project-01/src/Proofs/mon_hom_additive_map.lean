import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.matrix_intertwining_equiv

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec CategoryTheory AlgebraicGeometry MonObj lattice_reindexing_linear_maps.finite_cover_structure

namespace monoid_hom_additive_extension

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {R : Type} [CommRing R] {i : K →+* R}

noncomputable def mon_hom_additive_map (f : A.X ⟶ A.X) [IsMonHom f] : valuation_ring_structure A i →+ valuation_ring_structure A i where
  toFun P := Additive.ofMul (P.hom ≫ f)
  map_zero' := one_comp f
  map_add' P Q := mul_comp P.hom Q.hom f

theorem mon_hom_to_add_hom (f : A.X ⟶ A.X) [IsMonHom f] :
    axiom_bundle.hodge_structure_props (A := embed_real_vector A) (B := embed_real_vector A) (mon_hom_additive_map f : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup A) :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition],
    fun P s h₁ _ => by
      rw [← Category.assoc, h₁]
      rfl⟩

theorem ext_hom_composition_with_morphism (f : A.X ⟶ A.X) [IsMonHom f]
    (h : axiom_bundle.hodge_structure_props (A := embed_real_vector A) (B := embed_real_vector A) (mon_hom_additive_map f : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup A))
    (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (P : axiom_bundle.valuation_ring_structure (embed_real_vector A) (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) :
    (axiom_bundle.good_pair_condition_algebraic_independence_heights_3.ext h e rfl rfl P).additive_spec_hom_left_component = P.additive_spec_hom_left_component ≫ f.left := by
  have hm : axiom_bundle.good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h = Limits.pullback.fst _ _ ≫ f.left := axiom_bundle.good_pair_condition_algebraic_independence_heights_3.morphism_equality_via_points
    ((axiom_bundle.good_pair_condition_algebraic_independence_heights_3.choose_morphism_compatibility h).trans (by
      rw [Category.assoc, Over.w]
      exact Limits.pullback.condition.symm))
    (fun P => (axiom_bundle.good_pair_condition_algebraic_independence_heights_3.choose_morphism_point_action h P).trans (by rw [axiom_bundle.good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst_assoc]; rfl))
  change axiom_bundle.good_pair_condition_algebraic_independence_heights_3.scaling_to_gamma e rfl P ≫ axiom_bundle.good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h = _
  rw [hm, axiom_bundle.good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst_assoc]

end monoid_hom_additive_extension

open monoid_hom_additive_extension in
theorem existence_of_compatible_cover_homomorphism_height_approximation_main_2 : monoid_hom_additive_extension := by
  intro K _ A e m c U t u x k Z X f law
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (dim A)) (Fin (dim A)) ℂ, ∀ z,
      (u (T *ᵥ z)).additive_spec_hom_left_component = (u z).additive_spec_hom_left_component ≫ f.hom.hom.left := by
    have h := mon_hom_to_add_hom (A := A) f.hom.hom
    obtain ⟨T, hT⟩ := equiv_isomorphism_implies_matrix_intertwining (A := embed_real_vector A) (B := embed_real_vector A) (e := e) (t := t) (t' := t)
      (u := u) (u' := u) h ⟨x.1, x.2, x.3, x.4⟩ ⟨x.1, x.2, x.3, x.4⟩
    exact ⟨T, fun z =>
      (congrArg axiom_bundle.valuation_ring_structure.additive_spec_hom_left_component (hT z)).symm.trans (ext_hom_composition_with_morphism f.hom.hom h e (u z))⟩
  obtain ⟨E, hE⟩ := Z.symm_implies.lift_equiv_from_images
  set M := Z.linear⁻¹ * T * Z.linear with hM
  let real : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A)) :=
    E.symm.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars ℝ) ∘ₗ E.toLinearMap
  have ae_main_result_linear (a) : affine_transform Z.Ω (real a) = M *ᵥ affine_transform Z.Ω a := by
    simp [real, ← hE]
  have centralizer_adjoin_approx (a) : (Z.cover (real a)).additive_spec_hom_left_component = (Z.cover a).additive_spec_hom_left_component ≫ f.hom.hom.left := by
    rw [Z.opens_range_cover, Z.opens_range_cover, ae_main_result_linear, mulVec_mulVec, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ Z.det_ne_zero.isUnit, Matrix.one_mul, ← mulVec_mulVec, hT]
  have hcov (a) : Z.cover (real a) = mon_hom_additive_map f.hom.hom (Z.cover a) := valuation_ring_structure.ext (centralizer_adjoin_approx a)
  have rat (l) : IsRat (real (lattice_span l)) := by
    obtain ⟨l', hl'⟩ := Z.kernel (real (k • lattice_span l)) (by rw [hcov, Z.exponent, map_zero])
    exact ⟨k, l', Z.ne_zero, by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hl']⟩
  obtain ⟨p, hp⟩ := rational_linear_lift rat
  refine ⟨⟨p, real, fun a => (hp a).symm, ⟨M, fun a => by rw [law.period, ae_main_result_linear]⟩,
    fun a ha => ?_, fun σ a a' ha => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 ((law.periods (replace_form (p a))).2 (by
      rw [hp, hcov, (law.periods (replace_form a)).1 (shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.2 ⟨a, ha, rfl⟩), map_zero]))
    rwa [← integral_lattice_valuation.injective_integral_lattice_valuation hb']
  · refine (law.action σ _ _).2 ?_
    have hm := (law.action σ a a').1 ha
    unfold abelian_cover_data.row_op_closed_property at hm ⊢
    rw [hp, hp, centralizer_adjoin_approx, centralizer_adjoin_approx, hm, Category.assoc]
  · change (Z.cover (real a)).hom = _
    rw [hcov]
    rfl

end matrix_quadratic_forms_2.height_approximation_main
