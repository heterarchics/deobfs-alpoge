module
public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory

attribute [-instance] V_structure.charZero_instance_V_K

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma adjoin_simple_subfield_is_top {F : Type} [Field F] [NumberField F] (x : F)
    (S : Subfield (IntermediateField.adjoin ℚ {x}))
    (hS : (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
      IntermediateField.adjoin ℚ {x}) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨y, hy⟩ -
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hS
  | algebraMap c =>
    change algebraMap ℚ (IntermediateField.adjoin ℚ {x}) c ∈ S
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S c
  | add z w _ _ hz hw => exact S.add_mem hz hw
  | inv z _ hz => exact S.inv_mem hz
  | mul z w _ _ hz hw => exact S.mul_mem hz hw

theorem existence_of_residue_points_result : implies_existence_of_residue_points := by
  intro coefficients_realizable_as_mvpolynomials F _ _ x
  obtain ⟨e, he⟩ := coefficients_realizable_as_mvpolynomials 0
  let ξ : IntermediateField.adjoin ℚ {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let φ : Γ(proj_scheme, basic_open_of_variable 0) →+* IntermediateField.adjoin ℚ {x} :=
    (Polynomial.aeval ξ).toRingHom.comp e.toRingHom
  have hU : IsAffineOpen (basic_open_of_variable 0) :=
    Proj.isAffineOpen_basicOpen _ _ (variable_in_degree_one_kahler_differential_scheme_theory 0) one_pos
  let f : Spec (CommRingCat.of (IntermediateField.adjoin ℚ {x})) ⟶ proj_scheme :=
    Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let pt := f (IsLocalRing.closedPoint (CommRingCat.of (IntermediateField.adjoin ℚ {x})))
  let ψ : proj_scheme.residueField pt ⟶ _ :=
    proj_scheme.descResidueField (Scheme.stalkClosedPointTo f)
  have existence_special_eigenvector : pt ∈ basic_open_of_variable 0 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h1 : proj_scheme.presheaf.germ (basic_open_of_variable 0) pt existence_special_eigenvector ≫
      proj_scheme.residue pt ≫ ψ = CommRingCat.ofHom φ := by
    rw [Scheme.residue_descResidueField]
    change proj_scheme.presheaf.germ (basic_open_of_variable 0) pt existence_special_eigenvector ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = _
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc]
    erw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo_Spec]
    rw [Iso.inv_hom_id_assoc]
  have key : ∀ σ, ψ.hom ((proj_scheme.residue pt).hom
      (proj_scheme.presheaf.germ (basic_open_of_variable 0) pt existence_special_eigenvector σ)) = φ σ := fun σ =>
    congrArg (fun g => CommRingCat.Hom.hom g σ) h1
  have hgen : φ (e.symm Polynomial.X) = ξ := by
    change Polynomial.aeval ξ (e (e.symm Polynomial.X)) = ξ
    rw [e.apply_symm_apply, Polynomial.aeval_X]
  have hsurj : Function.Surjective ψ.hom := by
    intro y
    have hS := adjoin_simple_subfield_is_top x ψ.hom.fieldRange
      ⟨_, (key (e.symm Polynomial.X)).trans hgen⟩
    exact (hS ▸ Subfield.mem_top y : y ∈ ψ.hom.fieldRange)
  refine ⟨⟨pt, RingEquiv.ofBijective ψ.hom ⟨ψ.hom.injective, hsurj⟩, fun c => ?_⟩,
    proj_scheme.presheaf.germ (basic_open_of_variable 0) pt existence_special_eigenvector (e.symm Polynomial.X), ?_, ?_⟩
  · exact congrArg (fun g : ℚ →+* IntermediateField.adjoin ℚ {x} => g c)
      (Subsingleton.elim (ψ.hom.comp ((proj_scheme.residue pt).hom.comp
        ((proj_scheme.presheaf.germ ⊤ pt trivial).hom.comp instance_kahler_differential_scheme_theory_2.const)))
        (algebraMap ℚ _))
  · refine (he pt existence_special_eigenvector).trans ?_
    change coordinate_pair (0 + 1) / coordinate_pair 0 = coordinate_pair 1
    simp [coordinate_pair]
  · exact (key _).trans hgen

end bounded_height_framework.V.extended_scheme_height_properties
