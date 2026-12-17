module
public import Proofs.subfield_closure_embedding
public import Proofs.compatible_ring_factorization
public import Proofs.compatible_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace dual_subfield_closure
open Module

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F]
  {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F}

abbrev step_three (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* dual_algebraic_closure_Q) : Subfield F :=
  Subfield.closure (Set.range ψ ∪ algebraMap dual_algebraic_closure_Q F '' Set.range a₃)

def dual_a3_cod_restrict (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* dual_algebraic_closure_Q) : L₃ →+* step_three ψ a₃ :=
  ((algebraMap dual_algebraic_closure_Q F).comp a₃).codRestrict _ fun x =>
    Subfield.subset_closure (Or.inr ⟨a₃ x, ⟨x, rfl⟩, rfl⟩)

def dual_psi_cod_restrict (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* dual_algebraic_closure_Q) : K →+* step_three ψ a₃ :=
  ψ.codRestrict _ fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

theorem dual_a3_coeq {L₃ : Type} [Field L₃] (a₃ : L₃ →+* dual_algebraic_closure_Q) (x : L₃) :
    (dual_a3_cod_restrict ψ a₃ x : F) = algebraMap dual_algebraic_closure_Q F (a₃ x) := rfl

theorem dual_isomorphic_extension (hψ : proper_flat_pullback_cover_structure a ψ) {L₃ : Type} [Field L₃] [Algebra L L₃]
    [FiniteDimensional L L₃] (a₃ : L₃ →+* dual_algebraic_closure_Q) (h₃ : a₃.comp (algebraMap L L₃) = a) :
    commuting_square_compatible (algebraMap L L₃) (algebraMap L K) (dual_a3_cod_restrict ψ a₃) (dual_psi_cod_restrict ψ a₃) := by
  refine smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.height_one_spectrum_transfer_2.field_extension_compatibility _ _
    (algebraic_in_range_of_algebra_map hψ) ?_ ?_
  · ext l
    change algebraMap dual_algebraic_closure_Q F (a₃ (algebraMap L L₃ l)) = ψ (algebraMap L K l)
    rw [← RingHom.comp_apply a₃, h₃]
    exact (RingHom.congr_fun hψ.1 l).symm
  · refine eq_top_iff.2 ((subfield_closure_preimage_is_top
      (Set.range ψ ∪ algebraMap dual_algebraic_closure_Q F '' Set.range a₃)).symm.le.trans (Subfield.closure_mono ?_))
    rintro z (⟨x, hx⟩ | ⟨c, ⟨y, rfl⟩, hc⟩)
    · exact Or.inr ⟨x, Subtype.ext hx⟩
    · exact Or.inl ⟨y, Subtype.ext hc⟩

theorem dual_extension_ring_hom_existence (hψ : proper_flat_pullback_cover_structure a ψ) {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* dual_algebraic_closure_Q) (hab : a'.comp b = a)
    (h₁ : commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (M : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ M] (haM : ∀ l, a' l ∈ M) :
    ∃ f : K' →+* step_three ψ (algebraMap M dual_algebraic_closure_Q),
      f.comp (algebraMap K K') = dual_psi_cod_restrict ψ (algebraMap M dual_algebraic_closure_Q) ∧
        commuting_square_compatible (a'.codRestrict M haM) (algebraMap L' K')
          (dual_a3_cod_restrict ψ (algebraMap M dual_algebraic_closure_Q)) f := by
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  letI : Algebra L M := ((a'.codRestrict M haM).comp b).toAlgebra
  haveI : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ L M
  have h₂ :=
    dual_isomorphic_extension hψ (algebraMap M dual_algebraic_closure_Q) (RingHom.ext fun l => RingHom.congr_fun hab l)
  refine smooth_frame_approximation_height_bounds.height_bound_base_change.derivation_induces_residue_derivation (a'.codRestrict M haM) _ _ h₁ h₂ ?_
  letI : Algebra L' M := (a'.codRestrict M haM).toAlgebra
  exact Module.Finite.of_restrictScalars_finite ℚ L' M

theorem finite_dim_intermediate_field_containing_finite_set (a' : L →+* dual_algebraic_closure_Q) (T : Finset dual_algebraic_closure_Q) :
    ∃ M : IntermediateField ℚ dual_algebraic_closure_Q, FiniteDimensional ℚ M ∧ (∀ l, a' l ∈ M) ∧ ∀ c ∈ T, c ∈ M := by
  let f : L →ₐ[ℚ] dual_algebraic_closure_Q := a'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set dual_algebraic_closure_Q)) :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  exact ⟨f.fieldRange ⊔ IntermediateField.adjoin ℚ (T : Set dual_algebraic_closure_Q), inferInstance,
    fun l => le_sup_left (α := IntermediateField ℚ dual_algebraic_closure_Q) ⟨l, rfl⟩,
    fun c hc =>
      le_sup_right (α := IntermediateField ℚ dual_algebraic_closure_Q) (IntermediateField.subset_adjoin ℚ _ hc)⟩

theorem linear_independence_preservation_under_compatible_map (hψ : proper_flat_pullback_cover_structure a ψ) {L' K' : Type} [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* dual_algebraic_closure_Q)
    (hab : a'.comp b = a)
    (h₁ : commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (ψ' : K' →+* F)
    (hK : ψ'.comp (algebraMap K K') = ψ)
    (hL : ψ'.comp (algebraMap L' K') = (algebraMap dual_algebraic_closure_Q F).comp a')
    {n : ℕ} {y : Fin n → K'} (hy : LinearIndependent L' y) : LinearIndependent dual_algebraic_closure_Q (ψ' ∘ y) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨M, hM, haM, h_vec_mul_zero_2⟩ := finite_dim_intermediate_field_containing_finite_set a' (Finset.univ.image g)
  obtain ⟨f, hfK, hf⟩ := dual_extension_ring_hom_existence hψ b a' hab h₁ M haM
  have fl_psi_eq_phi : ∀ z, (f z : F) = ψ' z := by
    intro z
    have htop :
        z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) := by
      rw [h₁.2.2]; exact Subfield.mem_top z
    refine RingHom.eqOn_field_closure (f := (step_three ψ (algebraMap M dual_algebraic_closure_Q)).subtype.comp f)
      (g := ψ') ?_ htop
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · change ((f.comp (algebraMap L' K') l : step_three ψ (algebraMap M dual_algebraic_closure_Q)) : F) = _
      rw [hf.1]
      exact (RingHom.congr_fun hL l).symm
    · change ((f.comp (algebraMap K K') k : step_three ψ (algebraMap M dual_algebraic_closure_Q)) : F) = _
      rw [hfK]
      exact (RingHom.congr_fun hK k).symm
  have hind := hf.2.1
  have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e₁] at hind
  letI : Algebra M (step_three ψ (algebraMap M dual_algebraic_closure_Q)) := (dual_a3_cod_restrict ψ (algebraMap M dual_algebraic_closure_Q)).toAlgebra
  have hli := hind n y hy
  have hg' : ∑ i, algebraMap dual_algebraic_closure_Q F (g i) * ψ' (y i) = 0 := by
    simpa [Algebra.smul_def] using hg
  have h0 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, h_vec_mul_zero_2 _ (Finset.mem_image_of_mem g
    (Finset.mem_univ i))⟩) (Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      dual_a3_coeq, fl_psi_eq_phi] using hg')) i
  exact congrArg Subtype.val h0

public theorem dual_main_theorem_dual_subfield_closure : dual_prop_finite_generation_extension := by
  intro L K F _ _ _ _ _ _ a ψ hψ
  refine ⟨fun S C => finite_ext_contains_finsets hψ S C, ?_⟩
  intro L' _ _ b a' hab
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  refine ⟨⟨step_three ψ a', inferInstance, (dual_a3_cod_restrict ψ a').toAlgebra, (dual_psi_cod_restrict ψ a').toAlgebra,
    dual_isomorphic_extension hψ a' hab⟩, ?_⟩
  intro K' _ _ _ h₁
  let M : IntermediateField ℚ dual_algebraic_closure_Q := a'.toRatAlgHom.fieldRange
  haveI : FiniteDimensional ℚ M :=
    (AlgEquiv.ofInjectiveField a'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have haM : ∀ l, a' l ∈ M := fun l => ⟨l, rfl⟩
  have analytic_at_m : Set.range (algebraMap M dual_algebraic_closure_Q) = Set.range a' := by
    ext y
    constructor
    · rintro ⟨⟨y', l, hl⟩, rfl⟩
      exact ⟨l, hl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨a' l, haM l⟩, rfl⟩
  have h_snd_eq_zero : step_three ψ (algebraMap M dual_algebraic_closure_Q) = step_three ψ a' := by
    simp only [step_three, analytic_at_m]
  obtain ⟨f, hfK, hf⟩ := dual_extension_ring_hom_existence hψ b a' hab h₁ M haM
  set ψ' : K' →+* F := (step_three ψ (algebraMap M dual_algebraic_closure_Q)).subtype.comp f with hψ'
  have hK' : ψ'.comp (algebraMap K K') = ψ :=
    RingHom.ext fun k => congrArg Subtype.val (RingHom.congr_fun hfK k)
  have hL' : ψ'.comp (algebraMap L' K') = (algebraMap dual_algebraic_closure_Q F).comp a' :=
    RingHom.ext fun l => congrArg Subtype.val (RingHom.congr_fun hf.1 l)
  have hsurj : ∀ x (hx : x ∈ step_three ψ (algebraMap M dual_algebraic_closure_Q)), ∃ z, f z = ⟨x, hx⟩ := by
    intro x hx
    have hmem : (⟨x, hx⟩ : step_three ψ (algebraMap M dual_algebraic_closure_Q)) ∈ f.fieldRange := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_) (hf.2.2 ▸ Subfield.mem_top _)
      · rintro _ ⟨⟨m, l, hl⟩, rfl⟩
        refine ⟨algebraMap L' K' l, ?_⟩
        rw [← RingHom.comp_apply f, hf.1]
        exact congrArg (dual_a3_cod_restrict ψ (algebraMap M dual_algebraic_closure_Q)) (Subtype.ext hl)
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    exact hmem
  refine ⟨ψ', ⟨hL', ?_, ?_⟩, hK', ?_⟩
  · have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap dual_algebraic_closure_Q F).toAlgebra = ‹Algebra dual_algebraic_closure_Q F› :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [e₁, e₂]
    intro n y hy
    exact linear_independence_preservation_under_compatible_map hψ b a' hab h₁ ψ' hK' hL' hy
  · refine top_unique (hψ.2.2 ▸ Subfield.closure_mono (Set.union_subset_union_right _ ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K K' k, RingHom.congr_fun hK' k⟩
  · rw [show Subfield.closure (Set.range ψ ∪ algebraMap dual_algebraic_closure_Q F '' Set.range a') =
        step_three ψ (algebraMap M dual_algebraic_closure_Q) from h_snd_eq_zero.symm]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (f z).2
    · intro hx
      obtain ⟨z, hz⟩ := hsurj x hx
      exact ⟨z, congrArg Subtype.val hz⟩

end dual_subfield_closure
end bounded_height_framework.gaussian_theta_transformations.Dual
