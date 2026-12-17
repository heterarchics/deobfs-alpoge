import Proofs.open_ideal_scheme_cover

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_4.derivation_height_main Limits

noncomputable section

namespace scheme_lifts_and_open_cover

variable {K : intermediate_field_Q_abelian_variety_classification} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : torque_structure K}
  {T : functor_structure ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X)}
  {o : Fin (r + 1)} (ho : T.chart_covering_bijection o) (hψ : poly_ring_map_commutes T ψ)

include hψ in
theorem away_ring_hom_is_monotone : Mono (away_to_function_field_ring_hom ψ ho) :=
  ⟨fun {Z} g₁ g₂ h => Z.affineCover.hom_ext g₁ g₂ fun _ =>
    spec_map_right_cancellable ho hψ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (Z.affineCover.f _ ≫ ·) h).trans (Category.assoc _ _ _).symm))⟩

theorem top_le_preimage_of_open_immersion : ⊤ ≤ away_to_function_field_ring_hom ψ ho ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ o :=
  (preimage_covering_iff_existence hψ (chosen_mul_structure ho) o).2 ⟨_, chosen_structure_satisfies_property ho⟩

theorem ring_hom_factorization_derivation_valuation_restriction_tools_dup {A : CommRingCat} (f : Spec A ⟶ G.X.left) (hf : ⊤ ≤ f ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ o) :
    ∃ g : Spec A ⟶ Spec (.of (away_ring_ideal_sheaf_smooth_resolution ρ o)), g ≫ away_to_function_field_ring_hom ψ ho = f := by
  letI := induced_algebra_from_morphism f
  have hP := recover_point_roundtrip (ψ := ψ) f (induced_algebra_instance_lemma f)
  obtain ⟨y, hy⟩ := (preimage_covering_iff_existence hψ (recover_point_from_morphism (ψ := ψ) f (induced_algebra_instance_lemma f)) o).1 (by rw [hP]; exact hf)
  exact ⟨_, (psi_left_factors_through_spec_map ho hψ hy).symm.trans hP⟩

theorem preimage_condition_for_composed_morphism {Y : Scheme} (f : Y ⟶ (nonvanishing_locus_open_subscheme hψ o).toScheme) :
    ⊤ ≤ (f ≫ (nonvanishing_locus_open_subscheme hψ o).ι) ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ o := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact le_rfl

def lift_spec_morphism {A : CommRingCat} (f : Spec A ⟶ (nonvanishing_locus_open_subscheme hψ o).toScheme) : Spec A ⟶ Spec (.of (away_ring_ideal_sheaf_smooth_resolution ρ o)) :=
  (ring_hom_factorization_derivation_valuation_restriction_tools_dup ho hψ (f ≫ (nonvanishing_locus_open_subscheme hψ o).ι) (preimage_condition_for_composed_morphism hψ f)).choose

theorem lift_composes_to_inclusion {A : CommRingCat} (f : Spec A ⟶ (nonvanishing_locus_open_subscheme hψ o).toScheme) :
    lift_spec_morphism ho hψ f ≫ away_to_function_field_ring_hom ψ ho = f ≫ (nonvanishing_locus_open_subscheme hψ o).ι :=
  (ring_hom_factorization_derivation_valuation_restriction_tools_dup ho hψ (f ≫ (nonvanishing_locus_open_subscheme hψ o).ι) (preimage_condition_for_composed_morphism hψ f)).choose_spec

def glue_lift_to_global_morphism : (nonvanishing_locus_open_subscheme hψ o).toScheme ⟶ Spec (.of (away_ring_ideal_sheaf_smooth_resolution ρ o)) :=
  (nonvanishing_locus_open_subscheme hψ o).toScheme.affineCover.glueMorphisms 
    (fun i => lift_spec_morphism ho hψ ((nonvanishing_locus_open_subscheme hψ o).toScheme.affineCover.f i)) fun i k => by
    haveI := away_ring_hom_is_monotone ho hψ
    refine (cancel_mono (away_to_function_field_ring_hom ψ ho)).1 ((Category.assoc _ _ _).trans ?_)
    refine ((congrArg (pullback.fst _ _ ≫ ·) (lift_composes_to_inclusion ho hψ _)).trans ?_).trans (Category.assoc _ _ _).symm
    refine (pullback.condition_assoc _).trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (lift_composes_to_inclusion ho hψ _)).symm

theorem global_lift_composes_to_inclusion : glue_lift_to_global_morphism ho hψ ≫ away_to_function_field_ring_hom ψ ho = (nonvanishing_locus_open_subscheme hψ o).ι :=
  Scheme.Cover.hom_ext (nonvanishing_locus_open_subscheme hψ o).toScheme.affineCover _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ away_to_function_field_ring_hom ψ ho) (Scheme.Cover.ι_glueMorphisms _ _ _ i)).trans
      (lift_composes_to_inclusion ho hψ _))

theorem range_subset_of_open_immersion : Set.range (away_to_function_field_ring_hom ψ ho) ⊆ Set.range (nonvanishing_locus_open_subscheme hψ o).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨b, rfl⟩
  exact top_le_preimage_of_open_immersion ho hψ (show b ∈ ⊤ from trivial)

include ho in
theorem is_affine_open_subscheme : IsAffineOpen (nonvanishing_locus_open_subscheme hψ o) := by
  haveI := away_ring_hom_is_monotone ho hψ
  let u := IsOpenImmersion.lift (nonvanishing_locus_open_subscheme hψ o).ι (away_to_function_field_ring_hom ψ ho) (range_subset_of_open_immersion ho hψ)
  have hu : u ≫ (nonvanishing_locus_open_subscheme hψ o).ι = away_to_function_field_ring_hom ψ ho := IsOpenImmersion.lift_fac _ _ _
  have h₁ : glue_lift_to_global_morphism ho hψ ≫ u = 𝟙 _ := by
    rw [← cancel_mono (nonvanishing_locus_open_subscheme hψ o).ι, Category.assoc, hu, global_lift_composes_to_inclusion, Category.id_comp]
  have h₂ : u ≫ glue_lift_to_global_morphism ho hψ = 𝟙 _ := by
    rw [← cancel_mono (away_to_function_field_ring_hom ψ ho), Category.assoc, global_lift_composes_to_inclusion, hu, Category.id_comp]
  haveI : IsIso (glue_lift_to_global_morphism ho hψ) := ⟨⟨u, h₁, h₂⟩⟩
  exact IsAffine.of_isIso (glue_lift_to_global_morphism ho hψ)

end scheme_lifts_and_open_cover

end

end abelian_variety_computability.torque_structure
