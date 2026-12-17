import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.flat_ideal_sheaf_pullback
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.closed_immersion_retraction
import Background.smooth_closed_immersion_ext
import Background.affine_space_reindex_iso
import Background.smooth_base_change_finite_type
import Background.flat_generalizing_map
import Background.closed_immersion_resolution
import Background.affine_coordinate_extension
import Background.extended_presentation_exists
import Background.local_chart_smooth
import Background.translation_endomorphism
import Background.sigma_desc_pullback_iso
import Background.ideal_sheaf_localization
import Background.scheme_open_cover_reduced
import Background.scheme_dim_torsion_data
import Background.affine_embedding_tower

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem locally_of_finite_type_zariski_local :
    IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) := by
  have r_exists : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ r_exists

private theorem flat_zariski_local :
    IsZariskiLocalAtSource (@Flat.{u}) := by
  have r_exists : HasRingHomProperty (@Flat.{u}) RingHom.Flat := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Flat.{u}) _ r_exists

private theorem locally_of_finite_type_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (Limits.Sigma.desc f) := by
  have := locally_of_finite_type_zariski_local
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem flat_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Flat (f i)) : Flat (Limits.Sigma.desc f) := by
  have := flat_zariski_local
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem smooth_covering_lift (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_regular_embedding_2 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → tale_covering_condition q [])
    (Y V : Scheme.{u}) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    (analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.LocallyOfFiniteType analytic_shift_preservation] [AlgebraicGeometry.QuasiCompact analytic_shift_preservation]
    (G : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (P : closed_immersion_data G)
    (H : smooth_closed_immersion_data k V analytic_shift_preservation) (Q : closed_immersion_data H)
    (u : V ⟶ Y) (r : ℕ) (hu : u ≫ indexed_family_pullback_along_sigma = analytic_shift_preservation)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (pt : ι → ↥V)
    (ch : ∀ i, extended_presentation_data P H u r (pt i))
    (N : ℕ) (hN : ∀ i, (ch i).threshold ≤ N)
    (hcov : (⨆ i, (ch i).nonvanishing_set) = ⊤) :
    ∃ (V'' : Scheme.{u}) (h_v_double_prime : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_v_double_prime ∧ AlgebraicGeometry.QuasiCompact h_v_double_prime ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ analytic_shift_preservation = h_v_double_prime ∧
      (∃ (G' : smooth_closed_immersion_data k V'' h_v_double_prime) (f : G'.ambient_affine_space ⟶ G.ambient_affine_space),
        Nonempty (closed_immersion_data G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.ambient_structure_morphism = G'.ambient_structure_morphism ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : smooth_closed_immersion_data k V'' h_v_double_prime) (g : H'.ambient_affine_space ⟶ H.ambient_affine_space),
        Nonempty (closed_immersion_data H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.ambient_structure_morphism = H'.ambient_structure_morphism ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have spec_subsingleton : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_is_affine_3 : ∀ i, IsAffine (((ch i).nonvanishing_set).toScheme) := fun i =>
    (ch i).local_chart_open_is_affine_open
  have h_is_affine_5 : ∀ i, IsAffine ((ch i).ambient_affine_space) := fun i => (ch i).ambient_affine
  have h_is_affine_open : ∀ i, IsAffine ((H.ambient_affine_space.basicOpen ((ch i).func)).toScheme) := fun i =>
    (isAffineOpen_top H.ambient_affine_space).basicOpen ((ch i).func)
  have h_affine_open_4 : IsAffine (disjoint_union_of_opens V fun i => (ch i).nonvanishing_set) :=
    isAffine_of_affine_open_cover V _ fun i => (ch i).local_chart_open_is_affine_open
  have h_compact_space_2 : CompactSpace ↥(disjoint_union_of_opens V fun i => (ch i).nonvanishing_set) := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ι → k, Function.Injective e := by
    refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : k), fun a b hab => ?_⟩
    have h2 : (Fintype.equivFin ι a : ℕ) = (Fintype.equivFin ι b : ℕ) := Nat.cast_injective hab
    exact (Fintype.equivFin ι).injective (Fin.eq_of_val_eq h2)
  refine ⟨disjoint_union_of_opens V (fun i => (ch i).nonvanishing_set),
    (disjoint_union_to_scheme_morphism V fun i => (ch i).nonvanishing_set) ≫ analytic_shift_preservation,
    disjoint_union_to_scheme_morphism V (fun i => (ch i).nonvanishing_set),
    h_affine_open_4, inferInstance, inferInstance,
    quasi_compact_of_subsingleton_target .., inferInstance,
    cover_morphism_surjective V _ hcov, rfl, ?_, ?_⟩
  · have is_pullback_2 : IsPullback (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank)
        ((disjoint_union_to_scheme_morphism V fun i => (ch i).nonvanishing_set) ≫ u)
        (Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) G.emb := by
      have h0 : IsPullback (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank)
          (Limits.Sigma.desc fun i => ((ch i).nonvanishing_set).ι ≫ u)
          (Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) G.emb :=
        sigma_map_desc_pullback G.emb (fun i => (ch i).ambient_affine_space)
          (fun i => ((ch i).nonvanishing_set).toScheme) (fun i => (ch i).injective_linear_preserves_rank)
          (fun i => ((ch i).nonvanishing_set).ι ≫ u) (fun i => (ch i).ambient_space_morphism)
          (fun i => (ch i).isPullback)
      have h_sigma_desc_2 : (Limits.Sigma.desc fun i => ((ch i).nonvanishing_set).ι ≫ u)
          = (disjoint_union_to_scheme_morphism V fun i => (ch i).nonvanishing_set) ≫ u := by
        refine Limits.Sigma.hom_ext _ _ fun i => ?_
        simp
      rwa [h_sigma_desc_2] at h0
    have h_sigma_smooth : Smooth (Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) :=
      smooth_sigma_desc _ fun i => (ch i).smooth_4
    have h_sigma_desc : (Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) ≫ G.ambient_structure_morphism
        = Limits.Sigma.desc fun i => (ch i).ambient_structure_morphism := by
      refine Limits.Sigma.hom_ext _ _ fun i => ?_
      simp [(ch i).comp_eq]
    have h_placeholder_2 :
        Smooth ((Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) ≫ G.ambient_structure_morphism) := by
      rw [h_sigma_desc]
      exact smooth_sigma_desc _ fun i => (ch i).ambient_smooth
    have term_mtgxbf :
        LocallyOfFiniteType ((Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) ≫ G.ambient_structure_morphism) := by
      rw [h_sigma_desc]
      exact locally_of_finite_type_sigma_desc _ fun i => (ch i).ambient_locally_finite_type
    have h_is_affine_2 : IsAffine (∐ fun i => (ch i).ambient_affine_space) := inferInstance
    have coproduct_compact : CompactSpace ↥(∐ fun i => (ch i).ambient_affine_space) := inferInstance
    have aux_claim :
        QuasiCompact ((Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) ≫ G.ambient_structure_morphism) :=
      quasi_compact_of_subsingleton_target ..
    have h_closed_immersion_3 : IsClosedImmersion (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        is_pullback_2.flip G.is_closed_immersion_2
    have h_quasi_compact_9 : QuasiCompact G.emb := inferInstance
    have h_quasi_compact_24 : QuasiCompact (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank) :=
      quasi_compact_pullback_desc is_pullback_2.flip
    have h_flat_7 : Flat (Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) :=
      flat_sigma_desc _ fun i => inferInstance
    have h_ker_sigma_map : (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank).ker
        = G.emb.ker.comap (Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) :=
      pullback_ker_comap_eq is_pullback_2.flip
    have gen_preserve_ker : gen_generic_preservation (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank).ker := by
      rw [h_ker_sigma_map]
      exact gen_generic_preservation.flat_preserves_gen_generic G.gen_preservation_2 _
    have h_sigma_map : (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank) ≫
        ((Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) ≫ G.ambient_structure_morphism)
        = (disjoint_union_to_scheme_morphism V fun i => (ch i).nonvanishing_set) ≫ analytic_shift_preservation := by
      rw [← Category.assoc, is_pullback_2.w, Category.assoc, G.comp_eq, Category.assoc, hu]
    refine ⟨mk_smooth_closed_immersion_data (∐ fun i => (ch i).ambient_affine_space)
        ((Limits.Sigma.desc fun i => (ch i).ambient_space_morphism) ≫ G.ambient_structure_morphism)
        (Limits.Sigma.map fun i => (ch i).injective_linear_preserves_rank) gen_preserve_ker h_sigma_map (h_regular_embedding_2 _ _ h_placeholder_2),
      Limits.Sigma.desc fun i => (ch i).ambient_space_morphism, ⟨?_⟩, h_sigma_smooth, rfl, is_pullback_2⟩
    have hpres : ∀ i, ∃ σ : (ch i).ambient_affine_space ⟶ affine_space k (ULift.{u, 0} (Fin (P.dim + N + 1))),
        IsClosedImmersion σ ∧
        σ ≫ affine_space_projection k (ULift.{u, 0} (Fin (P.dim + N + 1))) = (ch i).ambient_structure_morphism ∧
        smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
          (P.dim_2 + (N - r) + 1) := fun i => (ch i).presentation N (hN i)
    choose σ h_sigma_6 h_preserved_4 h_preserved_2 using hpres
    have h_closed_immersion_4 : ∀ i, IsClosedImmersion (σ i) := h_sigma_6
    have h_claim_2 :
        IsClosedImmersion (coproduct_to_target k (P.dim + N + 1) e (fun i => (ch i).ambient_affine_space) σ) :=
      coproduct_closed_immersion k (P.dim + N + 1) e he (fun i => (ch i).ambient_affine_space) σ
    have h_goal_2 :
        IsClosedImmersion (coproduct_to_affine_space_succ k (P.dim + N + 1) e (fun i => (ch i).ambient_affine_space) σ) :=
      inferInstance
    refine ⟨P.dim_2 + (N - r) + 1 + 1, P.dim + N + 1 + 1,
      coproduct_to_affine_space_succ k (P.dim + N + 1) e (fun i => (ch i).ambient_affine_space) σ, by omega, by omega,
      h_goal_2, ?_, ?_⟩
    · refine coproduct_to_affine_space_succ_projection k (P.dim + N + 1) e (fun i => (ch i).ambient_affine_space) σ _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (ch j).ambient_affine_space) i ≫
          ((Limits.Sigma.desc fun j => (ch j).ambient_space_morphism) ≫ G.ambient_structure_morphism) =
          σ i ≫ affine_space_projection k (ULift.{u, 0} (Fin (P.dim + N + 1)))
      simp [(ch i).comp_eq, h_preserved_4 i]
    · exact dimension_bound_increment eval_homogeneous_scaling_integral_nullstellensatz k (P.dim + N + 1)
        (P.dim_2 + (N - r) + 1) e he (fun i => (ch i).ambient_affine_space) σ h_preserved_2
  · have h_pullback : IsPullback
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func)))
        (disjoint_union_to_scheme_morphism V fun i => (ch i).nonvanishing_set)
        (disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) H.emb :=
      sigma_map_desc_pullback H.emb
        (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).toScheme)
        (fun i => ((ch i).nonvanishing_set).toScheme)
        (fun i => H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func))
        (fun i => ((ch i).nonvanishing_set).ι)
        (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).ι)
        (fun i => (ch i).local_chart_restriction_pullback)
    have smooth_lift : Smooth (disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) :=
      smooth_sigma_desc _ fun i => inferInstance
    have h_finite_type_3 : LocallyOfFiniteType
        (disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) :=
      inferInstance
    have flat_disjoint_union : Flat (disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) :=
      flat_sigma_desc _ fun i => inferInstance
    have h_is_affine_4 : IsAffine (disjoint_union_of_opens H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) :=
      isAffine_of_affine_open_cover H.ambient_affine_space _ fun i =>
        (isAffineOpen_top H.ambient_affine_space).basicOpen ((ch i).func)
    have h_aux_10 :
        CompactSpace ↥(disjoint_union_of_opens H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) :=
      inferInstance
    have h_smooth_7 : Smooth
        ((disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) ≫
          H.ambient_structure_morphism) := inferInstance
    have h_locally_finite_type_9 : LocallyOfFiniteType
        ((disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) ≫
          H.ambient_structure_morphism) := inferInstance
    have quasi_compact_4 : QuasiCompact
        ((disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) ≫
          H.ambient_structure_morphism) := quasi_compact_of_subsingleton_target ..
    have h_closed_immersion_7 : IsClosedImmersion
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func))) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        h_pullback.flip H.is_closed_immersion_2
    have quasi_compact_3 : QuasiCompact H.emb := inferInstance
    have quasi_compact_5 : QuasiCompact
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func))) :=
      quasi_compact_pullback_desc h_pullback.flip
    have h_log_deriv_zero :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func))).ker
          = H.emb.ker.comap
            (disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) :=
      pullback_ker_comap_eq h_pullback.flip
    have gen_preservation_3 : gen_generic_preservation
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func))).ker := by
      rw [h_log_deriv_zero]
      exact gen_generic_preservation.flat_preserves_gen_generic H.gen_preservation_2 _
    have aeval_ring_hom_eq :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func))) ≫
          ((disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) ≫
            H.ambient_structure_morphism)
          = (disjoint_union_to_scheme_morphism V fun i => (ch i).nonvanishing_set) ≫ analytic_shift_preservation := by
      rw [← Category.assoc, h_pullback.w, Category.assoc, H.comp_eq]
    refine ⟨mk_smooth_closed_immersion_data
        (disjoint_union_of_opens H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func))
        ((disjoint_union_to_scheme_morphism H.ambient_affine_space fun i => H.ambient_affine_space.basicOpen ((ch i).func)) ≫ H.ambient_structure_morphism)
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient_affine_space.basicOpen ((ch i).func)))
        gen_preservation_3 aeval_ring_hom_eq (h_regular_embedding_2 _ _ h_smooth_7),
      disjoint_union_to_scheme_morphism H.ambient_affine_space (fun i => H.ambient_affine_space.basicOpen ((ch i).func)), ⟨?_⟩, smooth_lift, rfl,
      h_pullback⟩
    have h_closed_immersion_8 : ∀ i, IsClosedImmersion
        (basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) :=
      fun i => inferInstance
    have h_forall_i_5 : ∀ i,
        (basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            affine_space_projection k (ULift.{u, 0} (Fin (Q.dim + 1)))
          = (H.ambient_affine_space.basicOpen ((ch i).func)).ι ≫ H.ambient_structure_morphism := by
      intro i
      rw [Category.assoc, reindex_iso_compat_spec_zero_section]
      exact basic_open_embedding_commutes_with_projection k Q.dim Q.toAffine ((ch i).func) H.ambient_structure_morphism
        Q.to_affine_comp_eq
    have forall_prop : ∀ i,
        smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (Q.dim + 1))))
          (basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
          (Q.dim_2 + 1) :=
      fun i => rank_bound_increment_ideal_sheaf_smooth_resolution eval_homogeneous_scaling_integral_nullstellensatz k Q.dim Q.dim_2 Q.toAffine
        ((ch i).func) Q.closed_imm_data
    have h_closed_immersion_5 : IsClosedImmersion
        (coproduct_to_target k (Q.dim + 1) e (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).toScheme)
          (fun i => basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      coproduct_closed_immersion k (Q.dim + 1) e he
        (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
    have is_closed_immersion_4 : IsClosedImmersion
        (coproduct_to_affine_space_succ k (Q.dim + 1) e (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).toScheme)
          (fun i => basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      inferInstance
    refine ⟨Q.dim_2 + 1 + 1, Q.dim + 1 + 1,
      coproduct_to_affine_space_succ k (Q.dim + 1) e (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom),
      by omega, by omega, is_closed_immersion_4, ?_, ?_⟩
    · refine coproduct_to_affine_space_succ_projection k (Q.dim + 1) e
        (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (H.ambient_affine_space.basicOpen ((ch j).func)).toScheme) i ≫
          ((disjoint_union_to_scheme_morphism H.ambient_affine_space fun j => H.ambient_affine_space.basicOpen ((ch j).func)) ≫
            H.ambient_structure_morphism) =
          (basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            affine_space_projection k (ULift.{u, 0} (Fin (Q.dim + 1)))
      rw [h_forall_i_5 i]
      simp
    · exact dimension_bound_increment eval_homogeneous_scaling_integral_nullstellensatz k (Q.dim + 1) (Q.dim_2 + 1) e he
        (fun i => (H.ambient_affine_space.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_affine_space_morphism k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
        forall_prop

theorem smooth_morphism_covering_lift
    (hS : smooth_closed_immersion_extension_prop.{u}) (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_regular_embedding_2 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → tale_covering_condition q [])
    (Y V : Scheme.{u}) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    (analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.LocallyOfFiniteType analytic_shift_preservation] [AlgebraicGeometry.QuasiCompact analytic_shift_preservation]
    (G : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (P : closed_immersion_data G)
    (H : smooth_closed_immersion_data k V analytic_shift_preservation) (Q : closed_immersion_data H)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ indexed_family_pullback_along_sigma = analytic_shift_preservation) :
    ∃ (V'' : Scheme.{u}) (h_v_double_prime : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_v_double_prime ∧ AlgebraicGeometry.QuasiCompact h_v_double_prime ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ analytic_shift_preservation = h_v_double_prime ∧
      (∃ (G' : smooth_closed_immersion_data k V'' h_v_double_prime) (f : G'.ambient_affine_space ⟶ G.ambient_affine_space),
        Nonempty (closed_immersion_data G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.ambient_structure_morphism = G'.ambient_structure_morphism ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : smooth_closed_immersion_data k V'' h_v_double_prime) (g : H'.ambient_affine_space ⟶ H.ambient_affine_space),
        Nonempty (closed_immersion_data H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.ambient_structure_morphism = H'.ambient_structure_morphism ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have h_compact_space_2 : CompactSpace ↥V := inferInstance
  have hch : ∀ y : ↥V, Nonempty (extended_presentation_data P H u r y) := fun y =>
    extended_presentation_exists hS eval_homogeneous_scaling_integral_nullstellensatz k Y V indexed_family_pullback_along_sigma analytic_shift_preservation G P H u r hu y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥V => ((((hch y).some.nonvanishing_set) : V.Opens) : Set ↥V))
    (fun y => ((hch y).some.nonvanishing_set).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hch x).some.mem_domain⟩)
  have hfin : Fintype { y : ↥V // y ∈ t } := FinsetCoe.fintype t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : { y : ↥V // y ∈ t }, ((hch i.1).some).threshold ≤ N :=
    ⟨Finset.univ.sup fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold,
      fun i => Finset.le_sup
        (f := fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold) (Finset.mem_univ i)⟩
  refine smooth_covering_lift eval_homogeneous_scaling_integral_nullstellensatz k h_regular_embedding_2 Y V indexed_family_pullback_along_sigma analytic_shift_preservation G P H Q u r hu
    { y : ↥V // y ∈ t } (fun i => i.1) (fun i => (hch i.1).some) N hN ?_
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

end ideal_sheaf_smooth_resolution

end
