import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.scheme_closed_subset_maps
import Background.smooth_base_change_finite_type
import Background.ideal_sheaf_pullback
import Background.irreducible_component_topology
import Background.ideal_sheaf_localization
import Background.irreducible_topology_properties
import Background.smooth_transfer_morphism
import Background.nash_blowing_up_generic
import Background.stratification_admissibility
import Background.valuation_smooth_support
import Background.ideal_sheaf_valuation
import Background.smooth_ideal_transfer
import Background.radical_ideal_quotient_reduced
import Background.vanishing_ideal_sheaf
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions_2
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.divisor_cover_construction
import Background.torsion_data_construction
import Background.ideal_sheaf_construction
import Background.generic_freeness_sheaf
import Background.single_step_resolution
import Background.scheme_tower_morphism
import Background.scheme_dim_torsion_data
import Background.smooth_disjoint_components
import Background.center_subscheme_telescope
import Background.ideal_sheaf_support_6
import Background.noetherian_scheme_filtration
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace open_immersion_smooth_transfer

private theorem smooth_stratification_composition
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) :
    ∀ i, i ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length →
      AlgebraicGeometry.Smooth
        ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion i ≫
          (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).stage_map_to_spec_k i) := by
  have : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma := aeval_homogeneous_scaling_span_integrality_transcendence
  have hN := stratified_cover_pieces_noetherian D (extract_resolution_object hres delta_bound_hypothesis)
  intro i
  induction i with
  | zero =>
      intro _
      set S := D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis) with h_stab_conj
      have existence_of_differentiable_determinant_function : AlgebraicGeometry.Scheme.Hom.ker (S.tower_subscheme_inclusion 0)
          = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.chain_from_embedding.isoZero.inv) := by
        rw [nash_blowing_up_data.subscheme_from_ideal_sheaf, Scheme.IdealSheafData.ker_subschemeι,
          nash_blowing_up_data.tower_ideal_seq_zero]
      obtain ⟨e, he⟩ :=
        closed_immersion_iso_from_same_kernel (S.tower_subscheme_inclusion 0) (S.emb ≫ S.chain_from_embedding.isoZero.inv) existence_of_differentiable_determinant_function
      have forall_index_leq : S.chain_from_embedding.isoZero.inv ≫ S.stage_map_to_spec_k 0 = S.ambient_structure_morphism := by
        rw [nash_blowing_up_data.stage_map_to_spec_k_simp, ideal_sheaf_smooth_resolution.blowup_sequence.tower_iso_zero_at_zero,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have key : e.hom ≫ indexed_family_pullback_along_sigma = S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0 := by
        rw [← he]
        simp only [Category.assoc]
        rw [forall_index_leq, S.emb_comp]
      rw [← key]
      infer_instance
  | succ i ih =>
      intro hi
      set S := D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis) with h_stab_conj
      have hi' : i < S.edge_length := hi
      have ih' := ih (Nat.le_of_succ_le hi)
      have h_is_reduced : AlgebraicGeometry.IsReduced (S.tower_subscheme i) :=
        nash_blowing_up_data.reduced_at_each_stage S hN i (Nat.le_of_lt hi')
      have h_is_reduced_2 : AlgebraicGeometry.IsReduced (S.tower_subscheme (i + 1)) :=
        nash_blowing_up_data.reduced_at_each_stage S hN (i + 1) hi
      set U : (S.step_three (i + 1)).Opens :=
        (TopologicalSpace.Opens.map (S.tower_map_nash_blowing_up_tower i).base).obj (S.complement_support_opens i) with support_in_u
      have h_mem_set_5 : (U : Set ↥(S.step_three (i + 1))) ⊆
          ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
            ((S.complement_support_opens i : (S.step_three i).Opens) : Set ↥(S.step_three i)) := fun _ hx => hx
      have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.tower_map_nash_blowing_up_tower i) :=
        nash_blowing_up_data.open_immersion_from_preimage S i hi' U h_mem_set_5
      have range_eq_b : Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro z ⟨y, rfl⟩
        exact (S.mem_complement_support_opens_iff i _).mpr
          ((S.membership_succ_iff i _).mp (tower_pointwise_condition hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence (i + 1) hi y)).1
      set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.tower_subscheme_inclusion (i + 1)) range_eq_b with lift_def_proof
      have hj : j ≫ U.ι = S.tower_subscheme_inclusion (i + 1) :=
        AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
      have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
        rw [hj]; infer_instance
      have : AlgebraicGeometry.IsClosedImmersion j :=
        AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
      have hbase : ∀ y : ↥(S.tower_subscheme (i + 1)),
          U.ι.base (j.base y) = (S.tower_subscheme_inclusion (i + 1)).base y := by
        intro y
        rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
      have h_tower_prop : ∀ y : ↥(S.tower_subscheme (i + 1)),
          (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base y)
            = (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base y) := by
        intro y
        have h : (S.subscheme_lift i ≫ S.tower_subscheme_inclusion i).base y
            = (S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i).base y := by
          rw [S.subscheme_lift_commutes i]
        exact h.symm
      set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.tower_map_nash_blowing_up_tower i).base ⁻¹'
          (((S.tower_ideal_seq i).support : TopologicalSpace.Closeds ↥(S.step_three i)) :
            Set ↥(S.step_three i)) with hpre
      have h_is_closed_2 : IsClosed pre := by
        rw [hpre]
        exact (S.tower_ideal_seq i).support.2.preimage
          (U.ι ≫ S.tower_map_nash_blowing_up_tower i).base.hom.continuous
      have tower_ideal_eq_ker : S.tower_ideal_seq i = AlgebraicGeometry.Scheme.Hom.ker (S.tower_subscheme_inclusion i) := by
        rw [nash_blowing_up_data.subscheme_from_ideal_sheaf, Scheme.IdealSheafData.ker_subschemeι]
      have h1 : Scheme.IdealSheafData.vanishingIdeal
          ((S.tower_ideal_seq i).support) = S.tower_ideal_seq i := by
        rw [Scheme.IdealSheafData.vanishingIdeal_support, tower_ideal_eq_ker]
        exact kernel_radical_trivial_for_reduced (S.tower_subscheme_inclusion i)
      have comap_tower_ideal : (S.tower_ideal_seq i).comap (U.ι ≫ S.tower_map_nash_blowing_up_tower i)
          = Scheme.IdealSheafData.vanishingIdeal
              (⟨pre, h_is_closed_2⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
        calc (S.tower_ideal_seq i).comap (U.ι ≫ S.tower_map_nash_blowing_up_tower i)
            = (Scheme.IdealSheafData.vanishingIdeal
                ((S.tower_ideal_seq i).support)).comap (U.ι ≫ S.tower_map_nash_blowing_up_tower i) := by rw [h1]
          _ = Scheme.IdealSheafData.vanishingIdeal
                (⟨pre, h_is_closed_2⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
              vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution (U.ι ≫ S.tower_map_nash_blowing_up_tower i) _ _ rfl
      have range_eq_pre : Set.range ⇑j.base = pre := by
        rw [hpre]
        ext z
        simp only [Set.mem_range, Set.mem_preimage]
        constructor
        · rintro ⟨y, rfl⟩
          rw [show (U.ι ≫ S.tower_map_nash_blowing_up_tower i).base (j.base y)
              = (S.tower_map_nash_blowing_up_tower i).base (U.ι.base (j.base y)) from rfl, hbase y, h_tower_prop y,
            ← Scheme.IdealSheafData.range_subschemeι (S.tower_ideal_seq i)]
          exact ⟨(S.subscheme_lift i).base y, rfl⟩
        · intro hz
          have h_mem_u : U.ι.base z ∈ ((U : (S.step_three (i + 1)).Opens) :
              Set ↥(S.step_three (i + 1))) := by
            rw [← Scheme.Opens.range_ι U]
            exact ⟨z, rfl⟩
          have hnc : (S.tower_map_nash_blowing_up_tower i).base (U.ι.base z) ∉
              (((S.center_ideal_data i).support : TopologicalSpace.Closeds ↥(S.step_three i)) :
                Set ↥(S.step_three i)) :=
            (S.mem_complement_support_opens_iff i _).mp (h_mem_set_5 h_mem_u)
          have opaque_X_property_from_group_data : (S.tower_map_nash_blowing_up_tower i).base (U.ι.base z) ∈
              (((S.tower_ideal_seq i).support : TopologicalSpace.Closeds ↥(S.step_three i)) :
                Set ↥(S.step_three i)) := hz
          have h_r_le_r_prime : Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base
              = closure (⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
                  ((((S.tower_ideal_seq i).support : TopologicalSpace.Closeds ↥(S.step_three i)) :
                      Set ↥(S.step_three i)) \
                    (((S.center_ideal_data i).support : TopologicalSpace.Closeds ↥(S.step_three i)) :
                      Set ↥(S.step_three i)))) :=
            nash_blowing_up_data.next_stage_base_range_characterization S hN i hi'
          have hx : U.ι.base z ∈ Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base := by
            rw [h_r_le_r_prime]
            exact subset_closure ⟨opaque_X_property_from_group_data, hnc⟩
          obtain ⟨w, hw⟩ := hx
          refine ⟨w, ?_⟩
          apply U.ι.isOpenEmbedding.injective
          rw [hbase w, hw]
      have h_range_vanishing : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_is_closed_2⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
            = pre := by
        rw [ideal_sheaf_smooth_resolution.ideal_sheaf_support_range,
          AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
        rfl
      have : AlgebraicGeometry.IsReduced
          (Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, h_is_closed_2⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
        AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_subscheme_isReduced _ _
      obtain ⟨e, he⟩ := ideal_sheaf_smooth_resolution.reduced_closed_immersion_unique_iso j
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_is_closed_2⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
        (range_eq_pre.trans h_range_vanishing.symm)
      have h_smooth_30 : AlgebraicGeometry.Smooth
          ((S.tower_ideal_seq i).subschemeι ≫ S.stage_map_to_spec_k i) := by
        rw [← nash_blowing_up_data.subscheme_from_ideal_sheaf]
        exact ih'
      have h_t_n_sq_le_p := smooth_comap_open_immersion
        (U.ι ≫ S.tower_map_nash_blowing_up_tower i) (S.tower_ideal_seq i) (S.stage_map_to_spec_k i) h_smooth_30
      rw [comap_tower_ideal] at h_t_n_sq_le_p
      have h_pos_zero_two : S.tower_map_nash_blowing_up_tower i ≫ S.stage_map_to_spec_k i = S.stage_map_to_spec_k (i + 1) := by
        rw [nash_blowing_up_data.stage_map_to_spec_k_simp, nash_blowing_up_data.stage_map_to_spec_k_simp, ← Category.assoc,
          ← ideal_sheaf_smooth_resolution.blowup_sequence.cosimplicial_object_succ_zeroth_map]
      have hgoal : S.tower_subscheme_inclusion (i + 1) ≫ S.stage_map_to_spec_k (i + 1)
          = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
              (⟨pre, h_is_closed_2⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
              ≫ ((U.ι ≫ S.tower_map_nash_blowing_up_tower i) ≫ S.stage_map_to_spec_k i)) := by
        rw [← hj, ← h_pos_zero_two, ← he]
        simp only [Category.assoc]
      rw [hgoal]
      have := h_t_n_sq_le_p
      infer_instance

theorem smooth_stratification_step_composition
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length) :
    AlgebraicGeometry.Smooth
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t ≫
        tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) := by
  have hP : (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).stage_map_to_spec_k t
      = tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t := rfl
  rw [← hP]
  exact smooth_stratification_composition hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht

theorem irreducible_components_disjoint
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    {C₁ C₂ : Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t)}
    (h₁ : C₁ ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (kernel_nonzero : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  ideal_sheaf_smooth_resolution.smooth_implies_disjoint_components_proof k _ _
    (smooth_stratification_step_composition hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht) C₁ h₁ C₂ h₂ kernel_nonzero

theorem irreducible_components_clopen
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    {C : Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t)}
    (hC : C ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t)) :
    IsClopen C := by
  have h_integrality_6 : TopologicalSpace.NoetherianSpace
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t) :=
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).stage_scheme_is_noetherian
      (stratified_cover_pieces_noetherian D (extract_resolution_object hres delta_bound_hypothesis)) t ht
  have hsep : ∀ C₁ ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t),
      ∀ C₂ ∈ irreducibleComponents
        ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t),
      (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hx
    by_contra kernel_nonzero
    obtain ⟨x, hx₁, hx₂⟩ := hx
    exact Set.disjoint_left.mp
      (irreducible_components_disjoint hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht h₁ h₂ kernel_nonzero) hx₁ hx₂
  have hopen : IsOpen (⋃₀ ({C} :
      Set (Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t)))) :=
    ideal_sheaf_smooth_resolution.union_of_irreducible_components_open hsep (by
      intro C' hC'
      obtain rfl : C' = C := Set.mem_singleton_iff.mp hC'
      exact hC)
  rw [Set.sUnion_singleton] at hopen
  exact ⟨isClosed_of_mem_irreducibleComponents _ hC, hopen⟩

theorem smooth_vanishing_subscheme_composition
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    (C : Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (hC : C ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (h_is_closed_9 : IsClosed
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C, h_is_closed_9⟩ :
            TopologicalSpace.Closeds
              ↥((D.extend_data_with_ambient
                (extract_resolution_object hres delta_bound_hypothesis)).step_three t))).subschemeι ≫
        tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) := by
  have hclopen : IsClopen C :=
    irreducible_components_clopen hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht hC
  have h_smooth_6 : AlgebraicGeometry.Smooth
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t ≫
        tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) :=
    smooth_stratification_step_composition hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht
  have h_stage_map_eq : (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).stage_map_to_spec_k t
      = tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t := rfl
  have locally_finite_type_2 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t ≫
        tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) := by
    have h1 :=
      (D.extend_data_with_ambient
        (extract_resolution_object hres delta_bound_hypothesis)).locally_finite_type_nash_blowing_up_tower_3 t ht
    rw [ideal_sheaf_smooth_resolution.nash_blowing_up_data.unfold_nash_blowing_up_tower, h_stage_map_eq] at h1
    exact h1
  have hsub := ideal_sheaf_smooth_resolution.smooth_vanishing_subscheme
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t ≫
        tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds
            ↥((D.extend_data_with_ambient
              (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_subscheme_isReduced _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C, h_is_closed_9⟩ :
          TopologicalSpace.Closeds
            ↥((D.extend_data_with_ambient
              (extract_resolution_object hres delta_bound_hypothesis)).step_three t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_subscheme_isReduced _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.extend_data_with_ambient
                  (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))).subschemeι ≫
          (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
                C, h_is_closed_9⟩ :
              TopologicalSpace.Closeds
                ↥((D.extend_data_with_ambient
                  (extract_resolution_object hres delta_bound_hypothesis)).step_three t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, ideal_sheaf_smooth_resolution.ideal_sheaf_support_range,
      ideal_sheaf_smooth_resolution.ideal_sheaf_support_range,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := ideal_sheaf_smooth_resolution.reduced_closed_immersion_unique_iso _ _ hrange
  exact smooth_transfer_across_iso e _ _ _ _ he hsub

private theorem vanishing_ideal_membership_under_disjoint_components
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u})
    (edge_length_bound_2 : ∀ (s : ℕ), s ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ y : ↥((D.extend_data_with_ambient A).tower_subscheme s),
        (D.extend_data_with_ambient A).nonarchimedean_log_bound s (((D.extend_data_with_ambient A).tower_subscheme_inclusion s).base y))
    (edge_length_bound_3 : ∀ (s : ℕ), s ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ C₁ C₂ : Set ↥((D.extend_data_with_ambient A).tower_subscheme s),
        C₁ ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme s) →
        C₂ ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme s) →
        C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ), t ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ C : Set ↥((D.extend_data_with_ambient A).tower_subscheme t),
        C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme t) →
        ∀ h_is_closed_9 : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion t).base '' C),
        ∀ x : ↥((D.extend_data_with_ambient A).step_three t),
          x ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion t).base '' C →
          ideal_sheaf_agree_at_point ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion t).base '' C, h_is_closed_9⟩ :
                TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ C hC h_is_closed_9 x hx
    classical
    have h_integrality_6 : TopologicalSpace.NoetherianSpace ↥((D.extend_data_with_ambient A).tower_subscheme 0) :=
      (D.extend_data_with_ambient A).stage_scheme_is_noetherian (stratified_cover_pieces_noetherian D A) 0
        (Nat.zero_le _)
    have h_next_component := (D.extend_data_with_ambient A).base_map_is_closed_embedding 0
    have h_closed_range : IsClosed (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base) := h_next_component.isClosed_range
    have h_ideal_vanishing := ideal_zero_is_vanishing_of_closed_range D A h_closed_range
    obtain ⟨axiomatic_witness_structure, h_axiom_witness⟩ : ∃ B : Set ↥((D.extend_data_with_ambient A).step_three 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) \ {C}),
          ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have is_closed_proof : IsClosed axiomatic_witness_structure := by
      rw [h_axiom_witness]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        h_next_component.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ axiomatic_witness_structureᶜ := by
      intro hmem
      rw [h_axiom_witness] at hmem
      obtain ⟨C'', witness_pair, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, hz_witness, hz⟩ := hxim
      obtain ⟨w, h_cont_diff_11, hw⟩ := hx
      have hzw : z = w := h_next_component.injective (hz.trans hw.symm)
      rw [hzw] at hz_witness
      have kernel_nonzero : C'' ≠ C := fun h => witness_pair.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp
        (edge_length_bound_3 0 (Nat.zero_le _) C'' C witness_pair.1 hC kernel_nonzero) hz_witness h_cont_diff_11
    have h_encard_union_bound : (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base) ∩ axiomatic_witness_structureᶜ
        = (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C) ∩ axiomatic_witness_structureᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [h_axiom_witness]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, h_cont_diff_11, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [h_ideal_vanishing]
    exact vanishing_ideal_stalk_agreement _ _ ⟨axiomatic_witness_structureᶜ, is_closed_proof.isOpen_compl⟩ _ hxU h_encard_union_bound
  | succ i ih =>
    intro hi C hC h_is_closed_9 x hx
    classical
    have hN := stratified_cover_pieces_noetherian D A
    have hi' : i < (D.extend_data_with_ambient A).edge_length := Nat.lt_of_succ_le hi
    have hilt : i < (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).length := hi'
    obtain ⟨η, h_sober_point⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', h_cover_27, eta_bound, _⟩ :=
      (D.extend_data_with_ambient A).irreducible_component_maps_outside_bad_locus hN i hi' C hC η h_sober_point
    have h_is_closed_image : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C') :=
      ((D.extend_data_with_ambient A).base_map_is_closed_embedding i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ h_cover_27)
    obtain ⟨y, h_c_exists_3, hxy⟩ := hx
    have h_closure_subset : (D.extend_data_with_ambient A).nonarchimedean_log_bound (i + 1) x := by
      rw [← hxy]
      exact edge_length_bound_2 (i + 1) hi y
    have hnot := (((D.extend_data_with_ambient A).membership_succ_iff i x).mp h_closure_subset).1
    have blowup_down : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base x ∈
        ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' :=
      nash_blowing_up_data.image_containment_under_transition (D.extend_data_with_ambient A) i C η h_sober_point
        C' eta_bound x ⟨y, h_c_exists_3, hxy⟩
    obtain ⟨V, hxV, prime_spec⟩ := (ideal_sheaf_agree_at_point_iff _ _ _).mp
      (ih (Nat.le_of_succ_le hi) C' h_cover_27 h_is_closed_image _ blowup_down)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.extend_data_with_ambient A).step_three i).Opens, V' = V := ⟨V, rfl⟩
    have h_x_in_set : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base x ∈ V' := by
      rw [hV']; exact hxV
    have comap_ideal : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C', h_is_closed_image⟩ :
              TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three i))).comap V'.ι := by
      rw [hV']; exact prime_spec
    obtain ⟨U, submatrix_def⟩ : ∃ U : ((D.extend_data_with_ambient A).step_three (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base).obj
          (V' ⊓ (D.extend_data_with_ambient A).complement_support_opens i) := ⟨_, rfl⟩
    have h_mem_set_5 : (U : Set ↥((D.extend_data_with_ambient A).step_three (i + 1))) ⊆
        ⇑((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base ⁻¹'
          (((D.extend_data_with_ambient A).complement_support_opens i : ((D.extend_data_with_ambient A).step_three i).Opens) :
            Set ↥((D.extend_data_with_ambient A).step_three i)) := by
      rw [submatrix_def]
      intro z hz
      exact hz.2
    have param_in_u : ∀ z : ↥U, ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (U.ι.base z) ∉
        (((D.extend_data_with_ambient A).center_ideal_data i).support :
          Set ↥((D.extend_data_with_ambient A).step_three i)) := by
      intro z
      exact h_mem_set_5 z.2
    have hxU : x ∈ U := by
      rw [submatrix_def]
      exact ⟨h_x_in_set, ((D.extend_data_with_ambient A).mem_complement_support_opens_iff i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
      nash_blowing_up_data.open_immersion_from_preimage (D.extend_data_with_ambient A) i hi' U h_mem_set_5
    have h_extra_60 : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).next_ideal_sheaf_data i).comap U.ι = ⊤ := by
      refine ideal_sheaf_smooth_resolution.ideal_sheaf_comap_disjoint_support_is_top _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(embed_ideal_data k Y indexed_family_pullback_along_sigma D A).next_ideal_eq_comap i] at hmem
      exact absurd (comap_support_image
        ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i) _ z hmem) (h_mem_set_5 hz)
    have left_kernel_of_one_minus_eps : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal (i + 1)).comap U.ι
        = ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap
            (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
      comap_restrict_product _ U _ _ _
        ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).tower_index_bound i hilt) h_extra_60
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base).obj V' := by
      rw [submatrix_def]
      intro z hz
      exact hz.1
    have ideal_comap_pullback : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap
          (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C', h_is_closed_image⟩ :
              TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three i))).comap
            (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_on_smaller_open
        ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) V' U hle _ _ comap_ideal
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C', h_is_closed_image⟩ :
            TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three i))).comap
          (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i)
        = Scheme.IdealSheafData.vanishingIdeal
            (ideal_sheaf_smooth_resolution.comap_closed_subset U.ι
              (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base '' C, h_is_closed_9⟩ :
                TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three (i + 1)))) := by
      refine ideal_sheaf_smooth_resolution.vanishing_ideal_comap_preimage_closed
        (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base z
          = ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (U.ι.base z) := rfl
      have hiff := nash_blowing_up_data.membership_iff_away_from_support
        (D.extend_data_with_ambient A) hN i hi' C η h_sober_point C' eta_bound (U.ι.base z) (param_in_u z)
      constructor
      · intro hz
        have coordinate_satisfies_H : U.ι.base z ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base '' C := hz
        have hz2 : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (U.ι.base z)
            ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := hiff.mpr coordinate_satisfies_H
        have hz3 : (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base z
            ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have coordinate_satisfies_H : (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base z
            ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := hz
        have hz2 : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (U.ι.base z)
            ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := by
          rw [← hcb]; exact coordinate_satisfies_H
        exact hiff.mp hz2
    refine (ideal_sheaf_agree_at_point_iff _ _ _).mpr ⟨U, hxU, ?_⟩
    exact left_kernel_of_one_minus_eps.trans (ideal_comap_pullback.trans (hLHS.trans
      (ideal_sheaf_smooth_resolution.vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution U.ι
        (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base '' C, h_is_closed_9⟩ :
          TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three (i + 1)))).symm))

theorem vanishing_ideal_membership_smooth_case
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    (C : Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (hC : C ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (h_is_closed_9 : IsClosed
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C))
    (x : ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t))
    (hx : x ∈ ⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C) :
    ideal_sheaf_agree_at_point ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t)
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C, h_is_closed_9⟩ :
          TopologicalSpace.Closeds
            ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t))) x :=
  vanishing_ideal_membership_under_disjoint_components D (extract_resolution_object hres delta_bound_hypothesis)
    (fun s hs y => tower_pointwise_condition hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence s hs y)
    (fun s hs h_kernel_nonzero_2 h_extra_3 h₁ h₂ kernel_nonzero =>
      irreducible_components_disjoint hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence s hs h₁ h₂ kernel_nonzero)
    t ht C hC h_is_closed_9 x hx

theorem support_implies_stratum_membership
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t < (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    (y : ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (hy : ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base y ∈
      ((((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t).support) :
        Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t))) :
    y ∈ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).union_of_family t := by
  classical
  have hqc : AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma := inferInstance
  refine cover_set_subset
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)) t ?_ mem_irreducibleComponent
  rw [nash_blowing_up_data.good_irreducible_components_iff_nash_blowing_up_tower]
  refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
  by_contra hsub
  have h_image_in_r : irreducibleComponent y ∈
      irreducibleComponents
        ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t) :=
    irreducibleComponent_mem_irreducibleComponents y
  have h_not_in_component : irreducibleComponent y ∉
      (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).good_irreducible_components_nash_blowing_up_tower t := by
    intro hmem
    exact hsub
      (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).good_irreducible_components_iff_nash_blowing_up_tower t
        (irreducibleComponent y)).1 hmem).2
  have h_is_closed_9 : IsClosed (irreducibleComponent y) :=
    isClosed_of_mem_irreducibleComponents _ h_image_in_r
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober h_image_in_r.1 h_is_closed_9
  have h_next_component : Topology.IsClosedEmbedding
      ⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base :=
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).base_map_is_closed_embedding t
  have is_closed_image : IsClosed (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
      irreducibleComponent y) := h_next_component.isClosedMap _ h_is_closed_9
  have is_irreducible : IsIrreducible
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
        irreducibleComponent y) := h_image_in_r.1.image _ h_next_component.continuous.continuousOn
  have hgim : IsGenericPoint
      (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ξ)
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
        irreducibleComponent y) :=
    ideal_sheaf_smooth_resolution.isClosedEmbedding_generic_point_image h_next_component hξ
  have hxi : ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ξ ∉
      ((((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t).support) :
        Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t)) :=
    (D.extend_data_with_ambient
      (extract_resolution_object hres delta_bound_hypothesis)).generic_point_image_outside_support t
      (irreducibleComponent y) h_image_in_r h_not_in_component ξ hξ
  have forall_property : ∀ x ∈
        (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
          irreducibleComponent y),
      ideal_sheaf_agree_at_point ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
              irreducibleComponent y, is_closed_image⟩ :
            TopologicalSpace.Closeds
              ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t))) x := by
    intro x hx
    exact vanishing_ideal_membership_smooth_case hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t (le_of_lt ht)
      (irreducibleComponent y) h_image_in_r is_closed_image x hx
  have h_image : (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
        irreducibleComponent y) ⊆
      ((((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t).support) :
        Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t)) := by
    refine support_contains_valuation_set valuation_axioms_applied_to_vanishing_ideal _ _ _ is_closed_image ?_
    intro x hx
    rw [vanishing_ideal_spec]
    exact forall_property x hx
  have hnz : ideal_sheaf_smooth_resolution.gen_generic_preservation
      ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t) :=
    ideal_property (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis))
      D.gen_preservation t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t),
      ¬ E ⊆ (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
        irreducibleComponent y) := by
    intro E hE h_intro_136
    exact (ideal_sheaf_smooth_resolution.ideal_sheaf_avoids_irreducible_components_iff _).1 hnz E hE (h_intro_136.trans h_image)
  have hdisj : Disjoint
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
        irreducibleComponent y)
      (⋃ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary t,
        (E.support :
          Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ha
    obtain ⟨E, hE, h_root_set⟩ := Set.mem_iUnion₂.mp ha
    exact point_avoids_boundary_support hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t (le_of_lt ht) z E hE h_root_set
  have hspec := (borel_2.lower_map_retraction_pair (build_resolution_data hres) hB
      (scheme_dim D.ambient_affine_space)).cert
      (make_triple_mult_one k D.ambient_affine_space D.ambient_structure_morphism (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (make_triple_mult_one_noetherian k D.ambient_affine_space D.ambient_structure_morphism
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.gen_preservation [] D.tale_covering_cond)
      (le_of_eq (make_triple_mult_one_dim_eq k D.ambient_affine_space D.ambient_structure_morphism
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have h_analytic_at_7 : ideal_sheaf_smooth_resolution.ideal_sheaf_relation
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t)
      (tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t)
      ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t) 1
      (⋃ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary t,
        (E.support :
          Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t)))
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t) := hspec
  have hp : AlgebraicGeometry.Smooth
      (tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) := by
    rw [tower_morphism_unfold]
    exact tower_resolution_data.tower_morphism_smooth
      (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)) t (le_of_lt ht)
  exact generic_point_support_contradiction
    (tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) hp
    ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t)
    ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t)
    (⋃ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary t,
      (E.support :
        Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t)))
    h_analytic_at_7
    (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ''
      irreducibleComponent y)
    is_closed_image is_irreducible
    (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base ξ)
    (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base y)
    hgim ⟨y, mem_irreducibleComponent, rfl⟩
    (smooth_vanishing_subscheme_composition hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t (le_of_lt ht)
      (irreducibleComponent y) h_image_in_r is_closed_image)
    hcomp hxi hdisj forall_property hy

end open_immersion_smooth_transfer

end ideal_sheaf_smooth_resolution

end
