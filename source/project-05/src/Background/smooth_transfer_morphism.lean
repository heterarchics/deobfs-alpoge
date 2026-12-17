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

def tower_morphism_at_level (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) (t : ℕ) :
    (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term t ⟶ Spec (CommRingCat.of k) :=
  (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).tower_step_composite_map_to_base t

theorem tower_morphism_unfold (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) (t : ℕ) :
    tower_morphism_at_level k Y indexed_family_pullback_along_sigma D A t = (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).tower_step_composite_map_to_base t :=
  rfl

theorem cover_set_subset {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (t : ℕ)
    {C : Set ↥(S.tower_subscheme t)} (hC : C ∈ S.good_irreducible_components_nash_blowing_up_tower t) :
    C ⊆ S.union_of_family t := by
  rw [nash_blowing_up_data.union_of_family_eq]
  exact Set.subset_sUnion_of_mem hC

theorem closed_immersion_iso_from_same_kernel {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, map_seq_eq_g⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, h_phi_exists⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, h_phi_exists, map_seq_eq_g, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, map_seq_eq_g, h_phi_exists, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, map_seq_eq_g⟩

theorem kernel_comap_pullback_open_immersion_smooth_transfer {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := ideal_sheaf_smooth_resolution.quasi_compact_pullback_desc H
  exact ideal_sheaf_smooth_resolution.pullback_ker_comap_eq H

private theorem smooth_descends_under_iso {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem smooth_transfer_across_iso {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine smooth_descends_under_iso e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem kernel_radical_trivial_for_reduced {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem ideal_property {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : ideal_sheaf_smooth_resolution.tower_resolution_data p I E) (hI : ideal_sheaf_smooth_resolution.gen_generic_preservation I) :
    ∀ i : ℕ, i ≤ s.toblowup_sequence.length → ideal_sheaf_smooth_resolution.gen_generic_preservation (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.toblowup_sequence.isoZero.hom := by
      rw [s.derivation_closed_ideal_is_zero, ideal_sheaf_smooth_resolution.blowup_sequence.tower_iso_zero_at_zero]
    rw [h0]
    exact ideal_sheaf_smooth_resolution.ideal_sheaf_property_preserved_under_iso s.toblowup_sequence.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.toblowup_sequence.length := hi
    have pred_trace : (s.toblowup_sequence.center i).comap (s.toblowup_sequence.blowup_sequence_step i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.toblowup_sequence.blowup_sequence_step i) := by
      have h2 := s.tower_index_bound i hi'
      rw [ideal_sheaf_smooth_resolution.ideal_sheaf_data_comap_eq] at h2
      rw [pow_one]
      exact h2
    exact ideal_sheaf_smooth_resolution.ideal_property_under_comap_power ideal_sheaf_smooth_resolution.generic_freeness_condition_holds
      (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i)
      (s.toblowup_sequence.cosimplicial_object_succ_center_commutative i hi') 1 (s.ideal i) (s.ideal (i + 1)) pred_trace
      (ih (Nat.le_of_succ_le hi))

theorem generic_point_support_contradiction {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (h_analytic_at_6 : ideal_sheaf_smooth_resolution.ideal_sheaf_relation W p I 1 Mem Z)
    (T : Set ↥W) (h_irred_component_closed : IsClosed T) (h_irred_component_2 : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (h_smooth_28 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, h_irred_component_closed⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (h_log_height_bound_11 : ∀ z ∈ T, ideal_sheaf_agree_at_point I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, h_irred_component_closed⟩ : TopologicalSpace.Closeds ↥W)) z)
    (existence_special_eigenvector : x ∈ (Z.support : Set ↥W)) : False := by
  have poly_eval_hypothesis := ideal_sheaf_smoothness_implies
    (h_analytic_at_6.ideal_sheaf_open_immersion_pullback (⊤ : W.Opens).ι)
  refine contradiction_from_local_smoothness_data valuation_axioms_applied_to_vanishing_ideal valuation_axioms_instance_for_vanishing_ideal p I Z 1 Mem
    ⟨T, ξ, x, h_irred_component_closed, h_irred_component_2, hξ, hx⟩ ⊤ ?_ poly_eval_hypothesis hp rfl ?_ hcomp hxi hdisj ?_ existence_special_eigenvector
  · simp
  · rw [vanishing_ideal_spec]
    exact h_smooth_28
  · intro z hz
    rw [vanishing_ideal_spec]
    exact h_log_height_bound_11 z hz

private theorem smooth_base_case {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.Smooth (S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0) := by
  have : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma := aeval_homogeneous_scaling_span_integrality_transcendence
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

private theorem smooth_inductive_step {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (i : ℕ) (hi' : i < S.edge_length)
    (ih' : AlgebraicGeometry.Smooth (S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i))
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ y : ↥(S.tower_subscheme (i + 1)),
      (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base y) ∉
        ((S.center_ideal_data i).support : Set ↥(S.step_three i))) :
    AlgebraicGeometry.Smooth (S.tower_subscheme_inclusion (i + 1) ≫ S.stage_map_to_spec_k (i + 1)) := by
  have := ih'
  have h_is_reduced : AlgebraicGeometry.IsReduced (S.tower_subscheme i) :=
    nash_blowing_up_data.reduced_at_each_stage S hN i (Nat.le_of_lt hi')
  have h_is_reduced_2 : AlgebraicGeometry.IsReduced (S.tower_subscheme (i + 1)) :=
    nash_blowing_up_data.reduced_at_each_stage S hN (i + 1) hi'
  set U : (S.step_three (i + 1)).Opens :=
    (TopologicalSpace.Opens.map (S.tower_map_nash_blowing_up_tower i).base).obj (S.complement_support_opens i) with support_in_u
  have h_mem_set_3 : (U : Set ↥(S.step_three (i + 1))) ⊆
      ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        ((S.complement_support_opens i : (S.step_three i).Opens) : Set ↥(S.step_three i)) := fun _ hx => hx
  have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.tower_map_nash_blowing_up_tower i) :=
    nash_blowing_up_data.open_immersion_from_preimage S i hi' U h_mem_set_3
  have range_eq_b : Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    exact (S.mem_complement_support_opens_iff i _).mpr (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat y)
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
        (S.mem_complement_support_opens_iff i _).mp (h_mem_set_3 h_mem_u)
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
  have h_smooth_29 : AlgebraicGeometry.Smooth
      ((S.tower_ideal_seq i).subschemeι ≫ S.stage_map_to_spec_k i) := by
    rw [← nash_blowing_up_data.subscheme_from_ideal_sheaf]
    exact ih'
  have h_t_n_sq_le_p := smooth_comap_open_immersion
    (U.ι ≫ S.tower_map_nash_blowing_up_tower i) (S.tower_ideal_seq i) (S.stage_map_to_spec_k i) h_smooth_29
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

private theorem vanishing_ideal_membership_open_immersion_smooth_transfer
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u})
    (h_tower_subscheme_prop : ∀ C₁ C₂ : Set ↥((D.extend_data_with_ambient A).tower_subscheme 0),
      C₁ ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) →
      C₂ ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.extend_data_with_ambient A).tower_subscheme s),
        (D.extend_data_with_ambient A).generic_point_condition_nash_blowing_up_tower s (((D.extend_data_with_ambient A).tower_subscheme_inclusion s).base y)) →
      t ≤ (D.extend_data_with_ambient A).edge_length →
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
    intro _ _ C hC h_is_closed_9 x hx
    classical
    have h_integrality_3 : TopologicalSpace.NoetherianSpace ↥((D.extend_data_with_ambient A).tower_subscheme 0) :=
      (D.extend_data_with_ambient A).stage_scheme_is_noetherian (stratified_cover_pieces_noetherian D A) 0
        (Nat.zero_le _)
    have h_next_component := (D.extend_data_with_ambient A).base_map_is_closed_embedding 0
    have h_closed_range : IsClosed (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base) := h_next_component.isClosed_range
    have h_ideal_vanishing := ideal_zero_is_vanishing_of_closed_range D A h_closed_range
    obtain ⟨submodule_bound_def, h_axiom_witness⟩ : ∃ B : Set ↥((D.extend_data_with_ambient A).step_three 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) \ {C}),
          ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have is_closed_proof : IsClosed submodule_bound_def := by
      rw [h_axiom_witness]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        h_next_component.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ submodule_bound_defᶜ := by
      intro hmem
      rw [h_axiom_witness] at hmem
      obtain ⟨C'', witness_pair_2, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, hz_witness, hz⟩ := hxim
      obtain ⟨w, h_cont_diff_4, hw⟩ := hx
      have hzw : z = w := h_next_component.injective (hz.trans hw.symm)
      rw [hzw] at hz_witness
      have kernel_nonzero : C'' ≠ C := fun h => witness_pair_2.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp (h_tower_subscheme_prop C'' C witness_pair_2.1 hC kernel_nonzero) hz_witness h_cont_diff_4
    have h_encard_union_bound : (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base) ∩ submodule_bound_defᶜ
        = (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C) ∩ submodule_bound_defᶜ := by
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
      · rintro ⟨⟨w, h_cont_diff_4, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [h_ideal_vanishing]
    exact vanishing_ideal_stalk_agreement _ _ ⟨submodule_bound_defᶜ, is_closed_proof.isOpen_compl⟩ _ hxU h_encard_union_bound
  | succ i ih =>
    intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hi C hC h_is_closed_9 x hx
    classical
    have hN := stratified_cover_pieces_noetherian D A
    have hi' : i < (D.extend_data_with_ambient A).edge_length := Nat.lt_of_succ_le hi
    have hilt : i < (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).length := hi'
    obtain ⟨η, h_sober_point⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', h_cover_10, eta_bound, _⟩ :=
      (D.extend_data_with_ambient A).irreducible_component_maps_outside_bad_locus hN i hi' C hC η h_sober_point
    have h_is_closed_image : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C') :=
      ((D.extend_data_with_ambient A).base_map_is_closed_embedding i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ h_cover_10)
    obtain ⟨y, h_c_exists, hxy⟩ := hx
    have h_closure_subset : (D.extend_data_with_ambient A).generic_point_condition_nash_blowing_up_tower (i + 1) x := by
      rw [← hxy]
      exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (i + 1) le_rfl y
    have hnot := (((D.extend_data_with_ambient A).membership_succ_iff i x).mp h_closure_subset).1
    have blowup_down : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base x ∈
        ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' :=
      nash_blowing_up_data.image_containment_under_transition (D.extend_data_with_ambient A) i C η h_sober_point
        C' eta_bound x ⟨y, h_c_exists, hxy⟩
    obtain ⟨V, hxV, prime_spec⟩ := (ideal_sheaf_agree_at_point_iff _ _ _).mp
      (ih (fun s hs => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' h_cover_10 h_is_closed_image _ blowup_down)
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
    have h_mem_set_3 : (U : Set ↥((D.extend_data_with_ambient A).step_three (i + 1))) ⊆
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
      exact h_mem_set_3 z.2
    have hxU : x ∈ U := by
      rw [submatrix_def]
      exact ⟨h_x_in_set, ((D.extend_data_with_ambient A).mem_complement_support_opens_iff i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
      nash_blowing_up_data.open_immersion_from_preimage (D.extend_data_with_ambient A) i hi' U h_mem_set_3
    have h_extra_43 : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).next_ideal_sheaf_data i).comap U.ι = ⊤ := by
      refine ideal_sheaf_smooth_resolution.ideal_sheaf_comap_disjoint_support_is_top _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(embed_ideal_data k Y indexed_family_pullback_along_sigma D A).next_ideal_eq_comap i] at hmem
      exact absurd (comap_support_image
        ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i) _ z hmem) (h_mem_set_3 hz)
    have left_kernel_of_one_minus_eps : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal (i + 1)).comap U.ι
        = ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap
            (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
      comap_restrict_product _ U _ _ _
        ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).tower_index_bound i hilt) h_extra_43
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

private theorem smooth_subscheme_composition
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u})
    (t : ℕ) (ht : t ≤ (D.extend_data_with_ambient A).edge_length)
    (h_smooth_6 : AlgebraicGeometry.Smooth
      ((D.extend_data_with_ambient A).tower_subscheme_inclusion t ≫ tower_morphism_at_level k Y indexed_family_pullback_along_sigma D A t))
    (C : Set ↥((D.extend_data_with_ambient A).tower_subscheme t))
    (hC : C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme t))
    (h_is_closed_9 : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion t).base '' C, h_is_closed_9⟩ :
            TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three t))).subschemeι ≫
        tower_morphism_at_level k Y indexed_family_pullback_along_sigma D A t) := by
  have := h_smooth_6
  have h_stage_map_eq : (D.extend_data_with_ambient A).stage_map_to_spec_k t = tower_morphism_at_level k Y indexed_family_pullback_along_sigma D A t := rfl
  have locally_finite_type_2 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.extend_data_with_ambient A).tower_subscheme_inclusion t ≫ tower_morphism_at_level k Y indexed_family_pullback_along_sigma D A t) := by
    have h1 := (D.extend_data_with_ambient A).locally_finite_type_nash_blowing_up_tower_3 t ht
    rw [ideal_sheaf_smooth_resolution.nash_blowing_up_data.unfold_nash_blowing_up_tower, h_stage_map_eq] at h1
    exact h1
  have hclopen : IsClopen C :=
    ideal_sheaf_smooth_resolution.irreducible_component_is_clopen_ideal_sheaf_smooth_resolution_3
      ((D.extend_data_with_ambient A).tower_subscheme_inclusion t ≫ tower_morphism_at_level k Y indexed_family_pullback_along_sigma D A t) C hC
  have hsub := ideal_sheaf_smooth_resolution.smooth_vanishing_subscheme
      ((D.extend_data_with_ambient A).tower_subscheme_inclusion t ≫ tower_morphism_at_level k Y indexed_family_pullback_along_sigma D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).tower_subscheme t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_subscheme_isReduced _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion t).base '' C, h_is_closed_9⟩ :
          TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_subscheme_isReduced _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.extend_data_with_ambient A).tower_subscheme t))).subschemeι ≫
          (D.extend_data_with_ambient A).tower_subscheme_inclusion t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion t).base '' C, h_is_closed_9⟩ :
              TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, ideal_sheaf_smooth_resolution.ideal_sheaf_support_range,
      ideal_sheaf_smooth_resolution.ideal_sheaf_support_range,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := ideal_sheaf_smooth_resolution.reduced_closed_immersion_unique_iso _ _ hrange
  exact smooth_transfer_across_iso e _ _ _ _ he hsub

private theorem point_avoids_support
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (t : ℕ) (ht : t < (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    (h_smooth_6 : AlgebraicGeometry.Smooth
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t ≫
        tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t))
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ s, s ≤ t →
      ∀ y : ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme s),
      (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).generic_point_condition_nash_blowing_up_tower s
        (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion s).base y))
    (h_tower_subscheme_prop : ∀ C₁ C₂ :
        Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme 0),
      C₁ ∈ irreducibleComponents
        ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (hC : C ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (hfr : C ∉ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).good_irreducible_components_nash_blowing_up_tower t)
    (z : ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t)) (hz : z ∈ C) :
    ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base z ∉
      (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t).support :
        Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t)) := by
  classical
  intro hmem
  have h_next_component := (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).base_map_is_closed_embedding t
  have h_is_closed_9 : IsClosed
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C) :=
    h_next_component.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have h_log_height_bound_11 := vanishing_ideal_membership_open_immersion_smooth_transfer D (extract_resolution_object hres delta_bound_hypothesis) h_tower_subscheme_prop t nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    (le_of_lt ht) C hC h_is_closed_9
  have smooth_subscheme_comp := smooth_subscheme_composition D
    (extract_resolution_object hres delta_bound_hypothesis) t (le_of_lt ht) h_smooth_6 C hC h_is_closed_9
  have smooth_alg : AlgebraicGeometry.Smooth
      (tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) := by
    rw [tower_morphism_unfold]
    exact tower_resolution_data.tower_morphism_smooth
      (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)) t (le_of_lt ht)
  have hspec := (borel_x.lower_map_retraction_pair (build_resolution_data hres) hB
      (scheme_dim D.ambient_affine_space)).cert
      (make_triple_mult_one k D.ambient_affine_space D.ambient_structure_morphism (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (make_triple_mult_one_noetherian k D.ambient_affine_space D.ambient_structure_morphism
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.gen_preservation_2 [] D.tale_covering_cond)
      (le_of_eq (make_triple_mult_one_dim_eq k D.ambient_affine_space D.ambient_structure_morphism
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have h_analytic_at_6 : ideal_sheaf_smooth_resolution.ideal_sheaf_relation
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t)
      (tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t)
      ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t) 1
      (⋃ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary t,
        (E.support :
          Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t)))
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t) := hspec
  have hgen : IsGenericPoint
      (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base η)
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C) :=
    ideal_sheaf_smooth_resolution.isClosedEmbedding_generic_point_image h_next_component hη
  have hirr : IsIrreducible
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C) :=
    hC.1.image _ h_next_component.continuous.continuousOn
  have h_main_claim_2 :
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C) ⊆
      ((((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t).support) :
        Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t)) := by
    refine support_contains_valuation_set valuation_axioms_applied_to_vanishing_ideal _ _ _ h_is_closed_9 ?_
    intro x hx
    rw [vanishing_ideal_spec]
    exact h_log_height_bound_11 x hx
  have hnz : ideal_sheaf_smooth_resolution.gen_generic_preservation
      ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t) :=
    ideal_property (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis))
      D.gen_preservation_2 t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t),
      ¬ E ⊆ (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C) := by
    intro E hE h_intro_88
    exact (ideal_sheaf_smooth_resolution.ideal_sheaf_avoids_irreducible_components_iff _).1 hnz E hE (h_intro_88.trans h_main_claim_2)
  have hxi : ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base η ∉
      ((((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t).support) :
        Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).step_three t)) :=
    (D.extend_data_with_ambient
      (extract_resolution_object hres delta_bound_hypothesis)).generic_point_image_outside_support t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C)
      (⋃ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary t,
        (E.support :
          Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, h_cont_diff_4, rfl⟩ ha
    obtain ⟨E, hE, h_root_set⟩ := Set.mem_iUnion₂.mp ha
    exact boundary_support_avoids_open_set_explicit D (extract_resolution_object hres delta_bound_hypothesis) t
      (le_of_lt ht) E hE _ h_root_set (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat t le_rfl w)
  exact generic_point_support_contradiction
    (tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) t) smooth_alg
    ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal t)
    ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).center_ideal_data t)
    (⋃ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary t,
      (E.support :
        Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t)))
    h_analytic_at_6
    (⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base '' C) h_is_closed_9 hirr
    (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base η)
    (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base z)
    hgen ⟨z, hz, rfl⟩ smooth_subscheme_comp hcomp hxi hdisj h_log_height_bound_11 hmem

theorem tower_pointwise_condition
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    (y : ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t)) :
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).generic_point_condition_nash_blowing_up_tower t
      (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base y) := by
  classical
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have hN := stratified_cover_pieces_noetherian D (extract_resolution_object hres delta_bound_hypothesis)
  have char_coeff_nonneg : AlgebraicGeometry.Smooth
      ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion 0 ≫
        (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).stage_map_to_spec_k 0) :=
    smooth_base_case (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)) aeval_homogeneous_scaling_span_integrality_transcendence
  have h_tower_subscheme_prop : ∀ C₁ C₂ :
        Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme 0),
      C₁ ∈ irreducibleComponents
        ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ kernel_nonzero
    exact ideal_sheaf_smooth_resolution.smooth_implies_disjoint_components_proof k _ _ char_coeff_nonneg C₁ h₁ C₂ h₂ kernel_nonzero
  have main : ∀ s : ℕ, s ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length →
      AlgebraicGeometry.Smooth
        ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion s ≫
          (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).stage_map_to_spec_k s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme r),
        (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).generic_point_condition_nash_blowing_up_tower r
          (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨char_coeff_nonneg, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).base_point_in_set_zero _
    | succ i ih =>
      intro hi
      have hi' : i < (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length :=
        Nat.lt_of_succ_le hi
      obtain ⟨h_ih_result_2, h_inductive_result_3⟩ := ih (Nat.le_of_succ_le hi)
      have h_smooth_27 : AlgebraicGeometry.Smooth
          ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion i ≫
            tower_morphism_at_level k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis) i) := h_ih_result_2
      have h_eval_lift_zero : ∀ w :
          ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme (i + 1)),
          (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).generic_point_condition_nash_blowing_up_tower (i + 1)
            (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion (i + 1)).base w) := by
        intro w
        have solution_bundle_eq : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober solution_bundle_eq.1 (isClosed_of_mem_irreducibleComponents _ solution_bundle_eq)
        obtain ⟨C', h_cover_10, eta_bound, hfr⟩ :=
          (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).irreducible_component_maps_outside_bad_locus hN i hi'
            (irreducibleComponent w) solution_bundle_eq η₁ hη₁
        have hcont : Continuous
            ⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift i).base :=
          ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift i).base.hom.continuous
        have h_closure_2 : closure ({η₁} :
            Set ↥((D.extend_data_with_ambient
              (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme (i + 1))) ⊆
            ⇑((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift i).base ⁻¹'
              closure ({((D.extend_data_with_ambient
                  (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift i).base η₁} :
                Set ↥((D.extend_data_with_ambient
                  (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v boolean_component_weight
          have hv' : v = η₁ := boolean_component_weight
          subst hv'
          exact subset_closure rfl
        have h_cont_diff_4 : w ∈ closure ({η₁} :
            Set ↥((D.extend_data_with_ambient
              (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have hv_spec_in_c : ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift i).base w
            ∈ C' := by
          have hmm := h_closure_2 h_cont_diff_4
          rw [Set.mem_preimage, eta_bound] at hmm
          exact hmm
        have v_le_bound_expr : ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion i).base
            (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift i).base w)
            = ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_map_nash_blowing_up_tower i).base
                (((D.extend_data_with_ambient
                  (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion (i + 1)).base w) := by
          have h : (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift i) ≫
              ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion i)).base w
              = (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion (i + 1)) ≫
                ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_map_nash_blowing_up_tower i)).base w := by
            rw [(D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).subscheme_lift_commutes i]
          simpa using h
        refine ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).membership_succ_iff i _).mpr
          ⟨?_, ?_⟩
        · rw [← v_le_bound_expr]
          exact point_avoids_support hres hB delta_bound_hypothesis D i hi'
            h_smooth_27 h_inductive_result_3 h_tower_subscheme_prop C' h_cover_10 hfr _ hv_spec_in_c
        · rw [← v_le_bound_expr]
          exact h_inductive_result_3 i le_rfl _
      refine ⟨smooth_inductive_step (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)) hN i hi'
        h_ih_result_2 ?_, ?_⟩
      · intro w
        exact (((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).membership_succ_iff i _).mp
          (h_eval_lift_zero w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | independent_on_Z
        · exact h_inductive_result_3 r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr independent_on_Z
          exact h_eval_lift_zero w
  exact (main t ht).2 t le_rfl y

theorem point_avoids_boundary_support
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    (y : ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t))
    (E : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t).IdealSheafData)
    (hE : E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary t) :
    ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme_inclusion t).base y ∉
      (E.support :
        Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term t)) := by
  intro hx
  exact boundary_support_avoids_open_set_explicit D (extract_resolution_object hres delta_bound_hypothesis) t ht E hE _ hx
    (tower_pointwise_condition hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht y)

end open_immersion_smooth_transfer

end ideal_sheaf_smooth_resolution

end
