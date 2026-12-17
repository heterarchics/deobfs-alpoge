import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_restriction_2
import Background.constant_rank_morphism
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.koszul_transition_maps
import Background.pullback_flat_equivalence
import Background.scheme_tower_limits
import Background.smooth_pullback_property
import Background.closed_immersion_pullback
import Background.smooth_closed_immersion
import Background.subscheme_ideal_comap
import Background.resolution_subscheme_smooth
import Background.blowup_resolution_smooth
import Background.atlas_chart_immersions
import Background.scheme_section_vanishing
import Background.closed_immersion_kernel
import Background.pullback_flat_smoothing
import Background.tower_morphism_fundamentals
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.comap_iso_ideal_sheaf
import Background.divisor_cover_construction
import Background.torsion_data_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

def smooth_base_change_property : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.stratum_inclusion = q → (T.pullback_structure Y q h).good_hypotheses

theorem smooth_base_change_property_holds : smooth_base_change_property.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact torsion_data.smooth_pullback_preserves_property T hV Y q h hq

private theorem bounded_invariant_coincidence (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : borel_2.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : scheme_dim X ≤ N) :
    (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next N).borel_condition (make_triple_mult_one k X p I E) = matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k X p I E :=
  matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lower_map_structure_at_dim (make_triple_mult_one k X p I E) h

private theorem chain_membership_witness {X : Scheme.{u}} (s : blowup_sequence X) :
    (scheme_tower.to_diagram s).to_sphereLike.filtration_isomorphic s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [scheme_tower.to_sphereLike_map, scheme_tower.shift_map_eq_original_map, Iso.refl_hom]
    exact (Category.id_comp (s.blowup_sequence_step i)).trans (Category.comp_id (s.blowup_sequence_step i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem closed_immersion_relation_transport {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {existence_of_special_jets : blowup_sequence S} {indexing_structure : blowup_sequence X}
    (hp : filtration_descends_along_closed_immersion f existence_of_special_jets indexing_structure) : filtration_descends_along_closed_immersion g existence_of_special_jets indexing_structure := by
  subst h
  exact hp

private theorem noetherian_chain_element_locally_noetherian {X : Scheme.{u}} (s : blowup_sequence X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.blowup_sequence_term i) := by
  have := filtration_term_noetherian s i hi
  infer_instance

private theorem closed_immersion_ker_property {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (h_complement_codiscrete : constant_rank_condition p τ c) :
    gen_generic_preservation (Scheme.Hom.ker τ) := by
  refine local_chart_implies_global_property p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_complement_codiscrete x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace adapted_cover_data

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem noetherian_of_locally_finite_type_construction [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_open_cover_data_2.divisor_total_space :=
  noetherian_of_locally_finite_type (C.proj ≫ p)

instance noetherian_instance_locally_finite_type [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_open_cover_data_2.divisor_total_space :=
  noetherian_of_locally_finite_type_construction C

theorem noetherian_subscheme_of_construction [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subscheme := by
  have := noetherian_of_locally_finite_type_construction C
  exact noetherian_of_locally_finite_type C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι

instance noetherian_subscheme_instance [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subscheme :=
  noetherian_subscheme_of_construction C

end adapted_cover_data

private def smooth_closed_immersion_compatibility (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : borel_2.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → constant_rank_condition p' j c →
    ∀ I : X.IdealSheafData, gen_generic_preservation I → gen_generic_preservation (pushforward_ideal j I) →
      filtration_descends_along_closed_immersion j (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k X p I []).toblowup_sequence
        (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k X' p' (pushforward_ideal j I) []).toblowup_sequence

private theorem smooth_closed_immersion_compat_all_c (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : borel_2.{u}) (hB : matrix_entrywise_norm_bound_p_adic_valuation_galois_2.tower_axioms)
    (h_selector_def : smooth_base_change_property.{u}) : ∀ c : ℕ, smooth_closed_immersion_compatibility matrix_entrywise_norm_bound_p_adic_valuation_galois_2 c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji eval_homogeneous_scaling_integral_nullstellensatz hft hqc h_smooth_frac h_intro_bound_2 homogeneous_scaling h_nonneg hc h_complement_codiscrete I hI h_map_eq_3
      have := hcz
      have := eval_homogeneous_scaling_integral_nullstellensatz
      have := hft
      have := hqc
      have := h_smooth_frac
      have := h_intro_bound_2
      have := homogeneous_scaling
      have hNX : AlgebraicGeometry.IsNoetherian X := noetherian_of_locally_finite_type p
      have h_noetherian_2 : AlgebraicGeometry.IsNoetherian X' := noetherian_of_locally_finite_type p'
      have hv_le_x : (make_triple_mult_one k X p I []).good_hypotheses :=
        make_triple_mult_one_noetherian k X p I hI [] (smooth_global_condition p)
      have v_le_x : (make_triple_mult_one k X' p' (pushforward_ideal j I) []).good_hypotheses :=
        make_triple_mult_one_noetherian k X' p' (pushforward_ideal j I) h_map_eq_3 [] (smooth_global_condition p')
      rcases isEmpty_or_nonempty ↥X with hXe | nonzero_on_ball
      · have := hXe
        have h_subscheme_empty : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have h_zero_locus_prop : pushforward_ideal j I = ⊤ := by
          rw [Scheme.IdealSheafData.eq_top_iff_support_empty, pushforward_ideal_unfold j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have h_xs_zero : ideal_sheaf_vanishing_set I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have h_bounded_dep_2 : ideal_sheaf_vanishing_set (pushforward_ideal j I) 1 = (∅ : Set ↥X') := by
          rw [h_zero_locus_prop]
          exact ideal_sheaf_vanishing_top_empty 1 le_rfl
        have hspec := matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lower_map_retraction_pair hB (scheme_dim X + scheme_dim X')
        have h1 := hspec.h_valid_tower (make_triple_mult_one k X p I []) hv_le_x
          (show scheme_dim X ≤ scheme_dim X + scheme_dim X' by omega) h_xs_zero
        have h2 := hspec.h_valid_tower
          (make_triple_mult_one k X' p' (pushforward_ideal j I) []) v_le_x
          (show scheme_dim X' ≤ scheme_dim X + scheme_dim X' by omega) h_bounded_dep_2
        rw [bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k X p I [] (scheme_dim X + scheme_dim X')
          (show scheme_dim X ≤ scheme_dim X + scheme_dim X' by omega)] at h1
        rw [bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k X' p' (pushforward_ideal j I) [] (scheme_dim X + scheme_dim X')
          (show scheme_dim X' ≤ scheme_dim X + scheme_dim X' by omega)] at h2
        exact filtration_descends_along_closed_immersion.cohen_macaulay_zero_length j _ _ h1 h2
      · have hch : has_affine_chart_cover p' := by
          intro y
          obtain ⟨U, mm, hyU, normalized_ratio_eq_p, kernel_nonzero⟩ := smooth_point_has_local_etale_chart p' y
          exact ⟨U, hyU, mm, kernel_nonzero⟩
        obtain ⟨C⟩ := exists_adapted_cover_data p' j I (c' + 1) hc h_complement_codiscrete hch
        have h_cross_ratio_2 : AlgebraicGeometry.IsNoetherian C.finite_open_cover_data_2.divisor_total_space :=
          adapted_cover_data.noetherian_of_locally_finite_type_construction C
        have nat_le_mul_height : AlgebraicGeometry.IsNoetherian C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subscheme :=
          adapted_cover_data.noetherian_subscheme_of_construction C
        have h_noetherian_space : TopologicalSpace.NoetherianSpace ↥C.finite_open_cover_data_2.divisor_total_space := inferInstance
        have h_noetherian_instance : TopologicalSpace.NoetherianSpace ↥C.resolution_subscheme := inferInstance
        have h_smooth_15 : AlgebraicGeometry.Smooth C.resolution_subscheme_morphism := C.resolution_subscheme_is_smooth
        have h_smooth_31 : AlgebraicGeometry.Smooth C.proj := by
          rw [C.proj_eq_2]
          exact C.finite_open_cover_data_2.diagram_is_smooth
        have proj_surjective_x : AlgebraicGeometry.Surjective C.proj := C.proj_surjective_adapted_cover_pullback_factorization
        have h_pullback_fst_smooth : AlgebraicGeometry.Smooth C.pullback_fst_x := C.pullback_fst_smooth
        have h_pullback_fst_surjective : AlgebraicGeometry.Surjective C.pullback_fst_x := C.pullback_fst_surjective_adapted_cover_pullback_factorization
        have h_quasi_compact_14 : AlgebraicGeometry.QuasiCompact C.resolution_subscheme_morphism := inferInstance
        have h_quasi_compact_5 : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.quasi_compact_2
        have submatrix_inv_mul_eq_id : AlgebraicGeometry.IsClosedImmersion C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι :=
          inferInstance
        have h_pullback_commute : C.pullback_fst_x ≫ j = C.pullback_snd_x ≫ C.proj := C.is_pullback_square_adapted_cover_pullback_factorization.w
        have h_psi_bound_4 : C.pullback_fst_x ≫ p = C.pullback_snd_x ≫ (C.proj ≫ p') := by
          rw [← h_nonneg, ← Category.assoc, h_pullback_commute, Category.assoc]
        have h_quasi_compact_20 : AlgebraicGeometry.QuasiCompact (C.pullback_fst_x ≫ p) := by
          rw [h_psi_bound_4]
          infer_instance
        obtain ⟨x0⟩ := nonzero_on_ball
        have h_cover_nonempty : Nonempty ↥C.pullback_scheme_adapted_cover_pullback_factorization := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.pullback_fst_x) x0
          exact ⟨y⟩
        have h_resolution_nonempty : Nonempty ↥C.resolution_subscheme := by
          obtain ⟨y⟩ := h_cover_nonempty
          exact ⟨C.closed_immersion_factorization_morphism.base y⟩
        have le_of_kernel : scheme_dim C.resolution_subscheme < scheme_dim C.finite_open_cover_data_2.divisor_total_space :=
          C.krull_dim_strictly_decreases
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = scheme_dim X + scheme_dim X'
            + scheme_dim C.finite_open_cover_data_2.divisor_total_space + scheme_dim C.pullback_scheme_adapted_cover_pullback_factorization
            + scheme_dim C.resolution_subscheme := ⟨_, rfl⟩
        have h_smooth_16 : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [h_nonneg]
          infer_instance
        have gen_generic_ker : gen_generic_preservation (Scheme.Hom.ker j) :=
          closed_immersion_ker_property p' j hc h_complement_codiscrete
        have horder : ∀ x : ↥X', ideal_sheaf_order (pushforward_ideal j I) x ≤ 1 := by
          intro x
          exact smooth_closed_immersion_bound p' j gen_generic_ker I x
        have comp_eq_pullback : C.closed_immersion_factorization_morphism ≫ C.resolution_subscheme_morphism = C.pullback_fst_x ≫ p := by
          show C.closed_immersion_factorization_morphism ≫ (C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι ≫ C.proj ≫ p')
            = C.pullback_fst_x ≫ p
          rw [C.closed_immersion_factorization_universal (C.proj ≫ p'), ← Category.assoc, ← h_pullback_commute,
            Category.assoc, h_nonneg]
        have pushforward_comap : (pushforward_ideal j I).comap C.proj
            = pushforward_ideal C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι C.ideal_sheaf_data_on_subscheme := by
          rw [← C.ideal_sheaf_data_pullback_eq_adapted_cover_pullback_factorization]
          exact C.ideal_sheaf_data_recovery_from_subscheme
        have ideal_sheaf_pushforward_2 : C.ideal_sheaf_data_on_subscheme = pushforward_ideal C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x) :=
          C.subscheme_ideal_sheaf_data_via_factorization
        have h_t_sub : (make_triple_mult_one k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
            ((pushforward_ideal j I).comap C.proj) []).good_hypotheses :=
          @h_selector_def (make_triple_mult_one k X' p' (pushforward_ideal j I) []) v_le_x C.finite_open_cover_data_2.divisor_total_space
            (C.proj ≫ p') C.proj h_smooth_31 h_quasi_compact_5 rfl
        have h_mem_set_4 : (make_triple_mult_one k C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p)
            (I.comap C.pullback_fst_x) []).good_hypotheses :=
          @h_selector_def (make_triple_mult_one k X p I []) hv_le_x C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p)
            C.pullback_fst_x h_pullback_fst_smooth h_quasi_compact_20 rfl
        have h_gen_generic_3 : gen_generic_preservation (I.comap C.pullback_fst_x) := h_mem_set_4.generic_preservation_2
        have gen_generic_preserved : gen_generic_preservation C.ideal_sheaf_data_on_subscheme := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.closed_immersion_factorization_morphism := C.iso_when_c_eq_one (by omega)
            have hinv : pushforward_ideal C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x)
                = (I.comap C.pullback_fst_x).comap (CategoryTheory.inv C.closed_immersion_factorization_morphism) :=
              eq_comap_inv_iso C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x)
            have h2 : gen_generic_preservation
                ((I.comap C.pullback_fst_x).comap (asIso C.closed_immersion_factorization_morphism).symm.hom) :=
              ideal_sheaf_property_preserved_under_iso (asIso C.closed_immersion_factorization_morphism).symm
                (I.comap C.pullback_fst_x) h_gen_generic_3
            rw [ideal_sheaf_pushforward_2, hinv]
            exact h2
          · have h_const_rank : constant_rank_condition C.resolution_subscheme_morphism C.closed_immersion_factorization_morphism c' :=
              C.opacity_bound_at_c_minus_one
            refine C.local_finite_gen_implies_coherent_target ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_const_rank x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have h_bounded_growth : (make_triple_mult_one k C.resolution_subscheme C.resolution_subscheme_morphism C.ideal_sheaf_data_on_subscheme []).good_hypotheses :=
          make_triple_mult_one_noetherian k C.resolution_subscheme C.resolution_subscheme_morphism C.ideal_sheaf_data_on_subscheme gen_generic_preserved []
            (smooth_global_condition C.resolution_subscheme_morphism)
        have hspec := matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lower_map_retraction_pair hB (m + 1)
        have h_retraction_2 := matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lower_map_target_is_retraction hB (m + 1)
        have hA : filtration_descends_along_closed_immersion C.closed_immersion_factorization_morphism
            (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p) (I.comap C.pullback_fst_x) []).toblowup_sequence
            (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.resolution_subscheme C.resolution_subscheme_morphism C.ideal_sheaf_data_on_subscheme []).toblowup_sequence := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.closed_immersion_factorization_morphism := C.iso_when_c_eq_one (by omega)
            have h_smooth_4 : AlgebraicGeometry.Smooth C.closed_immersion_factorization_morphism := inferInstance
            have closed_immersion_surj : AlgebraicGeometry.Surjective C.closed_immersion_factorization_morphism := inferInstance
            have hcomap : C.ideal_sheaf_data_on_subscheme.comap C.closed_immersion_factorization_morphism = I.comap C.pullback_fst_x := by
              rw [ideal_sheaf_pushforward_2]
              exact comap_ker_closed_immersion_id C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x)
            have h_triple_mult_one : (make_triple_mult_one k C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p)
                (C.ideal_sheaf_data_on_subscheme.comap C.closed_immersion_factorization_morphism) []).good_hypotheses := by
              rw [hcomap]
              exact h_mem_set_4
            have homogeneous_submodule_as_span : morphism_respects_complexes C.closed_immersion_factorization_morphism
                ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).borel_condition (make_triple_mult_one k C.pullback_scheme_adapted_cover_pullback_factorization
                  (C.pullback_fst_x ≫ p) (C.ideal_sheaf_data_on_subscheme.comap C.closed_immersion_factorization_morphism) [])).toblowup_sequence
                ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).borel_condition (make_triple_mult_one k C.resolution_subscheme
                  C.resolution_subscheme_morphism C.ideal_sheaf_data_on_subscheme [])).toblowup_sequence :=
              @tower_induction_hypothesis.tower_induction_smooth_surjective _ _ _ hspec
                (make_triple_mult_one k C.resolution_subscheme C.resolution_subscheme_morphism C.ideal_sheaf_data_on_subscheme []) h_bounded_growth
                (show scheme_dim C.resolution_subscheme ≤ m + 1 by omega)
                C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p) C.closed_immersion_factorization_morphism h_smooth_4 closed_immersion_surj comp_eq_pullback h_triple_mult_one
                (show scheme_dim C.pullback_scheme_adapted_cover_pullback_factorization ≤ m + 1 by omega)
            rw [hcomap] at homogeneous_submodule_as_span
            rw [bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p)
                (I.comap C.pullback_fst_x) [] (m + 1) (by omega),
              bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k C.resolution_subscheme C.resolution_subscheme_morphism C.ideal_sheaf_data_on_subscheme []
                (m + 1) (by omega)] at homogeneous_submodule_as_span
            exact filtration_descends_along_closed_immersion.iso_closed_immersion_implies_condition C.closed_immersion_factorization_morphism homogeneous_submodule_as_span
          · have h_const_rank : constant_rank_condition C.resolution_subscheme_morphism C.closed_immersion_factorization_morphism c' :=
              C.opacity_bound_at_c_minus_one
            rw [ideal_sheaf_pushforward_2]
            exact ih k hcz C.pullback_scheme_adapted_cover_pullback_factorization C.resolution_subscheme (C.pullback_fst_x ≫ p) C.resolution_subscheme_morphism
              C.closed_immersion_factorization_morphism inferInstance inferInstance h_quasi_compact_20 h_smooth_15 inferInstance h_quasi_compact_14
              comp_eq_pullback hc1 h_const_rank (I.comap C.pullback_fst_x) h_gen_generic_3
              (by rw [← ideal_sheaf_pushforward_2]; exact gen_generic_preserved)
        have h_triple_mult : (make_triple_mult_one k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
            ((pushforward_ideal j I).comap C.proj) []).multiplicity_bound_torsion_data_pullback_tower := by
          rw [torsion_data.multiplicity_bound_iff]
          intro x
          have h1 : ideal_sheaf_order ((pushforward_ideal j I).comap C.proj) x ≤ 1 := by
            rw [smooth_comap_ideal_sheaf_stalk_eq k p' C.proj (pushforward_ideal j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have log_height_division_bound : ideal_sheaf_smooth_over_field (C.proj ≫ p')
            (Scheme.Hom.ker C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.proj_compose_eq_target
        have h_filtration_descends : filtration_descends_along_closed_immersion C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
            ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_iterate (m + 1)).borel_condition (make_triple_mult_one k C.resolution_subscheme C.resolution_subscheme_morphism
              C.ideal_sheaf_data_on_subscheme [])).toblowup_sequence
            ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).h_uniform_family (make_triple_mult_one k C.finite_open_cover_data_2.divisor_total_space
              (C.proj ≫ p') ((pushforward_ideal j I).comap C.proj) [])).toblowup_sequence :=
          @full_inductive_property.pushforward _ _ _ h_retraction_2
            (make_triple_mult_one k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
              ((pushforward_ideal j I).comap C.proj) []) h_t_sub
            (show scheme_dim C.finite_open_cover_data_2.divisor_total_space ≤ m + 1 by omega) h_triple_mult rfl rfl
            C.resolution_subscheme C.resolution_subscheme_morphism C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι submatrix_inv_mul_eq_id rfl log_height_division_bound
            C.ideal_sheaf_data_on_subscheme h_bounded_growth le_of_kernel pushforward_comap
        rw [matrix_entrywise_norm_bound_p_adic_valuation_galois_2.successor_step m, bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k C.resolution_subscheme C.resolution_subscheme_morphism
          C.ideal_sheaf_data_on_subscheme [] m (by omega)] at h_filtration_descends
        have borel_next_entry : ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).borel_condition (make_triple_mult_one k
            C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p') ((pushforward_ideal j I).comap C.proj) [])).filtration_isomorphic
            ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).h_uniform_family (make_triple_mult_one k C.finite_open_cover_data_2.divisor_total_space
              (C.proj ≫ p') ((pushforward_ideal j I).comap C.proj) [])).toblowup_sequence :=
          hspec.inductive_step (make_triple_mult_one k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
            ((pushforward_ideal j I).comap C.proj) []) h_t_sub
            (show scheme_dim C.finite_open_cover_data_2.divisor_total_space ≤ m + 1 by omega) rfl h_triple_mult
        rw [bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
          ((pushforward_ideal j I).comap C.proj) [] (m + 1) (by omega)] at borel_next_entry
        have equiv_descends := filtration_descends_along_closed_immersion.lift_equiv_trans C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
          h_filtration_descends (blowup_sequence.filtration_isomorphic.symm borel_next_entry)
        have entrywise_norm_bound : ∀ i : ℕ, i ≤ (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.resolution_subscheme C.resolution_subscheme_morphism
            C.ideal_sheaf_data_on_subscheme []).toblowup_sequence.length →
            AlgebraicGeometry.IsNoetherian ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.resolution_subscheme C.resolution_subscheme_morphism
              C.ideal_sheaf_data_on_subscheme []).toblowup_sequence.blowup_sequence_term i) :=
          fun i hi => filtration_term_noetherian _ i hi
        have h_tower_bound_2 : ∀ i : ℕ, i ≤ (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
            ((pushforward_ideal j I).comap C.proj) []).toblowup_sequence.length →
            AlgebraicGeometry.IsNoetherian ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
              ((pushforward_ideal j I).comap C.proj) []).toblowup_sequence.blowup_sequence_term i) :=
          fun i hi => filtration_term_noetherian _ i hi
        have hcomp := filtration_descends_along_closed_immersion.comp C.closed_immersion_factorization_morphism C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
          entrywise_norm_bound h_tower_bound_2 hA equiv_descends
        have h_ring_hom_comp_2 : filtration_descends_along_closed_immersion C.pullback_snd_x
            (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p) (I.comap C.pullback_fst_x) []).toblowup_sequence
            (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
              ((pushforward_ideal j I).comap C.proj) []).toblowup_sequence :=
          closed_immersion_relation_transport C.closed_immersion_factorization_commutes hcomp
        have hres : existence_of_factorization_through_closed_immersion.{u} := main_result_184
        have h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u} := generic_freeness_condition_holds
        have h_proper_2 := tower_with_ideal_data.tower_component_proper_subscheme_condition h_locally_principal_4 hv_le_x
          (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k X p I [])
        have h_aux_3 := lifted_filtration_preserves_property j
          (scheme_tower.to_diagram (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k X p I []).toblowup_sequence) hres
          noetherian_preservation_instance_exists h_proper_2
        obtain ⟨u0, h_blowup_exists⟩ : ∃ u0 : blowup_sequence X',
            filtration_descends_along_closed_immersion j (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k X p I []).toblowup_sequence u0 :=
          ⟨_, filtration_descends_along_closed_immersion.closed_immersion_relation_left_equiv j (chain_membership_witness _) h_aux_3⟩
        have ht' : morphism_respects_complexes C.proj (u0.pullback_koszul_complex C.proj) u0 :=
          pullback_sequence_relation u0 C.proj
        have hsS : morphism_respects_complexes C.pullback_fst_x
            ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).borel_condition (make_triple_mult_one k C.pullback_scheme_adapted_cover_pullback_factorization
              (C.pullback_fst_x ≫ p) (I.comap C.pullback_fst_x) [])).toblowup_sequence
            ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).borel_condition (make_triple_mult_one k X p I [])).toblowup_sequence :=
          @tower_induction_hypothesis.tower_induction_smooth_surjective _ _ _ hspec
            (make_triple_mult_one k X p I []) hv_le_x (show scheme_dim X ≤ m + 1 by omega)
            C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p) C.pullback_fst_x h_pullback_fst_smooth h_pullback_fst_surjective rfl h_mem_set_4
            (show scheme_dim C.pullback_scheme_adapted_cover_pullback_factorization ≤ m + 1 by omega)
        rw [bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p) (I.comap C.pullback_fst_x) []
            (m + 1) (by omega),
          bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k X p I [] (m + 1) (by omega)] at hsS
        have h_holomorphic_inv : morphism_respects_complexes C.proj
            ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).borel_condition (make_triple_mult_one k C.finite_open_cover_data_2.divisor_total_space
              (C.proj ≫ p') ((pushforward_ideal j I).comap C.proj) [])).toblowup_sequence
            ((matrix_entrywise_norm_bound_p_adic_valuation_galois_2.borel_next (m + 1)).borel_condition
              (make_triple_mult_one k X' p' (pushforward_ideal j I) [])).toblowup_sequence :=
          @tower_induction_hypothesis.tower_induction_smooth_surjective _ _ _ hspec
            (make_triple_mult_one k X' p' (pushforward_ideal j I) []) v_le_x
            (show scheme_dim X' ≤ m + 1 by omega) C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
            C.proj h_smooth_31 proj_surjective_x rfl h_t_sub
            (show scheme_dim C.finite_open_cover_data_2.divisor_total_space ≤ m + 1 by omega)
        rw [bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k C.finite_open_cover_data_2.divisor_total_space (C.proj ≫ p')
            ((pushforward_ideal j I).comap C.proj) [] (m + 1) (by omega),
          bounded_invariant_coincidence matrix_entrywise_norm_bound_p_adic_valuation_galois_2 k X' p' (pushforward_ideal j I) [] (m + 1) (by omega)] at h_holomorphic_inv
        have homogeneous_poly_norm_bound_variety_ideal_tools := filtration_descends_along_closed_immersion.formal_smoothing_pullback_stable j C.pullback_snd_x C.proj C.pullback_fst_x
          C.is_pullback_square_adapted_cover_pullback_factorization.flip (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k X p I []).toblowup_sequence u0
          (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.apply_tower_construction k C.pullback_scheme_adapted_cover_pullback_factorization (C.pullback_fst_x ≫ p) (I.comap C.pullback_fst_x) []).toblowup_sequence
          (u0.pullback_koszul_complex C.proj)
          (fun i hi => noetherian_chain_element_locally_noetherian u0 i hi)
          (fun i hi => noetherian_chain_element_locally_noetherian (u0.pullback_koszul_complex C.proj) i hi)
          h_blowup_exists hsS ht'
        have huniq := filtration_descends_along_closed_immersion.related_towers_are_equivalent C.pullback_snd_x homogeneous_poly_norm_bound_variety_ideal_tools h_ring_hom_comp_2
        have hdesc := morphism_respects_complexes.subset_lemma ht' h_holomorphic_inv huniq
        exact filtration_descends_along_closed_immersion.lift_equiv_trans j h_blowup_exists hdesc

theorem main_result_with_aux (B : borel_2.{u}) (hB : B.tower_axioms)
    (h_selector_def : smooth_base_change_property.{u}) : closed_immersion_pushforward_compatibility.{u} B := by
  intro k integrable_fderiv_smul h_analytic_3 X X' p ism analytic_local_inverse_homogeneous_map_transfer_and_scaling local_inv_transfer p' p_prime h_last_18 h_param_2 j nat_log_eval h_nonneg c hc h_complement_codiscrete I hI h_map_eq_3 _ _
  exact smooth_closed_immersion_compat_all_c B hB h_selector_def c k h_analytic_3 X X' p p' j ism analytic_local_inverse_homogeneous_map_transfer_and_scaling local_inv_transfer p_prime h_last_18 h_param_2 h_nonneg hc h_complement_codiscrete I hI h_map_eq_3

theorem main_result_ideal_sheaf_smooth_resolution_2 (B : borel_2.{u}) (hB : B.tower_axioms) :
    closed_immersion_pushforward_compatibility.{u} B :=
  main_result_with_aux B hB smooth_base_change_property_holds

end ideal_sheaf_smooth_resolution
