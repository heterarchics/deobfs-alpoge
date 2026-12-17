import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.variable_ideal_rees_algebra
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.scheme_open_cover_reduced
import Background.kaehler_differential_scheme
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.krull_dim_local_bound
import Background.ideal_sheaf_pullback_tower
import Background.surjectivity_divisor_map
import Background.etale_ideal_chain_extension
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace open_cover_pullback

private theorem open_immersion_of_pullback_right
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem open_immersion_of_pullback_left {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : blowup_boundary_convergence.pointwise_open_immersion g) :
    blowup_boundary_convergence.pointwise_open_immersion fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, open_immersion_of_pullback_right
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev cover_piece_scheme (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) : Scheme.{u} :=
  (((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i : T.scheme.Opens) : Scheme.{u})

abbrev cover_inclusion_morphism (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    cover_piece_scheme T ratio_le_sum_cross i ⟶ (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme :=
  Sigma.ι (fun j : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx =>
    (((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets j : T.scheme.Opens) : Scheme.{u})) i

theorem cover_inclusion_is_open_immersion (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    IsOpenImmersion (cover_inclusion_morphism T ratio_le_sum_cross i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx =>
      (((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance cover_inclusion_open_immersion_instance (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    IsOpenImmersion (cover_inclusion_morphism T ratio_le_sum_cross i) :=
  cover_inclusion_is_open_immersion T ratio_le_sum_cross i

abbrev cover_piece_opens_range (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme.Opens :=
  (cover_inclusion_morphism T ratio_le_sum_cross i).opensRange

abbrev cover_piece_as_scheme (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) : Scheme.{u} :=
  ((cover_piece_opens_range T ratio_le_sum_cross i : (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme.Opens) : Scheme.{u})

theorem cover_range_eq_opens_range_base (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    Set.range (cover_inclusion_morphism T ratio_le_sum_cross i).base = Set.range (cover_piece_opens_range T ratio_le_sum_cross i).ι.base :=
  ((cover_piece_opens_range T ratio_le_sum_cross i).range_ι).symm

def cover_piece_iso (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    cover_piece_scheme T ratio_le_sum_cross i ≅ cover_piece_as_scheme T ratio_le_sum_cross i :=
  IsOpenImmersion.isoOfRangeEq (cover_inclusion_morphism T ratio_le_sum_cross i) (cover_piece_opens_range T ratio_le_sum_cross i).ι (cover_range_eq_opens_range_base T ratio_le_sum_cross i)

theorem cover_piece_iso_hom_comp (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    (cover_piece_iso T ratio_le_sum_cross i).hom ≫ (cover_piece_opens_range T ratio_le_sum_cross i).ι = cover_inclusion_morphism T ratio_le_sum_cross i :=
  IsOpenImmersion.lift_fac (cover_piece_opens_range T ratio_le_sum_cross i).ι (cover_inclusion_morphism T ratio_le_sum_cross i)
    (le_of_eq (cover_range_eq_opens_range_base T ratio_le_sum_cross i))

theorem cover_covers_total_space (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (x : ↥(atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme) :
    ∃ i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx, x ∈ cover_piece_opens_range T ratio_le_sum_cross i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx =>
      (((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx =>
    (((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem cover_piece_iso_inv_comp (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    (cover_piece_iso T ratio_le_sum_cross i).inv ≫ cover_inclusion_morphism T ratio_le_sum_cross i = (cover_piece_opens_range T ratio_le_sum_cross i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem cover_inclusion_composed_with_projection (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    cover_inclusion_morphism T ratio_le_sum_cross i ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross =
      ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i).ι := by
  rw [atlas_tower_lift_construction.atlas_transition_morphism_eq_mk]
  exact sigma_composes_with_union_morphism T.scheme (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i

theorem eta_comp_eq_inv_comp_eta (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    (cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross =
      (cover_piece_iso T ratio_le_sum_cross i).inv ≫ ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i).ι := by
  have h := cover_piece_iso_inv_comp T ratio_le_sum_cross i
  calc (cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross
      = ((cover_piece_iso T ratio_le_sum_cross i).inv ≫ cover_inclusion_morphism T ratio_le_sum_cross i) ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross := by rw [h]
    _ = (cover_piece_iso T ratio_le_sum_cross i).inv ≫ (cover_inclusion_morphism T ratio_le_sum_cross i ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) :=
        Category.assoc _ _ _
    _ = (cover_piece_iso T ratio_le_sum_cross i).inv ≫ ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i).ι := by
        rw [cover_inclusion_composed_with_projection T ratio_le_sum_cross i]

theorem ideal_sheaf_comap_chart (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx)
    (J : (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme.IdealSheafData) :
    ideal_sheaf_data_restrict J (cover_piece_opens_range T ratio_le_sum_cross i) = (J.comap (cover_inclusion_morphism T ratio_le_sum_cross i)).comap (cover_piece_iso T ratio_le_sum_cross i).inv := by
  simp only [ideal_sheaf_data_restrict_eq_comap, ← cover_piece_iso_inv_comp T ratio_le_sum_cross i,
    Scheme.IdealSheafData.comap_comp]

theorem thickening_map_is_quasi_compact (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    blowup_boundary_convergence.pointwise_open_immersion (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) := by
  intro x
  obtain ⟨i, hxi⟩ := cover_covers_total_space T ratio_le_sum_cross x
  have hψ : IsOpenImmersion ((cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) := by
    rw [eta_comp_eq_inv_comp_eta T ratio_le_sum_cross i]
    infer_instance
  refine ⟨cover_piece_opens_range T ratio_le_sum_cross i, hxi, ?_⟩
  exact hψ

private theorem chart_inv_map_factorization (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i) n) :
    ((cover_piece_iso T ratio_le_sum_cross i).inv ≫ c.map) ≫ affine_space_structure_morphism T.base n =
      (cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross ≫ T.stratum_inclusion) := by
  have h1 : c.map ≫ affine_space_structure_morphism T.base n =
      ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i).ι ≫ T.stratum_inclusion := c.tale_chart_commute
  have h2 := eta_comp_eq_inv_comp_eta T ratio_le_sum_cross i
  calc ((cover_piece_iso T ratio_le_sum_cross i).inv ≫ c.map) ≫ affine_space_structure_morphism T.base n
      = (cover_piece_iso T ratio_le_sum_cross i).inv ≫ (c.map ≫ affine_space_structure_morphism T.base n) := Category.assoc _ _ _
    _ = (cover_piece_iso T ratio_le_sum_cross i).inv ≫ (((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i).ι ≫ T.stratum_inclusion) := by
        rw [h1]
    _ = ((cover_piece_iso T ratio_le_sum_cross i).inv ≫ ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i).ι) ≫ T.stratum_inclusion :=
        (Category.assoc _ _ _).symm
    _ = ((cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) ≫ T.stratum_inclusion := by rw [h2]
    _ = (cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross ≫ T.stratum_inclusion) :=
        Category.assoc _ _ _

private theorem chart_inv_map_is_etale (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i) n) :
    AlgebraicGeometry.Etale ((cover_piece_iso T ratio_le_sum_cross i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.etale_map
  have : IsIso (cover_piece_iso T ratio_le_sum_cross i).inv := inferInstance
  have : IsOpenImmersion (cover_piece_iso T ratio_le_sum_cross i).inv := inferInstance
  have : AlgebraicGeometry.Etale (cover_piece_iso T ratio_le_sum_cross i).inv := inferInstance
  infer_instance

def section_pullback (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i) n) :
    tale_chart_data (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross ≫ T.stratum_inclusion) (cover_piece_opens_range T ratio_le_sum_cross i) n where
  map := (cover_piece_iso T ratio_le_sum_cross i).inv ≫ c.map
  tale_chart_commute := chart_inv_map_factorization T ratio_le_sum_cross i c
  etale_map := chart_inv_map_is_etale T ratio_le_sum_cross i c

theorem section_pullback_eval (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets i) n)
    (S : Finset (Fin n)) :
    (section_pullback T ratio_le_sum_cross i c).pullback_ideal S = (c.pullback_ideal S).comap (cover_piece_iso T ratio_le_sum_cross i).inv := by
  have key : (coordinate_ideal_sheaf_data T.base n S).comap ((cover_piece_iso T ratio_le_sum_cross i).inv ≫ c.map)
      = ((coordinate_ideal_sheaf_data T.base n S).comap c.map).comap (cover_piece_iso T ratio_le_sum_cross i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (section_pullback T ratio_le_sum_cross i c).pullback_ideal S
      = (coordinate_ideal_sheaf_data T.base n S).comap ((cover_piece_iso T ratio_le_sum_cross i).inv ≫ c.map) :=
    tale_chart_data.pullback_ideal_eq (section_pullback T ratio_le_sum_cross i c) S
  have h2 : (c.pullback_ideal S).comap (cover_piece_iso T ratio_le_sum_cross i).inv
      = ((coordinate_ideal_sheaf_data T.base n S).comap c.map).comap (cover_piece_iso T ratio_le_sum_cross i).inv :=
    congrArg (fun J => J.comap (cover_piece_iso T ratio_le_sum_cross i).inv) (tale_chart_data.pullback_ideal_eq c S)
  exact h1.trans (key.trans h2.symm)

private theorem quasi_compact_map_implies_compact_space {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem exists_affine_open_cover_by_ideal (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (h : ∀ x : ↥T.scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) x ≤ ((atlas_tower_lift_construction.multiplicity_index T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (ideal_sheaf_vanishing_set (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : tale_chart_data T.stratum_inclusion V n) (j : Fin n),
            J = c.pullback_ideal {j} ∧
              divisor_cover_construction.local_condition_on_chart T.base T.stratum_inclusion
                (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T) c j) := by
  classical
  have := ratio_le_sum_cross.charZero
  have := ratio_le_sum_cross.smooth
  have hm : 1 ≤ atlas_tower_lift_construction.multiplicity_index T := mult_positive T.mult
  by_cases hx : x ∈ ideal_sheaf_vanishing_set (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T)
  · have add_order_eq_n_2 : ideal_sheaf_order (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) x
        = ((atlas_tower_lift_construction.multiplicity_index T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((ideal_sheaf_vanishing_set_mem _ _ _).1 hx)
    obtain ⟨V, h_affine_open_4, hxV, n, c, j, unitary_inverse_product, -⟩ :=
      exists_cover_element_with_germ_in_maximal_ideal T.base T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) hm x add_order_eq_n_2
    exact ⟨V, c.pullback_ideal {j}, hxV, h_affine_open_4, Or.inr ⟨n, c, j, rfl, unitary_inverse_product⟩⟩
  · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed
        (ideal_sheaf_vanishing_set (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T)) :=
      order_locus_is_closed T.base T.stratum_inclusion _ _
    obtain ⟨V, n, hxV, hVW, h_affine_open_4, -⟩ :=
      smooth_point_has_local_etale_chart_in_given_open T.stratum_inclusion x
        ⟨(ideal_sheaf_vanishing_set (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T))ᶜ,
          nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, h_affine_open_4, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem exists_divisor_for_bounded_ideal (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (h : ∀ x : ↥T.scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) x ≤ ((atlas_tower_lift_construction.multiplicity_index T : ℕ) : ℕ∞)) :
    ∃ D : divisor_cover_construction.finite_open_cover_data T,
      divisor_cover_construction.valid_dichotomy_cover T D ratio_le_sum_cross.locally_finite_type_13 (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross)
        (atlas_tower_lift_construction.multiplicity_index T) := by
  classical
  have := ratio_le_sum_cross.locally_finite_type_13
  have : CompactSpace ↥T.scheme := quasi_compact_map_implies_compact_space T.stratum_inclusion ratio_le_sum_cross.quasi_compact_hyp
  choose V J hxV h_affine_open_4 ball_fun using exists_affine_open_cover_by_ideal T ratio_le_sum_cross h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            idx_finite := inferInstance,
            open_cover_sets := fun i => V i.1,
            span_of_evaluated_polys := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => h_affine_open_4 i.1
  · exact fun i => ball_fun i.1

def thickening_subdatum (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) : torsion_data.{u} where
  base := T.base
  scheme := T.scheme
  stratum_inclusion := T.stratum_inclusion
  ideal := atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross
  mult := atlas_tower_lift_construction.multiplicity_index T
  boundary := T.boundary

@[simp] theorem subdatum_base_eq (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    (thickening_subdatum T ratio_le_sum_cross).base = T.base := rfl

@[simp] theorem subdatum_scheme_eq (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    (thickening_subdatum T ratio_le_sum_cross).scheme = T.scheme := rfl

@[simp] theorem subdatum_ring_map_eq (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    (thickening_subdatum T ratio_le_sum_cross).stratum_inclusion = T.stratum_inclusion := rfl

@[simp] theorem subdatum_ideal_eq (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    (thickening_subdatum T ratio_le_sum_cross).ideal = atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross := rfl

@[simp] theorem subdatum_mult_eq (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    (thickening_subdatum T ratio_le_sum_cross).mult = atlas_tower_lift_construction.multiplicity_index T := rfl

@[simp] theorem boundary_of_restriction_eq (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    (thickening_subdatum T ratio_le_sum_cross).boundary = T.boundary := rfl

theorem stratum_nonempty_of_nonzero (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (hnz : gen_generic_preservation (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross)) :
    (thickening_subdatum T ratio_le_sum_cross).good_hypotheses :=
  { charZero := ratio_le_sum_cross.charZero
    locally_finite_type_13 := ratio_le_sum_cross.locally_finite_type_13
    generic_preservation_2 := hnz
    one_le_mult := mult_positive T.mult
    quasi_compact_hyp := ratio_le_sum_cross.quasi_compact_hyp
    smooth := ratio_le_sum_cross.smooth
    tale_covering_3 := ratio_le_sum_cross.tale_covering_3 }

theorem affine_cover_decomposition (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross =
      (thickening_subdatum T ratio_le_sum_cross).pullback_structure (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).divisor_total_space
        (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross ≫ T.stratum_inclusion) (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) :=
  rfl

theorem restricted_scheme_is_affine (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (cone_satisfaction_2 : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross) ratio_le_sum_cross.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T)) :
    AlgebraicGeometry.IsAffine (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme :=
  isAffine_of_affine_open_cover T.scheme (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).open_cover_sets cone_satisfaction_2.is_affine_open_3

theorem restricted_morphism_quasi_compact (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (cone_satisfaction_2 : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross) ratio_le_sum_cross.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T)) :
    AlgebraicGeometry.QuasiCompact (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross ≫ T.stratum_inclusion) := by
  have : AlgebraicGeometry.IsAffine ((atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).divisor_total_space) :=
    restricted_scheme_is_affine T ratio_le_sum_cross cone_satisfaction_2
  have : AlgebraicGeometry.IsAffine (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme :=
    restricted_scheme_is_affine T ratio_le_sum_cross cone_satisfaction_2
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U support_in_u h_open_condition_2
  by_cases h_analytic_at_9 : U = ∅
  · subst h_analytic_at_9
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have map_cast_mul : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr h_analytic_at_9
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst map_cast_mul
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem restricted_stratum_nonempty (ci : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) (T : torsion_data.{u})
    (ratio_le_sum_cross : T.good_hypotheses)
    (cone_satisfaction_2 : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross) ratio_le_sum_cross.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross) (atlas_tower_lift_construction.multiplicity_index T))
    (hnz : gen_generic_preservation (atlas_tower_lift_construction.ideal_sup_weighted_product T ratio_le_sum_cross)) :
    (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).good_hypotheses := by
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) :=
    atlas_tower_lift_construction.atlas_transition_smooth T ratio_le_sum_cross
  have hqc : AlgebraicGeometry.QuasiCompact (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross ≫ T.stratum_inclusion) :=
    restricted_morphism_quasi_compact T ratio_le_sum_cross cone_satisfaction_2
  have key :=
    @inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.ih_2 ci (thickening_subdatum T ratio_le_sum_cross)
      (stratum_nonempty_of_nonzero T ratio_le_sum_cross hnz) (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).divisor_total_space
      (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross ≫ T.stratum_inclusion) (atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) eval_homogeneous_scaling_integral_nullstellensatz hqc rfl
  exact key

private theorem empty_irreducible_closeds_is_empty {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem empty_space_krull_dim_le {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := empty_irreducible_closeds_is_empty h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem nonempty_krull_dim_ne_bot {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem open_immersion_krull_dim_le {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem stratum_krull_dim_le_total (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx) :
    topologicalKrullDim
        ↥(↑(cover_piece_opens_range T ratio_le_sum_cross i) : Set ↥(atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) := by
    rw [eta_comp_eq_inv_comp_eta T ratio_le_sum_cross i]
    infer_instance
  exact open_immersion_krull_dim_le
    ((cover_piece_opens_range T ratio_le_sum_cross i).ι ≫ atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross) hψ

theorem restricted_scheme_dim_le_total (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses) :
    scheme_dim (atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := ratio_le_sum_cross.scheme_krull_dim_lt_top
  by_cases h_one_le_t_pow : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme :=
      ⟨fun x => h_one_le_t_pow.elim ((atlas_tower_lift_construction.atlas_transition_morphism T ratio_le_sum_cross).base x)⟩
    exact scheme_dim_monotone _ _
      (empty_space_krull_dim_le hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp h_one_le_t_pow
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := nonempty_krull_dim_ne_bot y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have h_ne_top : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h_ne_top
    have pairing_eval : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine scheme_dim_monotone _ _ ?_ hd
    rw [pairing_eval]
    refine topological_krull_dim_local_nat_bound
      (fun i : (atlas_tower_lift_construction.construct_derivative_bound T ratio_le_sum_cross).idx =>
        (↑(cover_piece_opens_range T ratio_le_sum_cross i) : Set ↥(atlas_tower_lift_construction.atlas_chart_object T ratio_le_sum_cross).scheme))
      (fun i => (cover_piece_opens_range T ratio_le_sum_cross i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := cover_covers_total_space T ratio_le_sum_cross x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have h_finite_set_2 := stratum_krull_dim_le_total T ratio_le_sum_cross i
      rw [pairing_eval] at h_finite_set_2
      exact h_finite_set_2

end open_cover_pullback

end ideal_sheaf_smooth_resolution

end
