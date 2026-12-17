import Mathlib
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.scheme_open_cover_reduced
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_decomposition
import Background.divisor_cover_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace ideal_sheaf_smooth_resolution

namespace atlas_tower_lift_construction

noncomputable def ideal_sup_weighted_product (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) : T.scheme.IdealSheafData :=
  @optimal_ideal_sheaf T.base _ _ T.scheme T.stratum_inclusion frame_derivative_formula.locally_finite_type_13 T.ideal T.mult

abbrev multiplicity_index (T : torsion_data.{u}) : ℕ := factorial_times_lcm T.mult

noncomputable def construct_derivative_bound (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    divisor_cover_construction.finite_open_cover_data T :=
  divisor_cover_construction.select_divisor_of_finite_type T frame_derivative_formula.locally_finite_type_13 (ideal_sup_weighted_product T frame_derivative_formula) (multiplicity_index T)

theorem derivative_bound_satisfies_property (T : torsion_data.{u})
    (hft : LocallyOfFiniteType T.stratum_inclusion) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : divisor_cover_construction.finite_open_cover_data T, divisor_cover_construction.valid_dichotomy_cover T D hft W μ) :
    divisor_cover_construction.valid_dichotomy_cover T (divisor_cover_construction.select_divisor_of_finite_type T hft W μ) hft W μ := by
  have he : divisor_cover_construction.select_divisor_of_finite_type T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem constructed_derivative_bound_satisfies_property (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses)
    (h : ∃ D : divisor_cover_construction.finite_open_cover_data T,
      divisor_cover_construction.valid_dichotomy_cover T D frame_derivative_formula.locally_finite_type_13 (ideal_sup_weighted_product T frame_derivative_formula) (multiplicity_index T)) :
    divisor_cover_construction.valid_dichotomy_cover T (construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
      (ideal_sup_weighted_product T frame_derivative_formula) (multiplicity_index T) :=
  derivative_bound_satisfies_property T frame_derivative_formula.locally_finite_type_13 (ideal_sup_weighted_product T frame_derivative_formula) (multiplicity_index T) h

@[reducible] noncomputable def atlas_transition_morphism (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (construct_derivative_bound T frame_derivative_formula).sum_phi ⟶ T.scheme :=
  (construct_derivative_bound T frame_derivative_formula).divisor_structure_morphism

theorem atlas_transition_morphism_eq_mk (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    atlas_transition_morphism T frame_derivative_formula = disjoint_union_to_scheme_morphism T.scheme (construct_derivative_bound T frame_derivative_formula).open_cover_sets := rfl

theorem atlas_transition_etale (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    Etale (atlas_transition_morphism T frame_derivative_formula) := by
  rw [atlas_transition_morphism_eq_mk]
  exact etale_cover_morphism T.scheme (construct_derivative_bound T frame_derivative_formula).open_cover_sets

instance atlas_transition_etale_instance (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    Etale (atlas_transition_morphism T frame_derivative_formula) :=
  atlas_transition_etale T frame_derivative_formula

theorem atlas_transition_smooth (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    AlgebraicGeometry.Smooth (atlas_transition_morphism T frame_derivative_formula) := by
  have : Etale (atlas_transition_morphism T frame_derivative_formula) := atlas_transition_etale T frame_derivative_formula
  infer_instance

instance atlas_transition_smooth_instance (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    AlgebraicGeometry.Smooth (atlas_transition_morphism T frame_derivative_formula) :=
  atlas_transition_smooth T frame_derivative_formula

theorem atlas_transition_flat (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    AlgebraicGeometry.Flat (atlas_transition_morphism T frame_derivative_formula) := by
  have : Etale (atlas_transition_morphism T frame_derivative_formula) := atlas_transition_etale T frame_derivative_formula
  infer_instance

instance atlas_transition_flat_instance (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    AlgebraicGeometry.Flat (atlas_transition_morphism T frame_derivative_formula) :=
  atlas_transition_flat T frame_derivative_formula

theorem atlas_transition_locally_of_finite_type (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    LocallyOfFiniteType (atlas_transition_morphism T frame_derivative_formula) := by
  rw [atlas_transition_morphism_eq_mk]
  exact locally_of_finite_type_cover_morphism T.scheme (construct_derivative_bound T frame_derivative_formula).open_cover_sets

instance atlas_transition_locally_of_finite_type_instance (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    LocallyOfFiniteType (atlas_transition_morphism T frame_derivative_formula) :=
  atlas_transition_locally_of_finite_type T frame_derivative_formula

theorem atlas_transition_surjective (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses)
    (h : divisor_cover_construction.valid_dichotomy_cover T (construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
      (ideal_sup_weighted_product T frame_derivative_formula) (multiplicity_index T)) :
    Surjective (atlas_transition_morphism T frame_derivative_formula) := by
  rw [atlas_transition_morphism_eq_mk]
  exact cover_morphism_surjective T.scheme (construct_derivative_bound T frame_derivative_formula).open_cover_sets h.covers

@[reducible] noncomputable def atlas_ideal_sheaf_data (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (construct_derivative_bound T frame_derivative_formula).sum_phi.IdealSheafData :=
  (construct_derivative_bound T frame_derivative_formula).divisor_ideal_sheaf_data

noncomputable def atlas_chart_object (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) : torsion_data.{u} :=
  (construct_derivative_bound T frame_derivative_formula).pullback_data_along_divisor (ideal_sup_weighted_product T frame_derivative_formula) (multiplicity_index T)

@[simp] theorem atlas_chart_scheme_eq (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_chart_object T frame_derivative_formula).scheme = (construct_derivative_bound T frame_derivative_formula).sum_phi := rfl

@[simp] theorem atlas_chart_base_eq (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_chart_object T frame_derivative_formula).base = T.base := rfl

@[simp] theorem atlas_chart_structure_map (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_chart_object T frame_derivative_formula).stratum_inclusion = atlas_transition_morphism T frame_derivative_formula ≫ T.stratum_inclusion := rfl

@[simp] theorem pullback_ideal_eq_comap_atlas_tower_lift_construction (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_chart_object T frame_derivative_formula).ideal = (ideal_sup_weighted_product T frame_derivative_formula).comap (atlas_transition_morphism T frame_derivative_formula) := rfl

@[simp] theorem pullback_mult_simp (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_chart_object T frame_derivative_formula).mult = multiplicity_index T := rfl

@[simp] theorem pullback_boundary_eq_map_comap_atlas_tower_lift_construction (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_chart_object T frame_derivative_formula).boundary = T.boundary.map (fun D => D.comap (atlas_transition_morphism T frame_derivative_formula)) := rfl

@[simp] theorem pullback_chart_dim_eq (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_chart_object T frame_derivative_formula).dim = scheme_dim (construct_derivative_bound T frame_derivative_formula).sum_phi := rfl

noncomputable def pullback_state (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (hinv : ideal_sheaf_data_compat_class.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) :
    deformation_data_ideal_sheaf_smooth_resolution (atlas_chart_object T frame_derivative_formula).stratum_inclusion (atlas_chart_object T frame_derivative_formula).ideal
      (atlas_chart_object T frame_derivative_formula).mult (atlas_chart_object T frame_derivative_formula).boundary :=
  divisor_cover_construction.boundary_with_ideal_sheaf hinv T rc (atlas_chart_object T frame_derivative_formula) (atlas_ideal_sheaf_data T frame_derivative_formula)

theorem pullback_state_unfold (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (hinv : ideal_sheaf_data_compat_class.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) :
    pullback_state T frame_derivative_formula hinv rc =
      divisor_cover_construction.boundary_with_ideal_sheaf hinv T rc (atlas_chart_object T frame_derivative_formula) (atlas_ideal_sheaf_data T frame_derivative_formula) := rfl

theorem resolve_implies_divisibility {T S : torsion_data.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) {d : scheme_tower T.scheme}
    (hd : divisor_cover_construction.derivation_transfer T S φ s = some d) :
    morphism_respects_complexes φ s.toscheme_tower.to_sphereLike d.to_sphereLike := by
  by_cases hex : ∃ e : scheme_tower T.scheme, morphism_respects_complexes φ s.toscheme_tower.to_sphereLike e.to_sphereLike
  · have he : divisor_cover_construction.derivation_transfer T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : divisor_cover_construction.derivation_transfer T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem divisibility_implies_resolve {T S : torsion_data.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (h : ∃ d : scheme_tower T.scheme, morphism_respects_complexes φ s.toscheme_tower.to_sphereLike d.to_sphereLike) :
    ∃ d : scheme_tower T.scheme, divisor_cover_construction.derivation_transfer T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem no_divisibility_implies_none {T S : torsion_data.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : scheme_tower T.scheme, morphism_respects_complexes φ s.toscheme_tower.to_sphereLike d.to_sphereLike) :
    divisor_cover_construction.derivation_transfer T S φ s = none :=
  dif_neg h

theorem resolve_valid_eq_lift (T : torsion_data.{u}) (d : scheme_tower T.scheme)
    (h : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    divisor_cover_construction.divisor_to_valuation T d =
      (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary h).to_ideal_sheaf_data :=
  dif_pos h

theorem resolve_invalid_eq_default (T : torsion_data.{u}) (d : scheme_tower T.scheme)
    (h : ¬ d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    divisor_cover_construction.divisor_to_valuation T d = divisor_cover_construction.construct_cover_data_divisor_cover_construction T :=
  dif_neg h

theorem resolve_valid_underlying (T : torsion_data.{u}) (d : scheme_tower T.scheme)
    (h : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    (divisor_cover_construction.divisor_to_valuation T d).toblowup_sequence = d.to_sphereLike := by
  rw [resolve_valid_eq_lift T d h,
    scheme_tower.tow_eq_target]

theorem recursive_resolve_via_subproblem (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (frame_derivative_formula : T.good_hypotheses)
    (kernel_nonzero : ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅)
    (h_good_hypotheses_12 : (divisor_cover_construction.remove_top_boundary T).good_hypotheses) (d : scheme_tower T.scheme)
    (hd : divisor_cover_construction.derivation_transfer (divisor_cover_construction.remove_top_boundary T)
        (atlas_chart_object (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
        (atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
        (pullback_state (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12 hinv rc) = some d) :
    divisor_cover_construction.node_preimage_positions hinv T rc = divisor_cover_construction.divisor_to_valuation T d := by
  have key : divisor_cover_construction.resolve_with_finite_type hinv T rc frame_derivative_formula = divisor_cover_construction.divisor_to_valuation T d := by
    show (match divisor_cover_construction.derivation_transfer (divisor_cover_construction.remove_top_boundary T)
            (atlas_chart_object (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
            (atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
            (pullback_state (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12 hinv rc) with
          | some e => divisor_cover_construction.divisor_to_valuation T e
          | none => divisor_cover_construction.construct_cover_data_divisor_cover_construction T) = divisor_cover_construction.divisor_to_valuation T d
    rw [hd]
  unfold divisor_cover_construction.node_preimage_positions
  rw [dif_pos frame_derivative_formula, if_neg kernel_nonzero, key]

theorem recursive_resolve_valid_lift (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (frame_derivative_formula : T.good_hypotheses)
    (kernel_nonzero : ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅)
    (h_good_hypotheses_12 : (divisor_cover_construction.remove_top_boundary T).good_hypotheses) (d : scheme_tower T.scheme)
    (hd : divisor_cover_construction.derivation_transfer (divisor_cover_construction.remove_top_boundary T)
        (atlas_chart_object (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
        (atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
        (pullback_state (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12 hinv rc) = some d)
    (hm : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    divisor_cover_construction.node_preimage_positions hinv T rc =
      (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary hm).to_ideal_sheaf_data := by
  rw [recursive_resolve_via_subproblem hinv T rc frame_derivative_formula kernel_nonzero h_good_hypotheses_12 d hd, resolve_valid_eq_lift T d hm]

theorem recursive_resolve_none_default (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (frame_derivative_formula : T.good_hypotheses)
    (kernel_nonzero : ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅)
    (h_good_hypotheses_12 : (divisor_cover_construction.remove_top_boundary T).good_hypotheses)
    (hd : divisor_cover_construction.derivation_transfer (divisor_cover_construction.remove_top_boundary T)
        (atlas_chart_object (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
        (atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
        (pullback_state (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12 hinv rc) = none) :
    divisor_cover_construction.node_preimage_positions hinv T rc = divisor_cover_construction.construct_cover_data_divisor_cover_construction T := by
  have key : divisor_cover_construction.resolve_with_finite_type hinv T rc frame_derivative_formula = divisor_cover_construction.construct_cover_data_divisor_cover_construction T := by
    show (match divisor_cover_construction.derivation_transfer (divisor_cover_construction.remove_top_boundary T)
            (atlas_chart_object (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
            (atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12)
            (pullback_state (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12 hinv rc) with
          | some e => divisor_cover_construction.divisor_to_valuation T e
          | none => divisor_cover_construction.construct_cover_data_divisor_cover_construction T) = divisor_cover_construction.construct_cover_data_divisor_cover_construction T
    rw [hd]
  unfold divisor_cover_construction.node_preimage_positions
  rw [dif_pos frame_derivative_formula, if_neg kernel_nonzero, key]

@[simp] theorem default_length_zero (T : torsion_data.{u}) :
    (divisor_cover_construction.construct_cover_data_divisor_cover_construction T).length = 0 :=
  trivial_tower_complement_length_zero T.stratum_inclusion T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem extend_sheaf_data_some (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (d : scheme_tower (s.obj s.length))
    (h : d.tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    divisor_cover_construction.try_extend_divisor s d =
      some (d.build_tower_object (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem extend_sheaf_data_none (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (d : scheme_tower (s.obj s.length))
    (h : ¬ d.tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    divisor_cover_construction.try_extend_divisor s d = none :=
  dif_neg h

theorem extend_with_invertibility_some (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (d : scheme_tower (s.obj s.length))
    (h : d.tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    divisor_cover_construction.extend_or_keep_sequence hinv s d =
      s.build_combined_tower (d.build_tower_object (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := extend_sheaf_data_some s d h
  show (match divisor_cover_construction.try_extend_divisor s d with
        | some t => s.build_combined_tower t hinv
        | none => s) = _
  rw [hr]

theorem extend_with_invertibility_none (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (d : scheme_tower (s.obj s.length))
    (h : ¬ d.tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    divisor_cover_construction.extend_or_keep_sequence hinv s d = s := by
  have hr := extend_sheaf_data_none s d h
  show (match divisor_cover_construction.try_extend_divisor s d with
        | some t => s.build_combined_tower t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def extend_scheme_def (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : torsion_data.{u} :=
  divisor_cover_construction.restrict_to_final_object S s hft extra keep

@[simp] theorem extend_scheme_obj_eq (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (extend_scheme_def S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem extend_scheme_mult_eq (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (extend_scheme_def S s hft extra keep).mult = factorial_times_lcm S.mult := rfl

@[simp] theorem extend_scheme_boundary_eq (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (extend_scheme_def S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem extend_scheme_base_eq (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (extend_scheme_def S s hft extra keep).stratum_inclusion = s.proj s.length ≫ S.stratum_inclusion := rfl

theorem recursive_step_finite_type_dim_ok (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_keep_count : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (hdim : (extend_scheme_def S s hft extra keep).dim ≤ T.dim) :
    divisor_cover_construction.conditional_resolution_step hinv T rc S s extra keep h_keep_count =
      divisor_cover_construction.extend_or_keep_sequence hinv s
        (scheme_tower.to_diagram (rc (extend_scheme_def S s hft extra keep) hdim h_keep_count).toblowup_sequence) := by
  unfold divisor_cover_construction.conditional_resolution_step
  rw [dif_pos hft]
  exact dif_pos hdim

theorem recursive_step_not_finite_type (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_keep_count : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion)) :
    divisor_cover_construction.conditional_resolution_step hinv T rc S s extra keep h_keep_count = s := by
  unfold divisor_cover_construction.conditional_resolution_step
  exact dif_neg hft

theorem recursive_step_dim_exceeded (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_keep_count : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (hdim : ¬ (extend_scheme_def S s hft extra keep).dim ≤ T.dim) :
    divisor_cover_construction.conditional_resolution_step hinv T rc S s extra keep h_keep_count = s := by
  unfold divisor_cover_construction.conditional_resolution_step
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem iterate_zero_eq (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (S : torsion_data.{u}) :
    divisor_cover_construction.recursive_boundary_sequence hinv T rc S 0 =
      trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary := rfl

theorem iterate_succ_eq (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (S : torsion_data.{u}) (j : ℕ) :
    divisor_cover_construction.recursive_boundary_sequence hinv T rc S (j + 1) =
      divisor_cover_construction.conditional_resolution_step hinv T rc S (divisor_cover_construction.recursive_boundary_sequence hinv T rc S j) [] 0 j := rfl

theorem full_construction_eq (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type) (S : torsion_data.{u})
    (H : S.scheme.IdealSheafData) :
    divisor_cover_construction.boundary_with_ideal_sheaf hinv T rc S H =
      divisor_cover_construction.conditional_resolution_step hinv T rc S
        (divisor_cover_construction.recursive_boundary_sequence hinv T rc S S.boundary.length)
        [divisor_cover_construction.final_ideal_sheaf_data (divisor_cover_construction.recursive_boundary_sequence hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end atlas_tower_lift_construction

end ideal_sheaf_smooth_resolution
