import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.koszul_transition_maps
import Background.scheme_tower_limits
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_restriction_3
import Background.surjectivity_divisor_map
import Background.ideal_sheaf_pullback_iso
import Background.divisor_cover_construction
import Background.ideal_sheaf_vanishing_transfer
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.scheme_cover_open_immersion
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem morphism_respects_complexes.specialization_congr_morphism {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : blowup_sequence X'} {s : blowup_sequence X} (h : morphism_respects_complexes g t s) (hg : g = g') :
    morphism_respects_complexes g' t s := by
  subst hg
  exact h

theorem morphism_respects_complexes.specialization_congr_source {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : blowup_sequence X'} {s : blowup_sequence X} (h : morphism_respects_complexes g t s) (ht : t = t') :
    morphism_respects_complexes g t' s := by
  subst ht
  exact h

theorem morphism_respects_complexes.specialization_congr_target {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : blowup_sequence X'} {s s' : blowup_sequence X} (h : morphism_respects_complexes g t s) (hs : s = s') :
    morphism_respects_complexes g t s' := by
  subst hs
  exact h

theorem morphism_respects_complexes.specialization_composition_flat {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : blowup_sequence Q} {s : blowup_sequence X}
    (hu : morphism_respects_complexes (φ ≫ h) u s) :
    morphism_respects_complexes φ u (s.pullback_koszul_complex h) := by
  have ht : morphism_respects_complexes h (s.pullback_koszul_complex h) s :=
    pullback_sequence_relation s h
  have hw : morphism_respects_complexes φ ((s.pullback_koszul_complex h).pullback_koszul_complex φ) (s.pullback_koszul_complex h) :=
    pullback_sequence_relation (s.pullback_koszul_complex h) φ
  have hwc : morphism_respects_complexes (φ ≫ h) ((s.pullback_koszul_complex h).pullback_koszul_complex φ) s := hw.comp ht
  exact hw.tower_morphism_iso_source (hwc.unique_2 hu)

theorem comap_ideal_sheaf_surjective_neq_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h left_kernel_of_one_minus_eps
    apply h
    rw [left_kernel_of_one_minus_eps, htop]
  · intro left_kernel_of_one_minus_eps h
    apply left_kernel_of_one_minus_eps
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace blowup_boundary_convergence

theorem ideal_sheaf_data_transport_single {T₁ T₂ : torsion_data.{u}} (hT : T₁ = T₂)
    (h_locally_finite_type_4 : AlgebraicGeometry.LocallyOfFiniteType T₁.stratum_inclusion)
    (h_finite_type : AlgebraicGeometry.LocallyOfFiniteType T₂.stratum_inclusion)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := h_finite_type;
      ideal_sheaf_local_covering_condition T₂.base T₂.stratum_inclusion T₂.ideal T₂.mult H₂) :
    haveI := h_locally_finite_type_4;
      ideal_sheaf_local_covering_condition T₁.base T₁.stratum_inclusion T₁.ideal T₁.mult H₁ := by
  subst hT
  have h_nonneg_12 : H₁ = H₂ := eq_of_heq hH
  subst h_nonneg_12
  exact h

theorem ideal_sheaf_data_transport_list {T₁ T₂ : torsion_data.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : tale_covering_condition T₂.stratum_inclusion L₂) :
    tale_covering_condition T₁.stratum_inclusion L₁ := by
  subst hT
  have h_measure_bound_4 : L₁ = L₂ := eq_of_heq hL
  subst h_measure_bound_4
  exact h

theorem smooth_comap_ideal_empty (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ideal_sheaf_vanishing_set (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases frame_derivative_formula
    assumption
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
    cases frame_derivative_formula
    assumption
  rw [smooth_comap_ideal_sheaf_sing_locus_pullback T.base T.stratum_inclusion h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem blowup_dim_bounded (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u})
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).dim ≤ S.dim :=
  h_nonzero_points_sum.resolution_hypothesis_5 S hV s.to_ideal_sheaf_data s.length le_rfl

private theorem independent_of_ambient_dim_blowup_boundary_convergence_2 (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u})
    (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T₁ T₂ : torsion_data.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses) (hS : S.dim ≤ T₁.dim)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep h_keep_count : ℕ) :
    divisor_cover_construction.conditional_resolution_step hinv T₁ (constant_family_selector A T₁) S s extra keep h_keep_count =
      divisor_cover_construction.conditional_resolution_step hinv T₂ (constant_family_selector A T₂) S s extra keep h_keep_count := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion)
  · have h1 : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (blowup_dim_bounded h_nonzero_points_sum S hV s hft extra keep) hS
    exact (atlas_tower_lift_construction.recursive_step_finite_type_dim_ok hinv T₁ (constant_family_selector A T₁) S s extra keep h_keep_count
        hft h1).trans
      (atlas_tower_lift_construction.recursive_step_finite_type_dim_ok hinv T₂ (constant_family_selector A T₂) S s extra keep h_keep_count
        hft (le_trans h1 hdim)).symm
  · exact (atlas_tower_lift_construction.recursive_step_not_finite_type hinv T₁ (constant_family_selector A T₁) S s extra
        keep h_keep_count hft).trans
      (atlas_tower_lift_construction.recursive_step_not_finite_type hinv T₂ (constant_family_selector A T₂) S s extra
        keep h_keep_count hft).symm

private theorem independent_of_ambient_dim_blowup_boundary_convergence_3 (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u})
    (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T₁ T₂ : torsion_data.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    divisor_cover_construction.recursive_boundary_sequence hinv T₁ (constant_family_selector A T₁) S j =
      divisor_cover_construction.recursive_boundary_sequence hinv T₂ (constant_family_selector A T₂) S j := by
  induction j with
  | zero =>
    rw [atlas_tower_lift_construction.iterate_zero_eq hinv T₁ (constant_family_selector A T₁) S,
      atlas_tower_lift_construction.iterate_zero_eq hinv T₂ (constant_family_selector A T₂) S]
  | succ n ih =>
    rw [atlas_tower_lift_construction.iterate_succ_eq hinv T₁ (constant_family_selector A T₁) S n,
      atlas_tower_lift_construction.iterate_succ_eq hinv T₂ (constant_family_selector A T₂) S n, ih]
    exact independent_of_ambient_dim_blowup_boundary_convergence_2 h_nonzero_points_sum hinv A T₁ T₂ hdim S hV hS
      (divisor_cover_construction.recursive_boundary_sequence hinv T₂ (constant_family_selector A T₂) S n) [] 0 n

theorem independent_of_ambient_dim_blowup_boundary_convergence_4 (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u})
    (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T₁ T₂ : torsion_data.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    divisor_cover_construction.boundary_with_ideal_sheaf hinv T₁ (constant_family_selector A T₁) S H =
      divisor_cover_construction.boundary_with_ideal_sheaf hinv T₂ (constant_family_selector A T₂) S H := by
  rw [atlas_tower_lift_construction.full_construction_eq hinv T₁ (constant_family_selector A T₁) S H,
    atlas_tower_lift_construction.full_construction_eq hinv T₂ (constant_family_selector A T₂) S H,
    independent_of_ambient_dim_blowup_boundary_convergence_3 h_nonzero_points_sum hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact independent_of_ambient_dim_blowup_boundary_convergence_2 h_nonzero_points_sum hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem heq_under_scheme_eq (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → ℕ → S.tower_data_type)
    {S₁ S₂ : torsion_data.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (divisor_cover_construction.boundary_with_ideal_sheaf hinv T rc S₁ H₁).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T rc S₂ H₂).to_ideal_sheaf_data.toblowup_sequence := by
  subst hS
  have h_nonneg_12 : H₁ = H₂ := eq_of_heq hH
  subst h_nonneg_12
  exact HEq.refl _

def boundary_condition_prop (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop :=
  ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) (d : scheme_tower T.scheme),
    morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_sphereLike d.to_sphereLike →
      d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary

def surjective_flat_prop (P : ℕ → Prop) : Prop :=
  ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T),
    AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism T h.valid) ∧
      AlgebraicGeometry.Flat (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)

def preserved_prop : Prop :=
  ∀ T : torsion_data.{u}, T.good_hypotheses → (divisor_cover_construction.remove_top_boundary T).good_hypotheses

def boundary_transfer_prop_blowup_boundary_convergence : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ d : scheme_tower T.scheme,
    d.tower_conditions T.stratum_inclusion T.ideal T.mult (divisor_cover_construction.remove_top_boundary T).boundary →
      d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary

theorem hd_implies_boundary_condition {hinv : ideal_sheaf_data_compat_class.{u}} {P : ℕ → Prop}
    {A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}} {B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hd : resolution_inductive_statement hinv P A B) : boundary_condition_prop hinv P A := by
  intro T h d hpb
  have hm : d.tower_conditions T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid)
      (atlas_tower_lift_construction.multiplicity_index T) T.boundary := hd.tower_satisfies_condition_tower_step_data_construction T h d hpb
  exact ((diagram_compatibility_and_vanishing_transfer hinv P A B hd T h d).1).mpr hm

theorem hd_implies_surjective_flat {hinv : ideal_sheaf_data_compat_class.{u}} {P : ℕ → Prop}
    {A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}} {B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hd : resolution_inductive_statement hinv P A B) : surjective_flat_prop.{u} P := by
  intro T h
  exact ⟨hd.surjectivity_from_divisor_existence T h, hd.inductive_step_2 T h⟩

theorem hd_implies_preserved {hinv : ideal_sheaf_data_compat_class.{u}} {P : ℕ → Prop}
    {A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}} {B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hd : resolution_inductive_statement hinv P A B) : preserved_prop.{u} := by
  intro T hT
  exact hd.good_hyp_preserved T hT

theorem hd_implies_boundary_transfer {hinv : ideal_sheaf_data_compat_class.{u}} {P : ℕ → Prop}
    {A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}} {B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hd : resolution_inductive_statement hinv P A B) : boundary_transfer_prop_blowup_boundary_convergence.{u} := by
  intro T frame_derivative_formula d hm
  exact hd.inductive_step_3 T frame_derivative_formula d T.ideal T.mult hm

theorem valid_induction_hypothesis.ideal_sheaf_data_top_eq_top {P : ℕ → Prop} {T : torsion_data.{u}} (h : valid_induction_hypothesis P T)
    (htv : preserved_prop.{u}) : valid_induction_hypothesis P (divisor_cover_construction.remove_top_boundary T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.dim_bound
  · exact h.invariant_preservation_second
  · exact h.vanishing_set_nonempty

theorem existence_of_compatible_divisor {hinv : ideal_sheaf_data_compat_class.{u}} {P : ℕ → Prop}
    {A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A)
    (hdesc : boundary_condition_prop hinv P A) (htv : preserved_prop.{u}) (htm : boundary_transfer_prop_blowup_boundary_convergence.{u})
    (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) :
    ∃ d : scheme_tower T.scheme,
      morphism_respects_complexes
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv).valid)
          (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv).valid hinv
            (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).to_sphereLike d.to_sphereLike ∧
        (apply_inverse_to_family hinv A T).toblowup_sequence = d.to_sphereLike := by
  obtain ⟨d0, moller_character_formula⟩ := h_nonzero_points_sum.bounded_coefficient_condition (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv)
  obtain ⟨d, h_witness_70⟩ :=
    atlas_tower_lift_construction.divisibility_implies_resolve
      (T := divisor_cover_construction.remove_top_boundary T)
      (S := atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv).valid)
      (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv).valid)
      (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv).valid hinv
        (constant_family_selector A (divisor_cover_construction.remove_top_boundary T)))
      ⟨d0, moller_character_formula⟩
  have hpb : morphism_respects_complexes
      (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv).valid)
      (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv).valid hinv
        (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).to_sphereLike d.to_sphereLike :=
    atlas_tower_lift_construction.resolve_implies_divisibility _ _ h_witness_70
  have hm0 : d.tower_conditions (divisor_cover_construction.remove_top_boundary T).stratum_inclusion (divisor_cover_construction.remove_top_boundary T).ideal
      (divisor_cover_construction.remove_top_boundary T).mult (divisor_cover_construction.remove_top_boundary T).boundary :=
    hdesc (divisor_cover_construction.remove_top_boundary T) (h.ideal_sheaf_data_top_eq_top htv) d hpb
  have hm : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [apply_inverse_to_family_unfold,
    atlas_tower_lift_construction.recursive_resolve_via_subproblem hinv T (constant_family_selector A T) h.valid h.multiplicity_set_nonempty
      (h.ideal_sheaf_data_top_eq_top htv).valid d h_witness_70]
  exact atlas_tower_lift_construction.resolve_valid_underlying T d hm

theorem scheme_morphism_factorization_via_equality (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) {T₁ T₂ : torsion_data.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.good_hypotheses) (hv₂ : T₂.good_hypotheses) (d : scheme_tower T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : blowup_sequence Z)
    (asymptotic_coefficient_limit : ∀ e : scheme_tower T₂.scheme,
      morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T₂ hv₂)
          (atlas_tower_lift_construction.pullback_state T₂ hv₂ hinv (constant_family_selector A T₂)).to_sphereLike e.to_sphereLike →
        morphism_respects_complexes ψ e.to_sphereLike w)
    (hd : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T₁ hv₁)
      (atlas_tower_lift_construction.pullback_state T₁ hv₁ hinv (constant_family_selector A T₁)).to_sphereLike d.to_sphereLike) :
    morphism_respects_complexes (eqToHom (congrArg torsion_data.scheme hT) ≫ ψ) d.to_sphereLike w := by
  cases hT
  have h : morphism_respects_complexes ψ d.to_sphereLike w := asymptotic_coefficient_limit d hd
  refine h.specialization_congr_morphism ?_
  simp

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution

end
