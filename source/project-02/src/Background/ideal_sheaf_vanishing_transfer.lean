import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.scheme_tower_limits
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.tower_morphism_descent
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem comap_preserves_empty_vanishing_locus {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.Surjective f] (J : B.IdealSheafData) (μ : ℕ)
    (h : ideal_sheaf_vanishing_set (J.comap f) μ = ∅) : ideal_sheaf_vanishing_set J μ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hmem : y ∈ ideal_sheaf_vanishing_set (J.comap f) μ := by
    rw [ideal_sheaf_vanishing_set_mem]
    exact le_trans ((ideal_sheaf_vanishing_set_mem J μ (f.base y)).mp hx)
      (comap_ideal_sheaf_stalk_le f J y)
  rw [h] at hmem
  simp at hmem

theorem comap_preserves_nontriviality {A B : Scheme.{u}} (f : A ⟶ B) (J : B.IdealSheafData)
    (h : J.comap f ≠ ⊤) : J ≠ ⊤ := by
  intro left_kernel_of_one_minus_eps
  apply h
  subst left_kernel_of_one_minus_eps
  simp

namespace blowup_boundary_convergence

theorem valid_induction_hypothesis.remove_top_boundary {P : ℕ → Prop} {T : torsion_data.{u}} (h : valid_induction_hypothesis P T)
    {hinv : ideal_sheaf_data_compat_class.{u}} {A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}} {B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hd : resolution_inductive_statement hinv P A B) : valid_induction_hypothesis P (divisor_cover_construction.remove_top_boundary T) := by
  refine ⟨?_, ?_, ?_, hd.good_hyp_preserved T h.valid⟩
  · have hdim := h.dim_bound
    rwa [← divisor_cover_construction.remove_top_boundary_dim T] at hdim
  · intro x
    exact h.invariant_preservation_second x
  · exact h.vanishing_set_nonempty

section

variable (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
  (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})

theorem diagram_compatibility_and_vanishing_transfer (hd : resolution_inductive_statement hinv P A B) (T : torsion_data.{u}) (h : valid_induction_hypothesis P T)
    (d : scheme_tower T.scheme) :
    (d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary ↔
      d.tower_conditions T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid)
        (atlas_tower_lift_construction.multiplicity_index T) T.boundary) ∧
    (d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary →
      ∀ i ≤ d.length,
        ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid)
            (atlas_tower_lift_construction.multiplicity_index T) i) (atlas_tower_lift_construction.multiplicity_index T) =
          ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i) T.mult) := by
  have := h.valid.charZero
  have := h.valid.smooth
  have := h.valid.locally_finite_type_13
  have h2 := hd.resolution_hypothesis_7
  unfold smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_2 at h2
  have key := h2 T.base T.scheme T.stratum_inclusion T.ideal T.mult h.valid.one_le_mult
    ⟨(ideal_sheaf_bounded_by_iff T.ideal T.mult).mpr h.invariant_preservation_second, h.vanishing_set_nonempty⟩ T.boundary d
  exact ⟨key.1, key.2.1⟩

theorem existence_of_diagram_with_factorization (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A)
    (hd : resolution_inductive_statement hinv P A B) (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) :
    ∃ (d : scheme_tower T.scheme)
      (hm : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary),
      morphism_respects_complexes
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid)
          (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid hinv
            (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).toscheme_tower.to_sphereLike
          d.to_sphereLike ∧
        apply_inverse_to_family hinv A T =
          (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary hm).to_ideal_sheaf_data := by
  obtain ⟨d0, pb_ne_zero⟩ := h_nonzero_points_sum.bounded_coefficient_condition (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : scheme_tower (divisor_cover_construction.remove_top_boundary T).scheme,
        divisor_cover_construction.derivation_transfer (divisor_cover_construction.remove_top_boundary T)
            (atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid)
            (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid)
            (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid hinv
              (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))) = some e :=
    atlas_tower_lift_construction.divisibility_implies_resolve _ _ ⟨d0, pb_ne_zero⟩
  have hpb : morphism_respects_complexes
      (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid)
      (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid hinv
        (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).toscheme_tower.to_sphereLike d.to_sphereLike :=
    atlas_tower_lift_construction.resolve_implies_divisibility _ _ hdesc
  have hm0 : d.tower_conditions (divisor_cover_construction.remove_top_boundary T).stratum_inclusion
      (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid)
      (atlas_tower_lift_construction.multiplicity_index (divisor_cover_construction.remove_top_boundary T))
      (divisor_cover_construction.remove_top_boundary T).boundary :=
    hd.tower_satisfies_condition_tower_step_data_construction (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd) d hpb
  have hm1 : d.tower_conditions T.stratum_inclusion T.ideal T.mult (divisor_cover_construction.remove_top_boundary T).boundary :=
    ((diagram_compatibility_and_vanishing_transfer hinv P A B hd (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd) d).1).mpr hm0
  have hm : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary :=
    hd.inductive_step_3 T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact atlas_tower_lift_construction.recursive_resolve_valid_lift hinv T (constant_family_selector A T) h.valid
    h.multiplicity_set_nonempty (h.remove_top_boundary hd).valid d hdesc hm

theorem empty_vanishing_implies_zero_length (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (h_dim_bound_3 : P T.dim)
    (ideal_sheaf_bounded : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅) :
    (apply_inverse_to_family hinv A T).length = 0 := by
  have h1 : divisor_cover_construction.node_preimage_positions hinv T (constant_family_selector A T) = divisor_cover_construction.construct_cover_data_divisor_cover_construction T :=
    divisor_cover_construction.valuation_empty_ideal_default hinv T (constant_family_selector A T) frame_derivative_formula hemp
  rw [apply_inverse_to_family_unfold, h1, atlas_tower_lift_construction.default_length_zero]

theorem diagram_center_support_nonempty (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A) (hd : resolution_inductive_statement hinv P A B)
    (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (hdim : P T.dim)
    (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (apply_inverse_to_family hinv A T).length) :
    (↑((apply_inverse_to_family hinv A T).center i).support :
      Set ↥((apply_inverse_to_family hinv A T).blowup_sequence_term i)).Nonempty := by
  by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · exfalso
    have hb : apply_inverse_to_family hinv A T = divisor_cover_construction.construct_cover_data_divisor_cover_construction T :=
      divisor_cover_construction.valuation_empty_ideal_default hinv T (constant_family_selector A T) frame_derivative_formula hemp
    rw [hb, atlas_tower_lift_construction.default_length_zero] at hi
    exact Nat.not_lt_zero i hi
  · have h : valid_induction_hypothesis P T := ⟨hdim, add_order_eq_n, Set.nonempty_iff_ne_empty.mpr hemp, frame_derivative_formula⟩
    obtain ⟨d, hm, hpb, heq⟩ := existence_of_diagram_with_factorization hinv P A B h_nonzero_points_sum hd T h
    have h_forall_j : ∀ j : ℕ,
        j < (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid hinv
              (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).toscheme_tower.to_sphereLike.length →
        (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd).valid hinv
              (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).toscheme_tower.to_sphereLike.center j ≠ ⊤ := by
      intro j hj
      rw [scheme_tower.to_sphereLike_length] at hj
      exact h_nonzero_points_sum.boundary_centers_not_top (divisor_cover_construction.remove_top_boundary T) (h.remove_top_boundary hd) j hj
    have center_ne_top_2 := hpb.center_ne_top_preserved_under_map h_forall_j
    rw [heq] at hi ⊢
    rw [scheme_tower.tow_eq_target] at hi ⊢
    exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mpr (center_ne_top_2 i hi)

private theorem flat_surjective_vanishing_transfer {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g) (hsurj : AlgebraicGeometry.Surjective g)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : scheme_tower X}
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (List.map (fun Z => Z.comap g) E))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (gauss_valuation_on_polynomials : ∀ i < d.length, ∃ q_expansion_image_ball,
      ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * q_expansion_image_ball = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i))
    (hres : ideal_sheaf_vanishing_set (t.ideal t.length) m = ∅) :
    ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m d.length) m = ∅ := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  have := hsurj
  have : AlgebraicGeometry.Surjective (t.pullback_map_x D t.length le_rfl) :=
    deformation_data_ideal_sheaf_smooth_resolution.pullback_map_surjective t D t.length le_rfl
  have fiber_product_construction : t.ideal t.length
      = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m t.length).comap (t.pullback_map_x D t.length le_rfl) :=
    deformation_data_ideal_sheaf_smooth_resolution.ideal_eq_comap t D gauss_valuation_on_polynomials t.length le_rfl
  have hlen : t.length = d.length := deformation_data_ideal_sheaf_smooth_resolution.length_eq_of_descent t D
  have h0 : ideal_sheaf_vanishing_set ((d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m t.length).comap (t.pullback_map_x D t.length le_rfl)) m = ∅ := by
    rw [← fiber_product_construction]
    exact hres
  have h1 := comap_preserves_empty_vanishing_locus (t.pullback_map_x D t.length le_rfl)
    (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m t.length) m h0
  rwa [hlen] at h1

theorem diagram_construction_property (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A) (hd : resolution_inductive_statement hinv P A B)
    (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (hdim : P T.dim)
    (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) :
    (apply_inverse_to_family hinv A T).terminal_ideal_is_top := by
  rw [tower_with_ideal_data.terminal_ideal_is_top_iff, tower_with_ideal_data.terminal_ideal_unfold]
  by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · have h1 : divisor_cover_construction.node_preimage_positions hinv T (constant_family_selector A T) = divisor_cover_construction.construct_cover_data_divisor_cover_construction T :=
      divisor_cover_construction.valuation_empty_ideal_default hinv T (constant_family_selector A T) frame_derivative_formula hemp
    rw [apply_inverse_to_family_unfold, h1, atlas_tower_lift_construction.default_length_zero, tower_with_ideal_data.derivation_closed_ideal_is_zero,
      hinv.smooth_comap_ideal_sheaf_sing_locus_pullback, hemp, Set.preimage_empty]
  · have h : valid_induction_hypothesis P T := ⟨hdim, add_order_eq_n, Set.nonempty_iff_ne_empty.mpr hemp, frame_derivative_formula⟩
    have h' : valid_induction_hypothesis P (divisor_cover_construction.remove_top_boundary T) := h.remove_top_boundary hd
    obtain ⟨d, hm, hpb, heq⟩ := existence_of_diagram_with_factorization hinv P A B h_nonzero_points_sum hd T h
    rw [heq]
    simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq,
      scheme_tower.tower_object_ideal_eq, scheme_tower.tower_object_length_eq]
    have hm0 : d.tower_conditions (divisor_cover_construction.remove_top_boundary T).stratum_inclusion
        (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) h'.valid)
        (atlas_tower_lift_construction.multiplicity_index (divisor_cover_construction.remove_top_boundary T))
        (divisor_cover_construction.remove_top_boundary T).boundary :=
      hd.tower_satisfies_condition_tower_step_data_construction (divisor_cover_construction.remove_top_boundary T) h' d hpb
    have htc := (diagram_compatibility_and_vanishing_transfer hinv P A B hd (divisor_cover_construction.remove_top_boundary T) h' d).2
      ((diagram_compatibility_and_vanishing_transfer hinv P A B hd (divisor_cover_construction.remove_top_boundary T) h' d).1.mpr hm0) d.length le_rfl
    have D : morphism_of_tower_data (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) h'.valid)
        (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) h'.valid hinv
          (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike := by
      rw [deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain]
      exact hpb.of_exists_comp
    have key : ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
        (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) h'.valid)
        (atlas_tower_lift_construction.multiplicity_index (divisor_cover_construction.remove_top_boundary T)) d.length)
        (atlas_tower_lift_construction.multiplicity_index (divisor_cover_construction.remove_top_boundary T)) = ∅ :=
      flat_surjective_vanishing_transfer (hd.inductive_step_2 (divisor_cover_construction.remove_top_boundary T) h')
        (hd.surjectivity_from_divisor_existence (divisor_cover_construction.remove_top_boundary T) h')
        (I := atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) h'.valid)
        (m := atlas_tower_lift_construction.multiplicity_index (divisor_cover_construction.remove_top_boundary T))
        (E := (divisor_cover_construction.remove_top_boundary T).boundary) (d := d)
        (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) h'.valid hinv
          (constant_family_selector A (divisor_cover_construction.remove_top_boundary T)))
        D hm0.exists_mth_root_in_idele_group (h_nonzero_points_sum.ideal_sheaf_construction_has_property (divisor_cover_construction.remove_top_boundary T) h')
    exact htc.symm.trans key

theorem ideal_multiplicity_bound_at_diagram_points (hd : resolution_inductive_statement hinv P A B) (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses)
    (h_dim_bound_3 : P T.dim) (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i ≤ (apply_inverse_to_family hinv A T).length)
    (x : ↥((apply_inverse_to_family hinv A T).blowup_sequence_term i)) :
    ideal_sheaf_order ((apply_inverse_to_family hinv A T).ideal i) x ≤ (T.mult : ℕ∞) :=
  hd.order_le T frame_derivative_formula add_order_eq_n (apply_inverse_to_family hinv A T) i hi x

end

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution
