import Mathlib
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions_2
import Background.boundary_pair_structure
import Background.ideal_sheaf_global_bound
import Background.ideal_closure_equivalence
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.ideal_sheaf_validity
import Background.iterated_comap_ideal_sheaf
import Background.tower_ideal_decomposition
import Background.isovariant_data_transport
import Background.boundary_support_sets
import Background.monomial_ideal_ordering
import Background.boundary_ideal_tower_data
import Background.monomial_ideal_sheaf
import Background.ideal_sheaf_construction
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

section section_start2

abbrev scaled_tower_construction (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) : torsion_data.{u} :=
  update_resolution_data T s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)

theorem valuation_bound_on_ideal_elements (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    ∀ x ∈ ideal_sheaf_vanishing_set (s.ideal s.length) T.mult,
      ideal_sheaf_order (ideal_sheaf_data_from_section T s) x ≤ ((ideal_power_exponent T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := fiber_dimension_bounded hG hT s
  intro x hx
  have h := subset_pointwise_le_sup (ideal_sheaf_data_from_section T s) hB
    (ideal_sheaf_vanishing_set (s.ideal s.length) T.mult) hx
  exact h

theorem valuation_bound_on_object_elements (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : ideal_power_nontrivial T s) :
    ∀ x : ↥(s.obj s.length),
      ideal_sheaf_order (combined_ideal_sheaf_data T s) x ≤ ((T.mult * ideal_power_exponent T s : ℕ) : ℕ∞) := by
  have hs : 1 ≤ ideal_power_exponent T s := (ideal_power_nontrivial_iff T s).mp hcont
  have hT' : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have add_order_eq_n := valuation_bound_on_ideal_elements hG hT s
  intro x
  exact (power_join_valid_and_bounded hT' hs add_order_eq_n).2 x

theorem scaled_tower_is_valid (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : ideal_power_nontrivial T s) :
    (scaled_tower_construction T s).good_hypotheses := by
  have h1 : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have boolean_component_weight : 1 ≤ ideal_power_exponent T s := (ideal_power_nontrivial_iff T s).mp hcont
  have add_order_eq_n : ∀ x ∈ ideal_sheaf_vanishing_set (s.ideal s.length) T.mult,
      ideal_sheaf_order (ideal_sheaf_data_from_section T s) x ≤ ((ideal_power_exponent T s : ℕ) : ℕ∞) :=
    valuation_bound_on_ideal_elements hG hT s
  exact (power_join_valid_and_bounded h1 boolean_component_weight add_order_eq_n).1

theorem valuation_comap_eq_to_hom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (x : ↥A) :
    ideal_sheaf_order (J.comap (eqToHom h)) x = ideal_sheaf_order J ((eqToHom h).base x) := by
  subst h
  simp

end section_start2

section Round

theorem truncation_satisfies_continuity_condition (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : ideal_power_nontrivial T s) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (apply_recursive_condition T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
            (extension_dim_bounded hG hT s _ _))).toscheme_tower.tower_conditions
      (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hs : 1 ≤ ideal_power_exponent T s := (ideal_power_nontrivial_iff T s).mp hcont
  have hT' : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have hsplit := boundary_ideal_satisfies_condition hG hT s
  have add_order_eq_n := valuation_bound_on_ideal_elements hG hT s
  exact tower_satisfies_boundary_condition hG hT' hsplit hs add_order_eq_n
    (apply_recursive_condition T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
      (extension_dim_bounded hG hT s _ _))

def truncated_tower_at_final_stage (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : ideal_power_nontrivial T s) :
    deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  scheme_tower.build_tower_object
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (apply_recursive_condition T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
          (extension_dim_bounded hG hT s _ _))).toscheme_tower
    (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length)
    (truncation_satisfies_continuity_condition hG hT A s hcont)

@[simp]
theorem truncated_tower_length_equality (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : ideal_power_nontrivial T s) :
    (truncated_tower_at_final_stage hG hT A s hcont).length =
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
        (extension_dim_bounded hG hT s _ _)).length :=
  rfl

private theorem empty_ideal_comap_iso {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (e : Y ≅ X) (J : X.IdealSheafData) (c : ℕ)
    (left_kernel_of_one_minus_eps : ideal_sheaf_vanishing_set (J.comap e.hom) c = ∅) : ideal_sheaf_vanishing_set J c = ∅ := by
  have hhom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hinv : AlgebraicGeometry.Smooth e.inv := inferInstance
  have hp : AlgebraicGeometry.Smooth (e.hom ≫ p) := inferInstance
  have hcomp : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have key := image_nonvanishing_locus_comap_subset k (e.hom ≫ p) e.inv (J.comap e.hom) c
  rw [hcomp, left_kernel_of_one_minus_eps] at key
  exact Set.image_eq_empty.mp (Set.subset_empty_iff.mp key)

theorem truncation_length_positive (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : ideal_power_nontrivial T s) :
    0 < (apply_recursive_condition T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
      (extension_dim_bounded hG hT s _ _)).length := by
  have boolean_component_weight : 1 ≤ ideal_power_exponent T s := (ideal_power_nontrivial_iff T s).mp hcont
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have h_good_hypotheses_14 : (scaled_tower_construction T s).good_hypotheses := scaled_tower_is_valid hG hT s hcont
  have h_scaled_dim_le_n : (scaled_tower_construction T s).dim ≤ n :=
    le_trans (extension_dim_bounded hG hT s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)) hdim
  have h_multiplicity_bound_2 : (scaled_tower_construction T s).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff _).mpr (valuation_bound_on_object_elements hG hT s hcont)
  have h_recursive_cond : apply_recursive_condition T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
      (extension_dim_bounded hG hT s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)) =
      A (scaled_tower_construction T s) := rfl
  rw [h_recursive_cond]
  rcases Nat.eq_zero_or_pos (A (scaled_tower_construction T s)).length with h0 | hpos
  · exfalso
    have hcz : CharZero T.base := hT.charZero
    have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.stratum_inclusion) := h_good_hypotheses_14.smooth
    have hres := (tower_with_ideal_data.terminal_ideal_is_top_iff (A (scaled_tower_construction T s))).mp
      (hspec.ideal_sheaf_construction_has_property (scaled_tower_construction T s) h_good_hypotheses_14 h_scaled_dim_le_n h_multiplicity_bound_2)
    rw [tower_with_ideal_data.terminal_ideal_unfold, h0, tower_with_ideal_data.derivation_closed_ideal_is_zero] at hres
    have hempty : ideal_sheaf_vanishing_set (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s) = ∅ :=
      empty_ideal_comap_iso (s.proj s.length ≫ T.stratum_inclusion)
        (A (scaled_tower_construction T s)).isoZero (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s) hres
    have h_pow_sup_empty := (nonvanishing_locus_pow_sup_empty_iff T.base (s.proj s.length ≫ T.stratum_inclusion)
      (ideal_sheaf_data_from_section T s) (s.ideal s.length) hm boolean_component_weight).mp hempty
    obtain ⟨bounded_by_m, h_l1_norm_height⟩ := fiber_dimension_bounded hG hT s
    have hlt := sup_val_bounded_by_max_on_set (ideal_sheaf_data_from_section T s) h_l1_norm_height
      (ideal_sheaf_vanishing_set (s.ideal s.length) T.mult) boolean_component_weight h_pow_sup_empty
    have hpi : ideal_power_exponent T s =
        bound_on_set_of_ideal_sheaf (ideal_sheaf_data_from_section T s) (ideal_sheaf_vanishing_set (s.ideal s.length) T.mult) := rfl
    rw [hpi] at hlt
    exact lt_irrefl _ hlt
  · exact hpos

theorem truncation_ideal_compatibility (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : ideal_power_nontrivial T s) :
    combined_recursive_step hinv T (restrict_to_bounded_dim T A) s =
      s.build_combined_tower (truncated_tower_at_final_stage hG hT A s hcont) hinv := by
  exact recursive_step_with_extension hinv T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s)
    (T.mult * ideal_power_exponent T s) (extension_dim_bounded hG hT s _ _)
    (truncation_satisfies_continuity_condition hG hT A s hcont)

private noncomputable def boundary_ideal_count {k : Type u} [Field k] (μ : ℕ)
    (D : isov_data_structure k) : ℕ :=
  bound_on_set_of_ideal_sheaf (decomposition_second_component D.boundary D.ideal) (ideal_sheaf_vanishing_set D.ideal μ)

private theorem boundary_ideal_count_iso_invariant {k : Type u} [Field k] (μ : ℕ)
    (D : isov_data_structure k) {A : Scheme.{u}} (h : A = D.ratio_preimage_under_embedding) :
    boundary_ideal_count μ (D.image_indices (eqToIso h)) = boundary_ideal_count μ D := by
  subst h
  exact congrArg (boundary_ideal_count μ) (isov_data_structure.transport_reflexive D)

private noncomputable def truncation_construction_ideal_sheaf_smooth_resolution (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    tower_with_ideal_data (s.proj s.length ≫ T.stratum_inclusion) (combined_ideal_sheaf_data T s)
      (T.mult * ideal_power_exponent T s) (s.boundary s.length) :=
  apply_recursive_condition T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
    (extension_dim_bounded hG hT s _ _)

private theorem truncation_ideal_eq_projection (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : ideal_power_nontrivial T s) : ∀ i : ℕ,
    (truncated_tower_at_final_stage hG hT A s hcont).ideal i
      = tower_with_ideal_data.iterated_comap_variant (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s) (s.ideal s.length)
          T.mult i := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih =>
      rw [tower_with_ideal_data.iterated_comap_variant_succ, ← ih]
      rfl

theorem truncation_multiplicity_strictly_decreases (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : ideal_power_nontrivial T s) :
    ideal_power_exponent T (combined_recursive_step hinv T (restrict_to_bounded_dim T A) s) < ideal_power_exponent T s := by
  have hs1 : 1 ≤ ideal_power_exponent T s := (ideal_power_nontrivial_iff T s).mp hcont
  have ht : 0 < (truncated_tower_at_final_stage hG hT A s hcont).length :=
    truncation_length_positive hG hspec hT hdim s hcont
  have iterated_tower_bounds_2 : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have hsplit := boundary_ideal_satisfies_condition hG hT s
  have add_order_eq_n := valuation_bound_on_ideal_elements hG hT s
  have etale_lifting_2 : (truncated_tower_at_final_stage hG hT A s hcont).boundary (truncated_tower_at_final_stage hG hT A s hcont).length
      = (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).boundary
          (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length := by
    exact chain_boundary_extraction (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s)
      (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length le_rfl
  have invariant_poly_extension : (truncated_tower_at_final_stage hG hT A s hcont).ideal (truncated_tower_at_final_stage hG hT A s hcont).length
      = tower_with_ideal_data.iterated_comap_variant (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s) (s.ideal s.length)
          T.mult (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length := by
    exact truncation_ideal_eq_projection hG hT A s hcont (truncated_tower_at_final_stage hG hT A s hcont).length
  have ideal_at_length_2 : (truncated_tower_at_final_stage hG hT A s hcont).ideal (truncated_tower_at_final_stage hG hT A s hcont).length
      = tower_with_ideal_data.iterated_comap_variant (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s)
          (update_resolution_data T s (s.ideal s.length) T.mult).ideal
          (update_resolution_data T s (s.ideal s.length) T.mult).mult
          (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length := by
    exact invariant_poly_extension
  have hempty : ideal_sheaf_vanishing_set ((truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).ideal
      (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length) (T.mult * ideal_power_exponent T s) = ∅ := by
    have hres := hspec.ideal_sheaf_construction_has_property (scaled_tower_construction T s) (scaled_tower_is_valid hG hT s hcont)
      (le_trans (extension_dim_bounded hG hT s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)) hdim)
      ((torsion_data.multiplicity_bound_iff _).mpr (valuation_bound_on_object_elements hG hT s hcont))
    have h2 := (tower_with_ideal_data.terminal_ideal_is_top_iff _).mp hres
    rw [tower_with_ideal_data.terminal_ideal_unfold] at h2
    exact h2
  have h_finite_family := boundary_valuation_strict_bound hG iterated_tower_bounds_2 hsplit hs1 add_order_eq_n
    (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s) hempty
  have hlt : ∀ x ∈ ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s)
        (s.ideal s.length) T.mult (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length) T.mult,
      ideal_sheaf_order (tower_with_ideal_data.tower_n_part (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s)
        (ideal_sheaf_data_from_section T s) (ideal_power_exponent T s)
        (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length) x
        < ((ideal_power_exponent T s : ℕ) : ℕ∞) := by
    exact h_finite_family
  have homogeneous_submodule_as_span := (tower_ideal_decomposition hG iterated_tower_bounds_2 hsplit hs1 add_order_eq_n (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s)
    (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length le_rfl).2.1
  have lin_indep_bound : factorization_with_support_condition
      ((truncated_tower_at_final_stage hG hT A s hcont).boundary (truncated_tower_at_final_stage hG hT A s hcont).length)
      ((truncated_tower_at_final_stage hG hT A s hcont).ideal (truncated_tower_at_final_stage hG hT A s hcont).length)
      (tower_with_ideal_data.tower_m_part (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s)
        (decomposition_first_component (s.boundary s.length) (s.ideal s.length)) T.mult (ideal_power_exponent T s)
        (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length)
      (tower_with_ideal_data.tower_n_part (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s) (ideal_sheaf_data_from_section T s)
        (ideal_power_exponent T s) (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length) := by
    rw [etale_lifting_2, ideal_at_length_2]
    exact homogeneous_submodule_as_span
  have hT' := extend_validity_preserved hG iterated_tower_bounds_2 (truncated_tower_at_final_stage hG hT A s hcont)
  have h_unique_pair := hG.unique_pair_from_relation _ hT' _ _ lin_indep_bound
  have hNM : decomposition_second_component
      ((truncated_tower_at_final_stage hG hT A s hcont).boundary (truncated_tower_at_final_stage hG hT A s hcont).length)
      ((truncated_tower_at_final_stage hG hT A s hcont).ideal (truncated_tower_at_final_stage hG hT A s hcont).length)
      = tower_with_ideal_data.tower_n_part (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s) (ideal_sheaf_data_from_section T s)
          (ideal_power_exponent T s) (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length := by
    exact h_unique_pair
  obtain ⟨bounded_by_m, h_l1_norm_height⟩ := fiber_dimension_bounded hG iterated_tower_bounds_2 (truncated_tower_at_final_stage hG hT A s hcont)
  have h_lift_consistency : ∀ x : ↥((truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).blowup_sequence_term
        (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length),
      ideal_sheaf_order (tower_with_ideal_data.tower_n_part (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s)
        (ideal_sheaf_data_from_section T s) (ideal_power_exponent T s)
        (truncation_construction_ideal_sheaf_smooth_resolution hG hT A s).length) x ≤ (bounded_by_m : ℕ∞) := by
    intro x
    have h0 : ideal_sheaf_order (decomposition_second_component
        ((truncated_tower_at_final_stage hG hT A s hcont).boundary (truncated_tower_at_final_stage hG hT A s hcont).length)
        ((truncated_tower_at_final_stage hG hT A s hcont).ideal (truncated_tower_at_final_stage hG hT A s hcont).length)) x
          ≤ (bounded_by_m : ℕ∞) := h_l1_norm_height x
    rw [hNM] at h0
    exact h0
  have key : ideal_power_exponent T (s.build_combined_tower (truncated_tower_at_final_stage hG hT A s hcont) hinv)
      = boundary_ideal_count T.mult
        ((truncated_tower_at_final_stage hG hT A s hcont).tower_step_to_data (truncated_tower_at_final_stage hG hT A s hcont).length) := by
    have h1 : ideal_power_exponent T (s.build_combined_tower (truncated_tower_at_final_stage hG hT A s hcont) hinv)
        = boundary_ideal_count T.mult ((s.build_combined_tower (truncated_tower_at_final_stage hG hT A s hcont) hinv).tower_step_to_data
            (s.build_combined_tower (truncated_tower_at_final_stage hG hT A s hcont) hinv).length) := rfl
    rw [h1, deformation_data_ideal_sheaf_smooth_resolution.concat_step_at_end s (truncated_tower_at_final_stage hG hT A s hcont) hinv ht]
    exact boundary_ideal_count_iso_invariant T.mult
      ((truncated_tower_at_final_stage hG hT A s hcont).tower_step_to_data (truncated_tower_at_final_stage hG hT A s hcont).length) _
  rw [truncation_ideal_compatibility hG hinv hT A s hcont, key]
  show bound_on_set_of_ideal_sheaf (decomposition_second_component
      ((truncated_tower_at_final_stage hG hT A s hcont).boundary (truncated_tower_at_final_stage hG hT A s hcont).length)
      ((truncated_tower_at_final_stage hG hT A s hcont).ideal (truncated_tower_at_final_stage hG hT A s hcont).length))
      (ideal_sheaf_vanishing_set ((truncated_tower_at_final_stage hG hT A s hcont).ideal (truncated_tower_at_final_stage hG hT A s hcont).length)
        T.mult) < ideal_power_exponent T s
  rw [hNM, invariant_poly_extension]
  exact sup_val_bounded_by_max_on_set _ h_lift_consistency _ hs1 hlt

private theorem comap_ideal_sheaf_support_nonempty {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (h : (J.support : Set ↥Y).Nonempty) :
    ((J.comap e.hom).support : Set ↥X).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv y, ?_⟩
  have hy2 : e.hom (e.inv y) ∈ J.support := by
    rw [Scheme.inv_hom_apply]
    exact hy
  exact (comap_ideal_sheaf_support e.hom J (e.inv y)).mpr hy2

private theorem multiplicity_ge_two_implies_well_founded {k : Type u} [Field k] {μ : ℕ}
    (hμ : 2 ≤ μ) : transport_invariant (fun D : isov_data_structure.{u} k => has_nonempty_center_and_certificate μ D) := by
  intro D A e hD
  exact ⟨comap_ideal_sheaf_support_nonempty e D.center hD.center_nonempty,
    ideal_sheaf_relation.ideal_sheaf_condition_via_multiplicity_bound _ _ _ _ _ _ hμ⟩

theorem truncation_preserves_measure_property (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : ideal_power_nontrivial T s)
    (hm : 2 ≤ T.mult) (hs : ∀ i < s.length, has_nonempty_center_and_certificate T.mult (s.tower_step_to_data i)) (i : ℕ)
    (hi : i < (combined_recursive_step hinv T (restrict_to_bounded_dim T A) s).length) :
    has_nonempty_center_and_certificate T.mult ((combined_recursive_step hinv T (restrict_to_bounded_dim T A) s).tower_step_to_data i) := by
  have complex_sign_to_zmod2 : (scaled_tower_construction T s).good_hypotheses := scaled_tower_is_valid hG hT s hcont
  have hd : (scaled_tower_construction T s).dim ≤ n :=
    le_trans (extension_dim_bounded hG hT s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)) hdim
  have h_approximation_3 : (scaled_tower_construction T s).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff (scaled_tower_construction T s)).mpr
      (valuation_bound_on_object_elements hG hT s hcont)
  have ht : ∀ j < (truncated_tower_at_final_stage hG hT A s hcont).length,
      has_nonempty_center_and_certificate T.mult ((truncated_tower_at_final_stage hG hT A s hcont).tower_step_to_data j) := by
    intro j hj
    exact ⟨hspec.center_nonempty (scaled_tower_construction T s) complex_sign_to_zmod2 hd h_approximation_3 j hj,
      ideal_sheaf_relation.ideal_sheaf_condition_via_multiplicity_bound _ _ _ _ _ _ hm⟩
  rw [truncation_ideal_compatibility hG hinv hT A s hcont] at hi ⊢
  exact deformation_data_ideal_sheaf_smooth_resolution.concat_preserves_transport_invariant s (truncated_tower_at_final_stage hG hT A s hcont) hinv
    (fun D => has_nonempty_center_and_certificate T.mult D) (multiplicity_ge_two_implies_well_founded hm) hs ht i hi

end Round

section Loop

theorem continuity_of_truncation_implies_continuity_of_original (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → S.tower_data_type)
    (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (f : ℕ)
    (h : ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T rc s₀ f)) : ideal_power_nontrivial T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rwa [ideal_sheaf_dual_seq_zero_eq_initial] at h
  | succ n ih =>
      intro h
      by_cases hc : ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T rc s₀ n)
      · exact ih hc
      · rw [ideal_sheaf_dual_seq_succ_when_inactive hinv T rc s₀ n hc] at h
        exact ih h

theorem multiplicity_at_least_two (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    (hcont : ideal_power_nontrivial T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) : 2 ≤ T.mult := by
  have boolean_component_weight : 1 ≤ ideal_power_exponent T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) :=
    (ideal_power_nontrivial_iff T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))).mp hcont
  obtain ⟨bounded_by_m, h_l1_norm_height⟩ := fiber_dimension_bounded hG hT (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))
  have hlt : bound_on_set_of_ideal_sheaf (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)))
      (ideal_sheaf_vanishing_set ((resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).ideal
        (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).length) T.mult) < T.mult :=
    sup_val_bounded_by_max_on_set (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) h_l1_norm_height
      (ideal_sheaf_vanishing_set ((resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).ideal
        (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).length) T.mult) hT.one_le_mult
      (fun x _ => last_element_multiplicity_strictly_bounded hG hinv hspec hT hdim x)
  have hpi : ideal_power_exponent T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) =
      bound_on_set_of_ideal_sheaf (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)))
        (ideal_sheaf_vanishing_set ((resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).ideal
          (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).length) T.mult) := rfl
  rw [← hpi] at hlt
  omega

theorem truncation_multiplicity_plus_f_bounded (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (f : ℕ)
    (h : ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s₀ f)) :
    ideal_power_exponent T (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s₀ f) + f ≤ ideal_power_exponent T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rw [ideal_sheaf_dual_seq_zero_eq_initial]
      omega
  | succ m ih =>
      intro h
      by_cases hc : ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s₀ m)
      · have reduce_polynomial_identity_to_S := ideal_sheaf_dual_seq_succ_when_active hinv T (restrict_to_bounded_dim T A) s₀ m hc
        have hlt : ideal_power_exponent T (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s₀ (m + 1)) <
            ideal_power_exponent T (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s₀ m) := by
          rw [reduce_polynomial_identity_to_S]
          exact truncation_multiplicity_strictly_decreases hG hinv hspec hT hdim
            (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s₀ m) hc
        have ih_result_4 := ih hc
        omega
      · exfalso
        rw [ideal_sheaf_dual_seq_succ_when_inactive hinv T (restrict_to_bounded_dim T A) s₀ m hc] at h
        exact hc h

theorem iterated_truncation_preserves_measure_property (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (f : ℕ) (i : ℕ)
    (hi : i <
      (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) f).length) :
    has_nonempty_center_and_certificate T.mult
      ((iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) f).tower_step_to_data i) := by
  revert i
  induction f with
  | zero =>
      intro i hi
      rw [ideal_sheaf_dual_seq_zero_eq_initial] at hi ⊢
      exact multiplicity_bound_in_maximal_chain hG hinv hspec hT hdim i hi
  | succ m ih =>
      intro i hi
      by_cases hc : ideal_power_nontrivial T
          (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
      · have neg_v_cont_on : ideal_power_nontrivial T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) :=
          continuity_of_truncation_implies_continuity_of_original hinv T (restrict_to_bounded_dim T A)
            (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m hc
        have hm : 2 ≤ T.mult :=
          multiplicity_at_least_two hG hinv hspec hT hdim neg_v_cont_on
        rw [ideal_sheaf_dual_seq_succ_when_active hinv T (restrict_to_bounded_dim T A)
          (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m hc] at hi ⊢
        exact truncation_preserves_measure_property hG hinv hspec hT hdim
          (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m) hc hm
          (fun j hj => ih j hj) i hi
      · rw [ideal_sheaf_dual_seq_succ_when_inactive hinv T (restrict_to_bounded_dim T A)
          (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m hc] at hi ⊢
        exact ih i hi

theorem base_truncation_not_continuous (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) :
    ¬ ideal_power_nontrivial T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)) := by
  intro h
  rw [ideal_sheaf_dual_reaches_stabilization hinv T (restrict_to_bounded_dim T A)] at h
  have hle := truncation_multiplicity_plus_f_bounded hG hinv hspec hT hdim
    (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) (ideal_power_exponent T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) + 1) h
  omega

theorem base_truncation_components_satisfy_measure (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) :
    has_nonempty_center_and_certificate T.mult ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).tower_step_to_data i) := by
  rw [ideal_sheaf_dual_reaches_stabilization hinv T (restrict_to_bounded_dim T A)] at hi ⊢
  exact iterated_truncation_preserves_measure_property hG hinv hspec hT hdim
    (ideal_power_exponent T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) + 1) i hi

theorem mult_section_vanishes_on_ideal_power (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) :
    ∀ x ∈ ideal_sheaf_vanishing_set ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal
        (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult,
      ideal_sheaf_order (ideal_sheaf_data_from_section T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))) x = 0 := by
  have hnc := base_truncation_not_continuous hG hinv hspec hT hdim
  have house_zero_eq_zero_house_function_and_theta_polynomials : ideal_power_exponent T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)) = 0 := by
    by_contra kernel_nonzero
    exact hnc ((ideal_power_nontrivial_iff T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))).mpr
      (Nat.one_le_iff_ne_zero.mpr kernel_nonzero))
  obtain ⟨bounded_by_m, h_l1_norm_height⟩ := fiber_dimension_bounded hG hT (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))
  have hpi : ideal_power_exponent T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)) =
      bound_on_set_of_ideal_sheaf (ideal_sheaf_data_from_section T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)))
        (ideal_sheaf_vanishing_set ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal
          (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult) := rfl
  rw [hpi] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact (sup_val_eq_zero_iff_pointwise_zero (ideal_sheaf_data_from_section T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))) h_l1_norm_height
    (ideal_sheaf_vanishing_set ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal
      (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult)).mp house_zero_eq_zero_house_function_and_theta_polynomials

private theorem foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_smooth_resolution_2 {X : Scheme.{u}} (m : ℕ)
    (g : Fin m → X.IdealSheafData) :
    (List.ofFn g).foldr (· * ·) ⊤ = ∏ i, g i := by
  induction m with
  | zero =>
      have h1 : List.ofFn g = [] := by simp
      rw [h1, List.foldr_nil, Fin.prod_univ_zero]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ p ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

theorem ideal_power_membership_under_dim_bound (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) :
    ideal_sheaf_list_equivalence.valid_triple
      (update_resolution_data T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))
        ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult) := by
  refine ⟨extend_validity_preserved hG hT (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)), ?_⟩
  intro x hx
  have hx' : x ∈ ideal_sheaf_vanishing_set ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal
      (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult := hx
  have house_zero_eq_zero_house_function_and_theta_polynomials := mult_section_vanishes_on_ideal_power hG hinv hspec hT hdim x hx'
  obtain ⟨U, e, hxU, hU⟩ :=
    (boundary_ideal_satisfies_condition hG hT
      (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))).decomposition_local_product_form house_zero_eq_zero_house_function_and_theta_polynomials
  exact ⟨U, hxU, e, hU.trans (foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_smooth_resolution_2 _ _).symm⟩

end Loop

end ideal_sheaf_smooth_resolution

end
