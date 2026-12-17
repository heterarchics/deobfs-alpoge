import Mathlib
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.irreducible_topology_properties
import Background.ideal_sheaf_valuation
import Background.ideal_sheaf_conditions_2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer

structure irreducible_closed_with_generic_point (W : Scheme.{u}) where
  S : Set ↥W
  exists_measurable : ↥W
  pt : ↥W
  is_closed_set_2 : IsClosed S
  is_irreducible_2 : IsIrreducible S
  generic_point : IsGenericPoint exists_measurable S
  pt_in_set : pt ∈ S

structure valuation_axioms_open_immersion_smooth_transfer_3 (V : ideal_sheaf_data_for_all_schemes.{u}) : Prop where
  valuation_axiom_3 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), ideal_sheaf_order (V W T) x = 1
  valuation_axioms : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p)
  field_char_zero : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      ideal_sheaf_smooth_over_field (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((V W T).subschemeι ≫ p) →
        Smooth ((V H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p)))
  valuation_axiom_9 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      Smooth ((V U.toScheme S).subschemeι ≫ (U.ι ≫ p))

def no_generic_point_in_support (V : ideal_sheaf_data_for_all_schemes.{u}) {k : Type u} [Field k] [CharZero k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∀ C : irreducible_closed_with_generic_point W, Smooth p → m = 1 →
    Smooth ((V W ⟨C.S, C.is_closed_set_2⟩).subschemeι ≫ p) →
    (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S) →
    C.exists_measurable ∉ (Z.support : Set ↥W) →
    Disjoint C.S Mem →
    (∀ x ∈ C.S, ideal_sheaf_agree_at_point I (V W ⟨C.S, C.is_closed_set_2⟩) x) →
    C.pt ∈ (Z.support : Set ↥W) → False

theorem support_contains_valuation_set {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (W : Scheme.{u}) (N : W.IdealSheafData) (T : Set ↥W) (hT : IsClosed T)
    (h_log_height_bound_16 : ∀ x ∈ T, ideal_sheaf_agree_at_point N (V W ⟨T, hT⟩) x) :
    T ⊆ (N.support : Set ↥W) := by
  intro x hx
  rw [agree_implies_same_support hV (h_log_height_bound_16 x hx), hV.closed_set_prop W ⟨T, hT⟩]
  exact hx

private theorem irreducible_components_pullback {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (W : Scheme.{u}) (U : W.Opens) (T : Set ↥W) (hT : IsClosed T)
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T) :
    ∀ E ∈ irreducibleComponents ↥(U.toScheme), ¬ E ⊆ U.ι.base ⁻¹' T := by
  intro E hE hsub
  have h_irreducible_4 : IsIrreducible E := hE.1
  have hrange := hV.range_ι W U
  have hcont : Continuous ⇑U.ι.base := (hV.is_embedding W U).continuous
  have param_in_u : ∀ y : ↥(U.toScheme), U.ι.base y ∈ (U : Set ↥W) := by
    intro y
    rw [← hrange]
    exact Set.mem_range_self y
  obtain ⟨residual_vector, hy0⟩ := h_irreducible_4.nonempty
  have h_zero_locus_prop : IsIrreducible (U.ι.base '' E) := h_irreducible_4.image _ hcont.continuousOn
  obtain ⟨zero_locus_homogeneous_zero_locus, poly_closure_bound, h_free_eval, closure_data⟩ :=
    exists_preirreducible (closure (U.ι.base '' E)) h_zero_locus_prop.closure.2
  have h_irreducible : IsIrreducible zero_locus_homogeneous_zero_locus := ⟨h_zero_locus_prop.closure.1.mono h_free_eval, poly_closure_bound⟩
  have z_in_weight_le_submodule : zero_locus_homogeneous_zero_locus ∈ irreducibleComponents ↥W :=
    ⟨h_irreducible, fun u hu h_mem_z_2 => (closure_data u hu.2 h_mem_z_2).le⟩
  have h_indep_9 : E ⊆ U.ι.base ⁻¹' zero_locus_homogeneous_zero_locus := by
    intro y hy
    exact h_free_eval (subset_closure ⟨y, hy, rfl⟩)
  have hZU : (zero_locus_homogeneous_zero_locus ∩ (U : Set ↥W)).Nonempty := ⟨U.ι.base residual_vector, h_indep_9 hy0, param_in_u residual_vector⟩
  have irreducible_intersection : IsIrreducible (zero_locus_homogeneous_zero_locus ∩ (U : Set ↥W)) :=
    ideal_sheaf_smooth_resolution.irreducible_open_intersection h_irreducible (hV.opens_is_open W U) hZU
  have h_subset_range : (zero_locus_homogeneous_zero_locus ∩ (U : Set ↥W)) ⊆ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact Set.inter_subset_right
  have hPirr : IsIrreducible (U.ι.base ⁻¹' (zero_locus_homogeneous_zero_locus ∩ (U : Set ↥W))) :=
    ideal_sheaf_smooth_resolution.isEmbedding_preimage_irreducible (hV.is_embedding W U) irreducible_intersection h_subset_range
  have h_poly_decomp_2 : U.ι.base ⁻¹' (zero_locus_homogeneous_zero_locus ∩ (U : Set ↥W)) = U.ι.base ⁻¹' zero_locus_homogeneous_zero_locus := by
    ext y
    constructor
    · intro hy
      exact hy.1
    · intro hy
      exact ⟨hy, param_in_u y⟩
  rw [h_poly_decomp_2] at hPirr
  have h_one_le_prod : U.ι.base ⁻¹' zero_locus_homogeneous_zero_locus ⊆ E := hE.2 hPirr h_indep_9
  have hZT : zero_locus_homogeneous_zero_locus ∩ (U : Set ↥W) ⊆ T := by
    rintro x ⟨h_is_integral_27, hxU⟩
    rw [← hrange] at hxU
    obtain ⟨y, rfl⟩ := hxU
    exact hsub (h_one_le_prod h_is_integral_27)
  have h_in_closure_2 : IsClosed zero_locus_homogeneous_zero_locus := isClosed_of_mem_irreducibleComponents zero_locus_homogeneous_zero_locus z_in_weight_le_submodule
  refine hcomp zero_locus_homogeneous_zero_locus z_in_weight_le_submodule ?_
  rw [← ideal_sheaf_smooth_resolution.closure_irreducible_closed_open_intersection h_in_closure_2 h_irreducible (hV.opens_is_open W U) hZU]
  exact closure_minimal hZT hT

private theorem valuation_value_one_on_component {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (hG : valuation_axioms_open_immersion_smooth_transfer_3 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} (C : irreducible_closed_with_generic_point W)
    (hp : Smooth p)
    (eval_homogeneous_scaling_integral_nullstellensatz : Smooth ((V W ⟨C.S, C.is_closed_set_2⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (h_log_height_bound_16 : ∀ x ∈ C.S, ideal_sheaf_agree_at_point I (V W ⟨C.S, C.is_closed_set_2⟩) x)
    {x : ↥W} (hx : x ∈ C.S) : ideal_sheaf_order I x = 1 := by
  rw [hV.valuation_axiom_4 W I (V W ⟨C.S, C.is_closed_set_2⟩) x (h_log_height_bound_16 x hx)]
  exact hG.valuation_axiom_3 k W p hp ⟨C.S, C.is_closed_set_2⟩ C.is_irreducible_2 eval_homogeneous_scaling_integral_nullstellensatz hcomp x hx

theorem contradiction_from_local_smoothness_data {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (hG : valuation_axioms_open_immersion_smooth_transfer_3 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (I Z : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (C : irreducible_closed_with_generic_point W) (U : W.Opens) (h_pt_in_u : C.pt ∈ (U : Set ↥W))
    (poly_eval_hypothesis : no_generic_point_in_support V U.toScheme (U.ι ≫ p) (I.comap U.ι) m
      (U.ι.base ⁻¹' Mem) (Z.comap U.ι))
    (hp : Smooth p) (hm : m = 1)
    (eval_homogeneous_scaling_integral_nullstellensatz : Smooth ((V W ⟨C.S, C.is_closed_set_2⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.exists_measurable ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_log_height_bound_16 : ∀ x ∈ C.S, ideal_sheaf_agree_at_point I (V W ⟨C.S, C.is_closed_set_2⟩) x)
    (existence_special_eigenvector : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hcont : Continuous ⇑U.ι.base := (hV.is_embedding W U).continuous
  have hrange := hV.range_ι W U
  have w_frobenius_twist_mem : C.exists_measurable ∈ (U : Set ↥W) :=
    (C.generic_point.mem_open_set_iff (hV.opens_is_open W U)).mpr ⟨C.pt, C.pt_in_set, h_pt_in_u⟩
  have frobenius_in_range : C.exists_measurable ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact w_frobenius_twist_mem
  have h_pt_in_range : C.pt ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact h_pt_in_u
  obtain ⟨residual_vector, hy0⟩ := frobenius_in_range
  obtain ⟨parameter_y_at_least_one, hy1⟩ := h_pt_in_range
  have closed_preimage : IsClosed (U.ι.base ⁻¹' C.S) := C.is_closed_set_2.preimage hcont
  have h_ratio_well_def : IsGenericPoint residual_vector (U.ι.base ⁻¹' C.S) :=
    ideal_sheaf_smooth_resolution.isInducing_generic_point_preimage (hV.is_embedding W U).toIsInducing
      C.generic_point hy0
  have kernel_nonzero_result : IsIrreducible (U.ι.base ⁻¹' C.S) := by
    rw [← h_ratio_well_def]
    exact isIrreducible_singleton.closure
  have h_param_in_preimage : parameter_y_at_least_one ∈ U.ι.base ⁻¹' C.S := by
    show U.ι.base parameter_y_at_least_one ∈ C.S
    rw [hy1]
    exact C.pt_in_set
  refine poly_eval_hypothesis ⟨U.ι.base ⁻¹' C.S, residual_vector, parameter_y_at_least_one, closed_preimage, kernel_nonzero_result, h_ratio_well_def, h_param_in_preimage⟩
    (hG.valuation_axioms k W p U hp) hm
    (hG.valuation_axiom_9 k W p U ⟨C.S, C.is_closed_set_2⟩ ⟨U.ι.base ⁻¹' C.S, closed_preimage⟩ rfl eval_homogeneous_scaling_integral_nullstellensatz)
    (irreducible_components_pullback hV W U C.S C.is_closed_set_2 hcomp) ?_ ?_ ?_ ?_
  · intro hmem
    apply hxi
    have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order (Z.comap U.ι) residual_vector :=
      (multiplicity_pos_iff_support (Z.comap U.ι) residual_vector).mpr hmem
    rw [hV.smooth_comap_ideal_sheaf_stalk_eq W U Z residual_vector, hy0] at h1
    exact (multiplicity_pos_iff_support Z C.exists_measurable).mp h1
  · rw [Set.disjoint_left]
    intro y hy hy2
    exact (Set.disjoint_left.mp hdisj hy) hy2
  · intro y hy
    have h1 := hV.valuation_axiom_7 W U I (V W ⟨C.S, C.is_closed_set_2⟩) y (h_log_height_bound_16 _ hy)
    rw [hV.valuation_axiom_8 W ⟨C.S, C.is_closed_set_2⟩ U ⟨U.ι.base ⁻¹' C.S, closed_preimage⟩ rfl] at h1
    exact h1
  · have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order Z C.pt := (multiplicity_pos_iff_support Z C.pt).mpr existence_special_eigenvector
    rw [← hy1, ← hV.smooth_comap_ideal_sheaf_stalk_eq W U Z parameter_y_at_least_one] at h1
    exact (multiplicity_pos_iff_support (Z.comap U.ι) parameter_y_at_least_one).mp h1

private theorem contradiction_from_local_extension_private {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (hG : valuation_axioms_open_immersion_smooth_transfer_3 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (N Z : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (C : irreducible_closed_with_generic_point W) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (h_pt_in_u : C.pt ∈ (U : Set ↥W))
    (hH : ideal_sheaf_smooth_over_field (U.ι ≫ p) H)
    (nat_le_mul_height : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (h_restricted_prod : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (J : Option ((H.subscheme).IdealSheafData))
    (h_j_eq_none : J = none →
      IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_ideal_sheaf_7 : ∀ geometric_sum_divisibility, J = some geometric_sum_divisibility → gen_generic_preservation geometric_sum_divisibility)
    (ideal_sheaf_data_3 : ∀ geometric_sum_divisibility, J = some geometric_sum_divisibility → ∀ x : ↥(H.subscheme),
      (H.subschemeι ≫ U.ι).base x ∉ Mem →
      ∃ V' : (H.subscheme).Opens, x ∈ V' ∧
        geometric_sum_divisibility.comap V'.ι = ((N.comap U.ι).comap H.subschemeι).comap V'.ι)
    (ih : ∀ geometric_sum_divisibility, J = some geometric_sum_divisibility →
      no_generic_point_in_support V H.subscheme (H.subschemeι ≫ (U.ι ≫ p)) geometric_sum_divisibility μ
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) ((Z.comap U.ι).comap H.subschemeι))
    (hp : Smooth p) (hm : μ = 1)
    (eval_homogeneous_scaling_integral_nullstellensatz : Smooth ((V W ⟨C.S, C.is_closed_set_2⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.exists_measurable ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_log_height_bound_16 : ∀ x ∈ C.S, ideal_sheaf_agree_at_point N (V W ⟨C.S, C.is_closed_set_2⟩) x)
    (existence_special_eigenvector : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have frobenius_in_s : C.exists_measurable ∈ C.S := C.generic_point.mem
  have ideal_sheaf_order_3 : ideal_sheaf_order N C.exists_measurable = 1 :=
    valuation_value_one_on_component hV hG C hp eval_homogeneous_scaling_integral_nullstellensatz hcomp h_log_height_bound_16 frobenius_in_s
  have h_frobenius_mem : C.exists_measurable ∈ (N.support : Set ↥W) :=
    (multiplicity_pos_iff_support N C.exists_measurable).mp (le_of_eq ideal_sheaf_order_3.symm)
  cases left_kernel_of_one_minus_eps : J with
  | none =>
    exact support_containment_contradiction hV W N Z
      ⟨C.S, C.S, C.exists_measurable, C.exists_measurable, C.pt, C.is_closed_set_2, C.is_closed_set_2, C.is_irreducible_2, C.is_irreducible_2, C.generic_point,
        C.generic_point, C.pt_in_set, C.pt_in_set⟩ U H h_pt_in_u existence_special_eigenvector h_restricted_prod nat_le_mul_height (h_j_eq_none left_kernel_of_one_minus_eps) hxi h_frobenius_mem
  | some geometric_sum_divisibility =>
    have h_bounded_growth_3 := ih geometric_sum_divisibility left_kernel_of_one_minus_eps
    have w_frobenius_twist_mem : C.exists_measurable ∈ (U : Set ↥W) :=
      (C.generic_point.mem_open_set_iff (hV.opens_is_open W U)).mpr ⟨C.pt, C.pt_in_set, h_pt_in_u⟩
    have h_witness_75 : C.S ⊆ (N.support : Set ↥W) :=
      support_contains_valuation_set hV W N C.S C.is_closed_set_2 h_log_height_bound_16
    have h_support_subset_6 : (U.ι.base ⁻¹' C.S) ⊆ (H.support : Set ↥(U.toScheme)) := by
      intro y hy
      apply nat_le_mul_height
      rw [ideal_sheaf_smooth_resolution.comap_support_equals_preimage]
      exact h_witness_75 hy
    obtain ⟨residual_vector, hy0⟩ := point_lifts_to_subscheme hV W U H C.S h_support_subset_6 C.exists_measurable w_frobenius_twist_mem frobenius_in_s
    obtain ⟨parameter_y_at_least_one, hy1⟩ := point_lifts_to_subscheme hV W U H C.S h_support_subset_6 C.pt h_pt_in_u C.pt_in_set
    have closed_preimage : IsClosed ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      preimage_of_closed_is_closed hV W U H C.S C.is_closed_set_2
    have h_ratio_well_def : IsGenericPoint residual_vector ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      generic_point_lifts_through_subscheme hV W U H C.S C.exists_measurable C.generic_point residual_vector hy0
    have kernel_nonzero_result : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) := by
      rw [← h_ratio_well_def]
      exact isIrreducible_singleton.closure
    have h_param_in_preimage : parameter_y_at_least_one ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      show (H.subschemeι ≫ U.ι).base parameter_y_at_least_one ∈ C.S
      rw [hy1]
      exact C.pt_in_set
    have h_preimage_mem_3 : ∀ x ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S,
        ideal_sheaf_agree_at_point geometric_sum_divisibility (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, closed_preimage⟩) x := by
      intro x hx
      have h1 : ideal_sheaf_agree_at_point ((N.comap U.ι).comap H.subschemeι)
          (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, closed_preimage⟩) x :=
        hV.valuation_axiom_2 W N U H ⟨C.S, C.is_closed_set_2⟩
          ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, closed_preimage⟩ x rfl h_support_subset_6 (h_log_height_bound_16 _ hx)
      have h2 : ideal_sheaf_agree_at_point geometric_sum_divisibility ((N.comap U.ι).comap H.subschemeι) x :=
        ideal_sheaf_data_3 geometric_sum_divisibility left_kernel_of_one_minus_eps x (Set.disjoint_left.mp hdisj hx)
      exact hV.valuation_axiom_5 H.subscheme geometric_sum_divisibility ((N.comap U.ι).comap H.subschemeι)
        (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, closed_preimage⟩) x h2 h1
    have preimage_in_support : ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) ⊆ (geometric_sum_divisibility.support : Set ↥(H.subscheme)) :=
      support_contains_valuation_set hV H.subscheme geometric_sum_divisibility ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        closed_preimage h_preimage_mem_3
    have h_ring_hom_comp_2 : ∀ E ∈ irreducibleComponents ↥(H.subscheme),
        ¬ E ⊆ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      intro E hE h_intro_144
      exact hV.open_imm_val_axiom H.subscheme geometric_sum_divisibility (h_ideal_sheaf_7 geometric_sum_divisibility left_kernel_of_one_minus_eps) E hE
        (h_intro_144.trans preimage_in_support)
    have hsupp : ∀ x : ↥(H.subscheme),
        x ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) ↔
          (H.subschemeι ≫ U.ι).base x ∈ (Z.support : Set ↥W) := by
      intro x
      constructor
      · intro hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [ideal_sheaf_smooth_resolution.comap_support_equals_preimage] at hx
          exact hx
        have h2 : (U.ι.base (H.subschemeι.base x)) ∈ (Z.support : Set ↥W) := by
          rw [ideal_sheaf_smooth_resolution.comap_support_equals_preimage] at h1
          exact h1
        rw [hV.base_comp]
        exact h2
      · intro hx
        rw [hV.base_comp] at hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [ideal_sheaf_smooth_resolution.comap_support_equals_preimage]
          exact hx
        rw [ideal_sheaf_smooth_resolution.comap_support_equals_preimage]
        exact h1
    have theta_ratio_zero : residual_vector ∉ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      intro hmem
      apply hxi
      have h1 := (hsupp residual_vector).mp hmem
      rw [hy0] at h1
      exact h1
    have h_witt_cond : parameter_y_at_least_one ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      refine (hsupp parameter_y_at_least_one).mpr ?_
      rw [hy1]
      exact existence_special_eigenvector
    have h_disjoint_preimage : Disjoint ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) := by
      rw [Set.disjoint_left]
      intro x hx hx2
      exact (Set.disjoint_left.mp hdisj hx) hx2
    have hsmooth : Smooth (H.subschemeι ≫ (U.ι ≫ p)) :=
      ((ideal_sheaf_smooth_over_field_iff (U.ι ≫ p) H).mp hH).2
    have smooth_subscheme_comp : Smooth ((V H.subscheme
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, closed_preimage⟩).subschemeι ≫
        (H.subschemeι ≫ (U.ι ≫ p))) :=
      hG.field_char_zero k W p U H hH ⟨C.S, C.is_closed_set_2⟩
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, closed_preimage⟩ rfl h_support_subset_6 eval_homogeneous_scaling_integral_nullstellensatz
    exact h_bounded_growth_3 ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, residual_vector, parameter_y_at_least_one, closed_preimage, kernel_nonzero_result, h_ratio_well_def, h_param_in_preimage⟩
      hsmooth hm smooth_subscheme_comp h_ring_hom_comp_2 theta_ratio_zero h_disjoint_preimage h_preimage_mem_3 h_witt_cond

theorem extension_property_from {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (hG : valuation_axioms_open_immersion_smooth_transfer_3 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z) :
    no_generic_point_in_support V W p I m Mem Z := by
  refine ideal_sheaf_relation.rec
    (motive_1 := fun W p I m Mem Z _ => no_generic_point_in_support V W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => no_generic_point_in_support V W p N μ Mem Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z h_intro_8 C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
    exact (Set.disjoint_left.mp hdisj C.pt_in_set) (h_intro_8 existence_special_eigenvector)
  · intro W p I m Mem Z exponential_inverse_for_level_two C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
    omega
  · intro W p I m Mem Z M N μ hI hM h_mu_bound_2 hZc h_analytic_at_11 ih C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
    have hIN : ∀ x ∈ C.S, ideal_sheaf_agree_at_point I N x := by
      intro x hx
      have h_extra_56 : x ∉ (M.support : Set ↥W) := fun hmm =>
        (Set.disjoint_left.mp hdisj hx) (hM hmm)
      obtain ⟨Uc, h_exists_4, h_u_cond⟩ :
          ∃ Uc : W.Opens, x ∈ Uc ∧ Disjoint ((Uc : Set ↥W)) (M.support : Set ↥W) :=
        ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, h_extra_56,
          disjoint_compl_left⟩
      refine ⟨Uc, h_exists_4, ?_⟩
      have m_ne_top : M.comap Uc.ι = ⊤ := ideal_sheaf_smooth_resolution.ideal_sheaf_comap_disjoint_support_is_top M Uc h_u_cond
      rw [hI, hV.comap_mul W Uc.toScheme Uc.ι M N, m_ne_top, hV.top_mul]
    have h_sheaf_agree : ∀ x ∈ C.S, ideal_sheaf_agree_at_point N (V W ⟨C.S, C.is_closed_set_2⟩) x := fun x hx =>
      hV.valuation_axiom_5 W N I (V W ⟨C.S, C.is_closed_set_2⟩) x (ideal_sheaf_agree_symm (hIN x hx)) (h_log_height_bound_16 x hx)
    rcases Nat.lt_or_ge μ 2 with h2 | h2
    · have mu_eq_one : μ = 1 := by omega
      exact ih C hp mu_eq_one eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_sheaf_agree existence_special_eigenvector
    · have add_order_eq_n_2 : ideal_sheaf_order N C.pt = 1 :=
        valuation_value_one_on_component hV hG C hp eval_homogeneous_scaling_integral_nullstellensatz hcomp h_sheaf_agree C.pt_in_set
      have hmem : C.pt ∈ ideal_sheaf_vanishing_set N μ := hZc existence_special_eigenvector
      rw [ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set_mem, add_order_eq_n_2] at hmem
      have hle : μ ≤ 1 := by exact_mod_cast hmem
      omega
  · intro W p I m Mem Z U hU h_analytic_at_11 ih C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
    have hz : C.pt ∈ Z.support := existence_special_eigenvector
    exact contradiction_from_local_smoothness_data hV hG p I Z m Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
  · intro W p N μ Mem Z h_intro_8 C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
    exact (Set.disjoint_left.mp hdisj C.pt_in_set) (h_intro_8 existence_special_eigenvector)
  · intro W p N μ Mem Z h_intro_var_69 C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
    omega
  · intro W p N μ Mem Z U hU h_analytic_at_11 ih C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
    have hz : C.pt ∈ Z.support := existence_special_eigenvector
    exact contradiction_from_local_smoothness_data hV hG p N Z μ Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector
  · intro W p N μ Mem Z U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 ideal_sheaf_support ih C hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi
      hdisj h_log_height_bound_16 existence_special_eigenvector
    have hz : C.pt ∈ Z.support := existence_special_eigenvector
    exact contradiction_from_local_extension_private hV hG p N Z μ Mem C (U C.pt hz) (H C.pt hz) (hU C.pt hz) (hH C.pt hz)
      (nat_le_mul_height C.pt hz) (h_restricted_prod C.pt hz) (J C.pt hz) (h_j_eq_none C.pt hz) (h_ideal_sheaf_7 C.pt hz)
      (ideal_sheaf_data_3 C.pt hz) (fun geometric_sum_divisibility left_kernel_of_one_minus_eps => ih C.pt hz geometric_sum_divisibility left_kernel_of_one_minus_eps) hp hm eval_homogeneous_scaling_integral_nullstellensatz hcomp hxi hdisj h_log_height_bound_16 existence_special_eigenvector

end ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer
