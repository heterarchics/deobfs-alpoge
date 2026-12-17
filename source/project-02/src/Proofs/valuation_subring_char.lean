import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace main_valuation_result_instance

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem valuation_subring_existence_valuation_subring_characterization (s : Set F) (h0 : (0 : F) ∈ s) (h1 : (1 : F) ∈ s)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a a', a ∈ s → a' ∈ s → a + a' ∈ s) (hmul : ∀ a a', a ∈ s → a' ∈ s → a * a' ∈ s)
    (hneg : ∀ a, a ∈ s → -a ∈ s) (hinv : ∀ a, a ∈ s ∨ a⁻¹ ∈ s) :
    ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ f ∈ s :=
  ⟨{ carrier := s, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => bound_add_diophantine_approximation_bounds_7 _ _ ha hb,
     mul_mem' := fun ha hb => hmul _ _ ha hb, neg_mem' := fun ha => hneg _ ha,
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

theorem ev_nonzero_of_units (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : valuation_reduction_data_reduced_basis_valuation F S}
    (hV : compatible_valuation_axioms b M) {β : S.dependent_pair_type} {a : F} (ha0 : a ≠ 0) (frame_derivative_formula : M.v β.1 a ≤ 1)
    (hr : β.2.upper_tail_sup 0 (M.red β.1 a)) (hv' : M.v β.1 a⁻¹ ≤ 1) (hr' : β.2.upper_tail_sup 0 (M.red β.1 a⁻¹)) :
    M.ev β a ≠ 0 := by
  have hpos : 0 < M.v β.1 a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  rw [map_inv₀] at hv'
  have e1 : M.v β.1 a = 1 := le_antisymm frame_derivative_formula ((inv_le_one₀ hpos).mp hv')
  have hr0 : M.red β.1 a ≠ 0 := (hV.red_ne_zero_iff_val_eq_one frame_derivative_formula).mp e1
  rw [hV.red_inv_val_eq_one e1] at hr'
  have h1 := (β.2.iff_le_valuation hr0).mp hr
  have h2 := (β.2.iff_le_valuation (inv_ne_zero hr0)).mp hr'
  rw [β.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hr0] at h2
  unfold valuation_reduction_data_reduced_basis_valuation.ev
  exact (β.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC hr0 hr).mpr (by omega)

theorem mem_iff_val_le_one_and_reduction (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    (hV : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) (β : S.dependent_pair_type) :
    ∀ f, f ∈ valuation_subring_from_beta M β ↔ M.v β.1 f ≤ 1 ∧ β.2.upper_tail_sup 0 (M.red β.1 f) := by
  obtain ⟨i, P⟩ := β
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ M.v i f ≤ 1 ∧ P.upper_tail_sup 0 (M.red i f) := by
    refine valuation_subring_existence_valuation_subring_characterization {f | M.v i f ≤ 1 ∧ P.upper_tail_sup 0 (M.red i f)}
      ⟨by simp, by rw [hV.red_zero_eq_zero]; exact Or.inl rfl⟩
      ⟨by simp, by rw [hV.red_one_eq_one]; simpa using P.zero_algebraMap hC.trivial_on_base (1 : L)⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_coeff_eq_15, h2'⟩
      exact ⟨hV.v_add_le_one h1 h_coeff_eq_15, by
        rw [hV.cast_zmod_add i a a' h1 h_coeff_eq_15]; exact hC.multiplicative_to_additive_valuation L (S.K i) P 0 _ _ h2 h2'⟩
    · rintro a a' ⟨h1, h2⟩ ⟨h_coeff_eq_15, h2'⟩
      exact ⟨hV.val_mul_le_one h1 h_coeff_eq_15, by
        rw [hV.cast_zmod_mul i a a' h1 h_coeff_eq_15]; simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h2 h2'⟩
    · rintro a ⟨h1, h2⟩
      exact ⟨by rwa [Valuation.map_neg], by rw [hV.red_neg h1]; exact P.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio h2⟩
    · intro f
      by_cases rational_in_zmultiples_implies_zero : f = 0
      · left
        rw [rational_in_zmultiples_implies_zero]
        exact ⟨by simp, by rw [hV.red_zero_eq_zero]; exact Or.inl rfl⟩
      rcases lt_trichotomy (M.v i f) 1 with hlt | heq | hgt
      · left
        exact ⟨hlt.le, Or.inl ((hV.extend_valuation_zero i f hlt.le).mpr hlt)⟩
      · have hr0 : M.red i f ≠ 0 := (hV.red_ne_zero_iff_val_eq_one heq.le).mp heq
        have hinv : M.v i f⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
        rcases le_or_gt 0 (P.to_fin_conversion (M.red i f)) with hp | hp
        · left
          exact ⟨heq.le, Or.inr hp⟩
        · right
          refine ⟨hinv.le, Or.inr ?_⟩
          rw [hV.red_inv_val_eq_one heq, P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hr0]
          omega
      · right
        have hl : M.v i f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact ⟨hl.le, Or.inl ((hV.extend_valuation_zero i _ hl.le).mpr hl)⟩
  unfold valuation_subring_from_beta
  exact Classical.epsilon_spec hex

variable [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem duplication_iterate_properties (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) :
    ∀ f, f ∈ valuation_subring_from_p_and_b x b ↔ x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1 := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hC.multiplicative_to_additive_valuation
  have hK := hC.trivial_on_base
  have hS := hC.val_residue_approx
  have h0 : x.val (0 : F) = 0 := (x.val_eq_zero_iff_nonunit hC (Or.inl rfl)).mpr (Or.inl rfl)
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1 := by
    refine valuation_subring_existence_valuation_subring_characterization {f | x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1} ⟨Or.inl rfl, by simp [h0]⟩
      ⟨by simpa using x.zero_algebraMap hK (1 : Ω), by simp [x.ring_hom_preserves_one_discriminant_height_main hC]⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_coeff_eq_15, h2'⟩
      refine ⟨hA Ω F x 0 _ _ h1 h_coeff_eq_15, ?_⟩
      rw [x.val_add_height_bound_valuation_framework hM hA hK hS h1 h_coeff_eq_15]
      exact (Valuation.map_add _ _ _).trans (max_le h2 h2')
    · rintro a a' ⟨h1, h2⟩ ⟨h_coeff_eq_15, h2'⟩
      refine ⟨by simpa using x.field_valuation_mul hM h1 h_coeff_eq_15, ?_⟩
      rw [x.valuation_val_mul hM hA hK hS h1 h_coeff_eq_15, map_mul]
      exact mul_le_one' h2 h2'
    · rintro a ⟨h1, h2⟩
      exact ⟨x.val_neg_valuation_algebraic_properties_3 hM h1, by rwa [x.val_neg_height_bound_valuation_framework hC h1, Valuation.map_neg]⟩
    · intro f
      by_cases rational_in_zmultiples_implies_zero : f = 0
      · left
        rw [rational_in_zmultiples_implies_zero]
        exact ⟨Or.inl rfl, by simp [h0]⟩
      have key : ∀ g : F, 0 < x.to_fin_conversion g → x.upper_tail_sup 0 g ∧ b (x.val g) ≤ 1 := fun g hp =>
        ⟨Or.inr hp.le, by rw [(x.val_eq_zero_iff_nonunit hC (Or.inr hp.le)).mpr (Or.inr (by omega))]; simp⟩
      rcases lt_trichotomy (x.to_fin_conversion f) 0 with hn | hz | hp
      · right
        apply key
        rw [x.valuation_inv_negates hM rational_in_zmultiples_implies_zero]
        omega
      · have cons_le_sum_pairs : x.val f ≠ 0 := (x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC rational_in_zmultiples_implies_zero (Or.inr hz.ge)).mpr hz
        rcases le_or_gt (b (x.val f)) 1 with hb1 | hb1
        · left
          exact ⟨Or.inr hz.ge, hb1⟩
        · right
          refine ⟨x.integral_inv_of_unit_residue hC rational_in_zmultiples_implies_zero hz, ?_⟩
          rw [x.val_inverse hC rational_in_zmultiples_implies_zero hz, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hb1).le
      · left
        exact key f hp
  unfold valuation_subring_from_p_and_b
  exact Classical.epsilon_spec hex

theorem unit_in_valuation_ring_valuation_subring_characterization (hC : conjecture_bundle_reduced_basis_valuation) {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (h : full_reduction_structure_axioms X b M) (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    {β : S.dependent_pair_type} {a : F} (ha : a ∈ M.computable_with_exp_bound β) (he : M.ev β a ≠ 0) : a ≠ 0 ∧ a⁻¹ ∈ M.computable_with_exp_bound β := by
  have hV := h.tocompatible_valuation_axioms
  have hv1 : ∀ γ : S.dependent_pair_type, M.v γ.1 a ≤ 1 → M.ev γ a ≠ 0 → M.v γ.1 a = 1 := by
    intro γ hγ coroot_commutes_with_other_e
    refine (hV.red_ne_zero_iff_val_eq_one hγ).mpr fun h0 => coroot_commutes_with_other_e ?_
    unfold valuation_reduction_data_reduced_basis_valuation.ev
    rw [h0]
    exact (γ.2.val_eq_zero_iff_nonunit hC (Or.inl rfl)).mpr (Or.inl rfl)
  have e1 := hv1 β ha.2.1 he
  have h_place_height : M.ev (S.H_dominates_image β) a ≠ 0 := by
    have := h.red_residue_map_compat hb ha
    unfold valuation_reduction_data_reduced_basis_valuation.ev at he ⊢
    rwa [← this]
  have e2 := hv1 (S.H_dominates_image β) ha.2.2 h_place_height
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at e1
  refine ⟨ha0, fun x hx => ?_, ?_, ?_⟩
  · have hx0 := ha.1 x hx
    have complex_sign_to_zmod2 := (h.value β a ha).2 x hx
    have hb1 : b (algebraMap L Ω (β.2.val (M.red β.1 a))) = 1 := hb _ he
    have hxv : b (x.val a) = 1 := by
      rw [← hb1]
      exact Valuation.map_eq_of_sub_lt b (by rw [hb1]; exact complex_sign_to_zmod2)
    have coord_ne_zero : x.val a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxv
      exact zero_ne_one hxv
    exact x.integral_inv_of_unit_residue hC ha0 ((x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC ha0 hx0).mp coord_ne_zero)
  · rw [map_inv₀, e1, inv_one]
  · rw [map_inv₀, e2, inv_one]

end main_valuation_result_instance

theorem main_valuation_result_instance : main_theorem_statement_c := by
  intro k L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC : conjecture_bundle_reduced_basis_valuation := k.def_X
  have h := k.int_valuation hB X hM
  have hV := h.tocompatible_valuation_axioms
  have hb : ∀ c : L, c ≠ 0 → b.1 (algebraMap L Ω c) = 1 := fun c hc => b.2.1 c hc
  refine ⟨fun x => ⟨main_valuation_result_instance.duplication_iterate_properties hC x b.1, ?_, fun c _ => x.h_algebra_map_mem_3 c, ?_⟩,
    fun β => ⟨main_valuation_result_instance.mem_iff_val_le_one_and_reduction hC hV β, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [main_valuation_result_instance.duplication_iterate_properties hC x b.1]
    exact ⟨x.zero_algebraMap hC.trivial_on_base c,
      by rwa [x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]⟩
  · intro β hx a ha
    have hx0 := ha.1 x hx
    refine ⟨(main_valuation_result_instance.duplication_iterate_properties hC x b.1 a).mpr ⟨hx0, ?_⟩, (hC.valuation_ring_char Ω F x a).mpr hx0⟩
    have complex_sign_to_zmod2 := (h.value β a ha).2 x hx
    have hcst : b.1 (algebraMap L Ω (β.2.val (M.red β.1 a))) ≤ 1 := b.b_algebraMap_le_one _
    calc b.1 (x.val a)
        = b.1 ((x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) +
            algebraMap L Ω (β.2.val (M.red β.1 a))) := by rw [sub_add_cancel]
      _ ≤ max (b.1 (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))))
            (b.1 (algebraMap L Ω (β.2.val (M.red β.1 a)))) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le complex_sign_to_zmod2.le hcst
  · intro c hc
    rw [main_valuation_result_instance.mem_iff_val_le_one_and_reduction hC hV β]
    have hO := M.alg_map_mem_valuation_ideal hC hV β hc
    exact ⟨hO.2.1, (h.value β _ hO).1⟩
  · intro a
    constructor
    · intro ha V _ hV'
      exact hV' a ha
    · intro cubic_diophantine_bound_for_helper_fn
      refine ⟨fun x hx => (hC.valuation_ring_char Ω F x a).mp (cubic_diophantine_bound_for_helper_fn x.R (fun c _ => x.h_algebra_map_mem_3 c)
        fun a' ha' => (hC.valuation_ring_char Ω F x a').mpr (ha'.1 x hx)), ?_, ?_⟩
      · have := cubic_diophantine_bound_for_helper_fn (M.v β.1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.1)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
      · have := cubic_diophantine_bound_for_helper_fn (M.v (S.H_dominates_image β).1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.2)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
  · intro a ha
    have commutator_in_r : ∀ a' ∈ M.computable_with_exp_bound β, a' ∈ valuation_subring_from_beta M β := fun a' ha' =>
      (main_valuation_result_instance.mem_iff_val_le_one_and_reduction hC hV β a').mpr ⟨ha'.2.1, (h.value β a' ha').1⟩
    refine ⟨commutator_in_r a ha, ?_, ?_, ?_⟩
    · unfold valuation_reduction_data_reduced_basis_valuation.ev
      exact (h.red_residue_map_compat hb ha).symm
    · intro hinv
      by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact (M.ring hC β).zero_mem
      · obtain ⟨hi1, norm_inv_two_i_complex_le_one⟩ := (main_valuation_result_instance.mem_iff_val_le_one_and_reduction hC hV β _).mp hinv
        exact (main_valuation_result_instance.unit_in_valuation_ring_valuation_subring_characterization hC h hb ha
          (main_valuation_result_instance.ev_nonzero_of_units hC hV ha0 ha.2.1 (h.value β a ha).1 hi1 norm_inv_two_i_complex_le_one)).2
    · constructor
      · exact main_valuation_result_instance.unit_in_valuation_ring_valuation_subring_characterization hC h hb ha
      · rintro ⟨ha0, hinv⟩
        exact main_valuation_result_instance.ev_nonzero_of_units hC hV ha0 ha.2.1 (h.value β a ha).1 hinv.2.1 (h.value β _ hinv).1

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
