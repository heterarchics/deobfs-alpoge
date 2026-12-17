module

public import Proofs.bilinear_form_finite_field

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {A B C A' B' G L Y : full_equivalence_data a}

theorem le_smul_left (h : all_four_evals_vanish A B) (s : ℝ≥0) : all_four_evals_vanish (s • A) B := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using h.smul s 1

theorem le_smul_right (h : all_four_evals_vanish A B) (s : ℝ≥0) : all_four_evals_vanish A (s • B) := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using h.smul 1 s

theorem smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition {s : ℝ≥0} (hs : s ≠ 0) (A : full_equivalence_data a) : s⁻¹ • s • A = A := by
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, inv_mul_cancel₀ hs, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2]

theorem smul_smul_inv_cancel {s : ℝ≥0} (hs : s ≠ 0) (A : full_equivalence_data a) : s • s⁻¹ • A = A := by
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, mul_inv_cancel₀ hs, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2]

theorem collinear_smul_left_cancel {s : ℝ≥0} (hs : s ≠ 0) (h : all_four_evals_vanish (s • A) B) : all_four_evals_vanish A B := by
  simpa only [smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition hs] using le_smul_left h s⁻¹

theorem between_collinear_left (h : good_tuple_structure_growth_sequence_moments A B C) : all_four_evals_vanish C A := h.Le_implies_mem A.equiv_relation_reflexive h.1.symm

theorem between_collinear_right (h : good_tuple_structure_growth_sequence_moments A B C) : all_four_evals_vanish C B := h.Le_implies_mem h.1 B.equiv_relation_reflexive

theorem between_le_x (h : good_tuple_structure_growth_sequence_moments A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem le_smul_collinear {c : ℝ≥0} (h : Le G (c • L)) : all_four_evals_vanish G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : f_zero_distance G G ≤ 0 := by
      simpa [inner_product_smul_left_inner_product_convergence] using h.distance_monotone_le G.equiv_relation_reflexive h.Le_implies_mem.symm
    have h₂ : norm_from_origin (G.f 0) = 0 := by
      rw [bilinear_form_self_eq_sq] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : norm_from_origin (G.h 0) = 0 := by rw [G.h_phi_norm_eq_f_zero (dual_basis_finite_support 0), h₂]
    refine (L.equiv_relation_reflexive.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [norm_eq_zero_iff_normed_cone_structure.1 h₂]; simp
    · rw [norm_eq_zero_iff_normed_cone_structure.1 h₃]; simp
  · exact (collinear_smul_left_cancel hc h.Le_implies_mem.symm).symm

theorem between_distance_formula (h : Le A B) (hA : all_four_evals_vanish A Y) (hB : all_four_evals_vanish B Y) : cross_ratio_def B A Y = (f_zero_distance B Y - f_zero_distance A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_d_le_pow : all_four_evals_vanish D Y := hD.triangle_mem_left_third hA hB
  rw [cross_ratio_half_distance hD h_d_le_pow, hD.f_zero_distance hA h_d_le_pow]
  ring

theorem scaled_collinear_distance (h : all_four_evals_vanish L Y) (s t : ℝ≥0) : cross_ratio_def (s • L) (t • L) Y = |(s : ℝ) - t| * f_zero_distance L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [cross_ratio_symm, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [between_distance_formula (le_smul_mono L hst) (le_smul_left h t) (le_smul_left h s), inner_product_smul_left_inner_product_convergence, inner_product_smul_left_inner_product_convergence,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem distance_smul_both (s : ℝ≥0) (A B Y : full_equivalence_data a) : cross_ratio_def (s • A) (s • B) Y = s * cross_ratio_def A B Y := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2, NNReal.coe_one, mul_one] using cross_ratio_scaling s 1 A B Y

theorem distance_smul_target (t : ℝ≥0) (A B Y : full_equivalence_data a) : cross_ratio_def A B (t • Y) = t * cross_ratio_def A B Y := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2, NNReal.coe_one, one_mul] using cross_ratio_scaling 1 t A B Y

theorem distance_triangle_inequality_collinear_betweenness_and_frame_decomposition (hAB : all_four_evals_vanish A B) (hBC : all_four_evals_vanish B C) (hAC : all_four_evals_vanish A C) (Y : full_equivalence_data a) :
    cross_ratio_def A C Y ≤ cross_ratio_def A B Y + cross_ratio_def B C Y := by
  rw [← cross_ratio_equiv_invariant (box_is_box_of hAB) (box_is_box_of hBC.symm) hAC]
  exact cross_ratio_subadditive (box_is_box_of hAB) (box_is_box_of hBC.symm).symm hAB hAC B.equiv_relation_reflexive hBC Y

theorem between_preserves_le (hA : good_tuple_structure_growth_sequence_moments A C A') (hB : good_tuple_structure_growth_sequence_moments B C B') (h : Le A B) : Le A' B' := by
  have hAB := h.Le_implies_mem
  have hA' : all_four_evals_vanish A A' := (between_collinear_left hA).symm
  have hB' : all_four_evals_vanish B A' := (hA.Le_implies_mem hAB hB.1.symm).symm
  have hC' : all_four_evals_vanish C A' := (between_collinear_right hA).symm
  refine le_criterion (hB.Le_implies_mem hB' hC').symm ?_
  rw [cross_ratio_equiv_invariant hB hA hAB.symm, between_distance_formula h hA' hB', hB.f_zero_distance hB' hC', hA.f_zero_distance hA' hC']
  linarith

theorem le_preserves_between (hA : good_tuple_structure_growth_sequence_moments A C A') (hB : good_tuple_structure_growth_sequence_moments B C B') (hAB : all_four_evals_vanish A B) (h : Le A' B') : Le A B := by
  have hC : all_four_evals_vanish C A := hA.1.symm
  refine le_criterion hAB ?_
  rw [← cross_ratio_equiv_invariant hB hA hAB.symm, between_distance_formula h (between_collinear_left hA) (hB.Le_implies_mem hAB.symm hC), hB.f_zero_distance hAB.symm hC,
    hA.f_zero_distance A.equiv_relation_reflexive hC]
  linarith

theorem betweenness_triangle_inequality (a_jl_decomposition : Le A L) (hAB : all_four_evals_vanish A B) (hB : all_four_evals_vanish B L)
    (h : cross_ratio_def B A L ≤ (f_zero_distance B L - f_zero_distance A L) / 2) : Le A B := by
  have hA := a_jl_decomposition.Le_implies_mem
  obtain ⟨D, hD⟩ := a_jl_decomposition
  have hBD : all_four_evals_vanish B D := (hD.triangle_mem_left_third hAB hB.symm).symm
  have hDL : all_four_evals_vanish D L := (between_collinear_right hD).symm
  refine le_preserves_between hD (box_is_box_of hBD) hAB (le_criterion ((box_is_box_of hBD).Le_implies_mem hB hDL).symm ?_)
  rw [cross_ratio_equiv_invariant (box_is_box_of hBD) hD hAB.symm, (box_is_box_of hBD).f_zero_distance hB hDL]
  linarith [hD.f_zero_distance hA hDL]

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
