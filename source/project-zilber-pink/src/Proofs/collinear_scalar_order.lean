module

public import Proofs.projective_line_bilinear_form

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {A B C A' B' G L Y : full_equivalence_data a}

theorem le_smul_left (h : all_four_evals_vanish A B) (s : ℝ≥0) : all_four_evals_vanish (s • A) B := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using h.smul s 1

theorem collinear_smul_right (h : all_four_evals_vanish A B) (s : ℝ≥0) : all_four_evals_vanish A (s • B) := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using h.smul 1 s

theorem smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition {s : ℝ≥0} (hs : s ≠ 0) (A : full_equivalence_data a) : s⁻¹ • s • A = A := by
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, inv_mul_cancel₀ hs, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3]

theorem smul_smul_inv_cancel {s : ℝ≥0} (hs : s ≠ 0) (A : full_equivalence_data a) : s • s⁻¹ • A = A := by
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, mul_inv_cancel₀ hs, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3]

theorem scal_mul_implication {s : ℝ≥0} (hs : s ≠ 0) (h : all_four_evals_vanish (s • A) B) : all_four_evals_vanish A B := by
  simpa only [adelic_transcendence_setup.smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition hs] using le_smul_left h s⁻¹

theorem le_trans_left (h : structured_height_bound A B C) : all_four_evals_vanish C A := (Le.sub_right_in ⟨B, h⟩).symm

theorem le_trans_right (h : structured_height_bound A B C) : all_four_evals_vanish C B := (Le.sub_right_in ⟨A, h.symm⟩).symm

theorem between_le_x (h : structured_height_bound A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem le_scaled_implies_relation {c : ℝ≥0} (h : Le G (c • L)) : all_four_evals_vanish G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have h_remaining_15 : all_four_evals_vanish D G := hD.1.symm
    have hsum := hD.f_zero_distance G.reflexive_bounded_linear_combination_extremality h_remaining_15
    rw [inner_smul_left_inner_product_convergence, NNReal.coe_zero, zero_mul, tendsto_inner_diag] at hsum
    have hf : p_adic_norm_formula (G.f 0) = 0 := (pow_eq_zero_iff two_ne_zero).1
      (by linarith [sq_nonneg (p_adic_norm_formula (G.f 0)), h_remaining_15.nonneg_bounded_linear_combination_extremality])
    have hh : p_adic_norm_formula (G.h 0) = 0 := (G.H_phi_equals_f0 (basis_vector_is_finite_support 0)).trans hf
    exact (le_smul_left L.reflexive_bounded_linear_combination_extremality 0).congr
      ⟨by simp [normed_smul_metric_space.norm_eq_zero_iff_normed_cone_structure.1 hf], by simp [normed_smul_metric_space.norm_eq_zero_iff_normed_cone_structure.1 hh]⟩ ⟨rfl, rfl⟩
  · simpa only [adelic_transcendence_setup.smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition hc] using collinear_smul_right h.sub_right_in c⁻¹

theorem volume_difference_formula (h : Le A B) (hA : all_four_evals_vanish A Y) (hB : all_four_evals_vanish B Y) :
    cross_ratio_def B A Y = (f_zero_distance B Y - f_zero_distance A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_d_le_pow := hD.sub_left_in hA hB
  rw [special_value_bounded_linear_combination_extremality hD h_d_le_pow, hD.f_zero_distance hA h_d_le_pow]
  ring

theorem scaled_volume_formula (h : all_four_evals_vanish L Y) (s t : ℝ≥0) :
    cross_ratio_def (s • L) (t • L) Y = |(s : ℝ) - t| * f_zero_distance L Y / 2 := by
  wlog height_one_spectrum_of_maximal : t ≤ s generalizing s t
  · rw [symmetry_bounded_linear_combination_extremality, this t s (le_of_not_ge height_one_spectrum_of_maximal), abs_sub_comm]
  have hsum := triangle_smul_additivity L t (s - t)
  rw [add_tsub_cancel_of_le height_one_spectrum_of_maximal] at hsum
  rw [special_value_bounded_linear_combination_extremality hsum (le_smul_left h _), inner_smul_left_inner_product_convergence, NNReal.coe_sub height_one_spectrum_of_maximal,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 height_one_spectrum_of_maximal))]

theorem dist_smul_left (s : ℝ≥0) (A B Y : full_equivalence_data a) : cross_ratio_def (s • A) (s • B) Y = s * cross_ratio_def A B Y := by
  simpa [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using homogeneity_bounded_linear_combination_extremality s 1 A B Y

theorem dist_smul_right (t : ℝ≥0) (A B Y : full_equivalence_data a) : cross_ratio_def A B (t • Y) = t * cross_ratio_def A B Y := by
  simpa [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using homogeneity_bounded_linear_combination_extremality 1 t A B Y

theorem dist_triangle_inequality_collinear_betweenness_and_frame_decomposition (hAB : all_four_evals_vanish A B) (hBC : all_four_evals_vanish B C) (hAC : all_four_evals_vanish A C) (Y : full_equivalence_data a) :
    cross_ratio_def A C Y ≤ cross_ratio_def A B Y + cross_ratio_def B C Y :=
  (equivariance_bounded_linear_combination_extremality (box_is_box_of hAB) (box_is_box_of hBC).symm hAC Y).symm.trans_le
    (subadditivity_bounded_linear_combination_extremality (box_is_box_of hAB) (box_is_box_of hBC) hAB hAC B.reflexive_bounded_linear_combination_extremality hBC Y)

theorem approximate_bound_transfer (hA : structured_height_bound A C A') (hB : structured_height_bound B C B') (h : Le A B) : Le A' B' := by
  have h_le_a : all_four_evals_vanish A A' := (le_trans_left hA).symm; have lt_of_mul_lt := (le_trans_right hA).symm
  have b_close_to_one : all_four_evals_vanish B A' := (hA.sub_right_in h.sub_right_in hB.1.symm).symm
  refine le_of_measure_bound (hB.sub_right_in b_close_to_one lt_of_mul_lt).symm ?_
  rw [equivariance_bounded_linear_combination_extremality hB hA h.sub_right_in.symm, volume_difference_formula h h_le_a b_close_to_one, hB.f_zero_distance b_close_to_one lt_of_mul_lt, hA.f_zero_distance h_le_a lt_of_mul_lt]
  linarith

theorem leq_reflects_under_projection (hA : structured_height_bound A C A') (hB : structured_height_bound B C B') (hAB : all_four_evals_vanish A B) (h : Le A' B') :
    Le A B := by
  have hCA : all_four_evals_vanish C A := hA.1.symm
  refine le_of_measure_bound hAB ?_
  rw [← equivariance_bounded_linear_combination_extremality hB hA hAB.symm, volume_difference_formula h (le_trans_left hA) (hB.sub_right_in hAB.symm hCA),
    hB.f_zero_distance hAB.symm hCA, hA.f_zero_distance A.reflexive_bounded_linear_combination_extremality hCA]
  linarith

theorem leq_from_midpoint_bound (a_jl_decomposition : Le A L) (hAB : all_four_evals_vanish A B) (hB : all_four_evals_vanish B L)
    (h : cross_ratio_def B A L ≤ (f_zero_distance B L - f_zero_distance A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := a_jl_decomposition
  have hDL : all_four_evals_vanish D L := (le_trans_right hD).symm
  have hB' := box_is_box_of (hD.sub_left_in hAB hB.symm).symm
  refine leq_reflects_under_projection hD hB' hAB (le_of_measure_bound (hB'.sub_right_in hB hDL).symm ?_)
  rw [equivariance_bounded_linear_combination_extremality hB' hD hAB.symm, hB'.f_zero_distance hB hDL, hD.f_zero_distance (le_trans_left hD).symm hDL]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
