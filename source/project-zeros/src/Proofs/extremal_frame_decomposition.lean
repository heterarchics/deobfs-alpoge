module

public import Proofs.frame_metric_rigidity
public import Proofs.collinear_scalar_order

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X G L P R T T' W : full_equivalence_data a} {η : linear_recurrence_and_polynomial_bounds p M}

structure extremal_vector_structure (L G : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) : Prop where
  fin : η.martingale_integrable
  sq_norm_eq_integral_sq : norm_from_origin η ^ 2 = f_zero_distance G G / 2
  fib : ∀ s, η.support_pair (onepoint_embedding_zmodp_to_k p s) = G.half_sum_def s
  deg : ∀ Z, all_four_evals_vanish Z L → extremal_defect_value Z η = (p - 1) * f_zero_distance L G / 2 - (p + 1) * cross_ratio_def Z L G

theorem frame_metric_structure.condition_implies_collinear_betweenness_and_frame_decomposition (h : frame_metric_structure L G η) : extremal_vector_structure L G η :=
  ⟨h.fin, h.sq_norm_eq_integral_sq, h.support_pair, fun _ one_point_weighted_sum_probabilistic_independence_bounds => h.as_sum_minus_const one_point_weighted_sum_probabilistic_independence_bounds⟩

theorem extremal_vector_structure.smul (h : extremal_vector_structure L G η) (t : ℝ≥0) : extremal_vector_structure L (t • G) (t • η) where
  fin := h.fin.smul t
  sq_norm_eq_integral_sq := by rw [norm_smul_nnreal, bilinear_form_bilinear_collinear_betweenness_and_frame_decomposition_3, mul_pow, h.sq_norm_eq_integral_sq]; ring
  fib s := by rw [martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, h.fib, smul_measure_commute]
  deg Z one_point_weighted_sum_probabilistic_independence_bounds := by
    rw [show adelic_transcendence_setup.extremal_defect_value Z (t • η) = t * adelic_transcendence_setup.extremal_defect_value Z η from martingale_type_via_monotone_linear_growth.energy_smul _ _ _ _, h.deg Z one_point_weighted_sum_probabilistic_independence_bounds,
      inner_smul_right_inner_product_convergence, dist_smul_right]
    ring

theorem extremal_existence (hL : L.is_extremal_condition) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : linear_recurrence_and_polynomial_bounds p M, extremal_vector_structure L G η := by
  obtain ⟨w, hw, -⟩ := exists_self_frame_metric hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    have := collinear_smul_right (le_scaled_implies_relation hG) (c + 1)
    simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, inv_mul_cancel₀ hc, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using
      (hG.trans (smul_le_mono L (by simp : c ≤ c + 1)) this).smul (c + 1)⁻¹
  have := ((join_satisfies_frame_metric hw hB OnePoint.infty).condition_implies_collinear_betweenness_and_frame_decomposition).smul (c + 1)
  exact ⟨_, by rwa [smul_smul_inv_cancel hc] at this⟩

variable [IsAlgClosed K] (hM : M.top_val = 1)
include hM

theorem lower_bound_on_pairing_collinear_betweenness_and_frame_decomposition (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (hPR : all_four_evals_vanish P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * f_zero_distance R G / 2 ≤ cross_ratio_def ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := extremal_existence hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 η (to_multilinear_map Q))).2
  rw [lifted_sum_norm_squared, hP.size_of_scaled_special_is_zero hM, mul_zero] at hip
  have hQ : (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q := by
    rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, mul_div_cancel₀ _ (by positivity)]
  rw [hQ, dist_smul_left]
  push_cast
  linarith [hη.deg Q (le_smul_left hPR _), norm_le_total_norm Q hη.fin]

omit [IsAlgClosed K] hM in
theorem square_bound_via_pairing (hR : R.is_extremal_condition) (h : all_four_evals_vanish X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * cross_ratio_def X R R +
      2 * ((p + 1) * dist (X.half_sum_def OnePoint.infty) (R.half_sum_def OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, h_separation_2⟩ := exists_self_frame_metric hR
  have hd : ∀ Z : full_equivalence_data a, adelic_transcendence_setup.extremal_defect_value Z (to_multilinear_map R) = ((p : ℝ) - 1) * adelic_transcendence_setup.extremal_defect_value Z w := fun Z => by
    rw [← h_separation_2, show adelic_transcendence_setup.extremal_defect_value Z (((p : ℝ≥0) - 1) • w) = _ from martingale_type_via_monotone_linear_growth.energy_smul _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), adelic_transcendence_setup.extremal_defect_value]
  have h0 : cross_ratio_def R R R = 0 := by simpa [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using scaled_volume_formula R.reflexive_bounded_linear_combination_extremality 1 1
  have he := S_squared_difference_bound h
  rw [hd, hd, hw.as_sum_minus_const h, hw.as_sum_minus_const R.reflexive_bounded_linear_combination_extremality, h0] at he
  linear_combination he

section cone_module_product_expansion
variable (hc : all_four_evals_vanish T T') (hW : structured_height_bound (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : structured_height_bound ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem both_torsion_relations : all_four_evals_vanish G T ∧ all_four_evals_vanish G T' := by
  have hp : ((p : ℝ≥0) + 1) ≠ 0 := by positivity
  exact ⟨scal_mul_implication hp (hW.symm.sub_left_in hc.symm (le_trans_right hW')),
    scal_mul_implication hp hW.1⟩

omit hc in
theorem pairing_identity_collinear_betweenness_and_frame_decomposition_3 {Z : full_equivalence_data a} (hG : all_four_evals_vanish G Z) (hL : all_four_evals_vanish L Z) (hT : all_four_evals_vanish T Z)
    (hT' : all_four_evals_vanish T' Z) :
    (p + 1) * f_zero_distance G Z + f_zero_distance T' Z = 2 * f_zero_distance L Z + f_zero_distance T Z := by
  have h₁ := hW.f_zero_distance (le_smul_left hG _) hT'
  have h₂ := hW'.f_zero_distance (le_smul_left hL _) hT
  rw [inner_smul_left_inner_product_convergence] at h₁ h₂
  push_cast at h₁ h₂
  linarith

end cone_module_product_expansion

theorem star_one_decomposes_as_sum (hL : L.is_extremal_condition) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0}
    (hT : Le T (c • L)) (hT' : Le T' (c • L)) (hc : all_four_evals_vanish T T') (h0 : f_zero_distance T T' = 0)
    (hW : structured_height_bound (((p : ℝ≥0) + 1) • G) T' W) (hW' : structured_height_bound ((2 : ℝ≥0) • L) T W) (s) :
    G.star 1 (onepoint_embedding_zmodp_to_k p s) = T.half_sum_def s ⊞₂ T'.half_sum_def s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨subordinate_pair, subordinate_pair_2⟩ := both_torsion_relations hc hW hW'
  obtain ⟨bound_result_2, h_tl_upper_bound, h_triple_witness⟩ :=
    And.intro h₁.sub_right_in (And.intro (le_scaled_implies_relation hT) (le_scaled_implies_relation hT'))
  have gb_result := pairing_identity_collinear_betweenness_and_frame_decomposition_3 hW hW' G.reflexive_bounded_linear_combination_extremality bound_result_2.symm subordinate_pair.symm subordinate_pair_2.symm
  have eL := pairing_identity_collinear_betweenness_and_frame_decomposition_3 hW hW' bound_result_2 L.reflexive_bounded_linear_combination_extremality h_tl_upper_bound h_triple_witness
  have eT := pairing_identity_collinear_betweenness_and_frame_decomposition_3 hW hW' subordinate_pair h_tl_upper_bound.symm T.reflexive_bounded_linear_combination_extremality hc.symm
  have h_pairing_collinear := pairing_identity_collinear_betweenness_and_frame_decomposition_3 hW hW' subordinate_pair_2 h_triple_witness.symm hc T'.reflexive_bounded_linear_combination_extremality
  rw [inner_product_symmetry_inner_product_convergence T' G, inner_product_symmetry_inner_product_convergence L G, inner_product_symmetry_inner_product_convergence T G] at gb_result
  rw [inner_product_symmetry_inner_product_convergence T' L, inner_product_symmetry_inner_product_convergence T L] at eL
  rw [inner_product_symmetry_inner_product_convergence T' T, h0] at eT
  rw [h0] at h_pairing_collinear
  obtain ⟨ξ, hξ⟩ := extremal_existence hL hT
  have pairing_eq_f_zero : adelic_transcendence_setup.extremal_defect_value G ξ = f_zero_distance T T / 2 := by
    rw [hξ.deg G bound_result_2, symmetry_bounded_linear_combination_extremality, volume_difference_formula h₁ subordinate_pair h_tl_upper_bound.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, inv_mul_cancel₀ hp0, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨index_map_x, neg_varpi_le_xi⟩ := extremal_existence (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.scalar_mul_nnreal_preserves_property hM (-1)) (c := c * p)
    (by rwa [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : f_zero_distance L T' = p * f_zero_distance ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [inner_smul_left_inner_product_convergence, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_mul]
  have pairing_eq_zero_dist : adelic_transcendence_setup.extremal_defect_value G index_map_x = f_zero_distance T' T' / 2 := by
    rw [neg_varpi_le_xi.deg G hL'.sub_right_in.symm, volume_difference_formula hL' (le_smul_left h_triple_witness.symm _) subordinate_pair_2]
    linear_combination -h_pairing_collinear / 2 - iL
  have hf : inner_product_form (ξ.support_pair (onepoint_embedding_zmodp_to_k p s)) (index_map_x.support_pair (onepoint_embedding_zmodp_to_k p s)) = 0 := by
    rw [hξ.fib, neg_varpi_le_xi.fib, bilinear_form_eval_same_index hc, h0, zero_div]
  have hS : norm_from_origin (to_multilinear_map G) ^ 2 ≤ distance_p1X_2L G L ^ 2 := by
    rw [lifted_sum_norm_squared]; exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (size_le_distance_to_special hM G hL) 2
  have hg := distance_squared_formula_bounded_linear_combination_extremality_3 bound_result_2
  rw [← tendsto_inner_diag, ← tendsto_inner_diag] at hg
  have hg' : distance_p1X_2L G L ^ 2 = f_zero_distance T T / 2 + f_zero_distance T' T' / 2 := by
    linear_combination hg + ((p + 1) * gb_result - 2 * eL + eT - h_pairing_collinear) / 2
  have hn := norm_sq_expansion ξ index_map_x
  rw [hξ.sq_norm_eq_integral_sq, neg_varpi_le_xi.sq_norm_eq_integral_sq] at hn
  have hD : adelic_transcendence_setup.extremal_defect_value G ξ + adelic_transcendence_setup.extremal_defect_value G index_map_x ≤ adelic_transcendence_setup.extremal_defect_value G (ξ ⊞₂ index_map_x) :=
    martingale_type_via_monotone_linear_growth.superadditive _ _ hξ.fin neg_varpi_le_xi.fin
  have hi := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation ξ index_map_x (onepoint_embedding_zmodp_to_k p s)
  have heq : ξ ⊞₂ index_map_x = to_multilinear_map G := (quadratic_form_optimality_evaluation G).antitone_eq_of_le (hξ.fin.box neg_varpi_le_xi.fin) (by
    change norm_from_origin (to_multilinear_map G) ^ 2 ≤ 2 * adelic_transcendence_setup.extremal_defect_value G (ξ ⊞₂ index_map_x) - norm_from_origin (ξ ⊞₂ index_map_x) ^ 2
    linarith)
  have hd := self_equals_S_squared_collinear_betweenness_and_frame_decomposition_3 G
  rw [← lifted_sum_norm_squared, ← heq] at hd
  rw [← eq_star, ← heq, martingale_type_via_monotone_linear_growth.map_add_under_bound ξ index_map_x (onepoint_embedding_zmodp_to_k p s) (by linarith), hξ.fib, neg_varpi_le_xi.fib]

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
