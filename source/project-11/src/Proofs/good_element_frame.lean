module

public import Proofs.frame_condition_property
public import Proofs.collinear_smul_betweenness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X G L P R T T' W : full_equivalence_data a} {η : linear_recurrence_and_polynomial_bounds p M}

structure dual_vector_structure (L G : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) : Prop where
  fin : η.martingale_integrable
  rep_norm_squared : norm_from_origin η ^ 2 = f_zero_distance G G / 2
  fib : ∀ s, η.support_pair (onepoint_embedding_zmodp_to_k p s) = G.midpoint_def s
  deg : ∀ Z, all_four_evals_vanish Z L → field_extension_degree Z η = (p - 1) * f_zero_distance L G / 2 - (p + 1) * cross_ratio_def Z L G

theorem frame_condition_structure.good_element_of_construction (h : frame_condition_structure L G η) : dual_vector_structure L G η := ⟨h.fin, h.rep_norm_squared, h.support_pair, fun _ => h.frame_sum_formula⟩

theorem dual_vector_structure.smul (h : dual_vector_structure L G η) (t : ℝ≥0) : dual_vector_structure L (t • G) (t • η) where
  fin := h.fin.smul t
  rep_norm_squared := by rw [norm_smul_normed_cone_structure, mul_pow, h.rep_norm_squared, bilinear_form_bilinear_collinear_betweenness_and_frame_decomposition_2]; ring
  fib s := by rw [transcendental_extension_transcendental_valuation_approximation_2.scalar_multiplication_commutes_with_evaluation, h.fib, eval_smul_distrib]
  deg Z morphism_evaluation_at_points := by
    have h₁ : adelic_transcendence_setup.field_extension_degree Z (t • η) = t * adelic_transcendence_setup.field_extension_degree Z η := transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity _ _ _ _
    rw [h₁, h.deg Z morphism_evaluation_at_points, inner_product_smul_right_inner_product_convergence, distance_smul_target]
    ring

theorem existence_of_w_for_L (hL : L.is_extremal_condition) {c : ℝ≥0} (hG : Le G (c • L)) : ∃ η : linear_recurrence_and_polynomial_bounds p M, dual_vector_structure L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : Le G ((c + 1) • L) :=
    hG.trans (le_smul_mono L le_self_add) (le_smul_right (le_smul_collinear hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := exists_weighted_element hL
  exact ⟨_, by simpa only [smul_smul_inv_cancel hc] using (L_G_shifted hw hB OnePoint.infty).good_element_of_construction.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.top_val = 1)
include hM

theorem degree_lower_bound_collinear_betweenness_and_frame_decomposition (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (hPR : all_four_evals_vanish P R) {c : ℝ≥0} (hG : Le G (c • R)) :
    (p - 1) * f_zero_distance R G / 2 ≤ cross_ratio_def ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := existence_of_w_for_L hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := defect_le_self_pairing ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [norm_eq_zero_iff_normed_cone_structure.1 ((lift_finset_norm_squared_formula _).trans (hP.scaled_trivial_S_zero hM)), inner_zero_left_normed_cone_structure_2, hη.deg _ (le_smul_left hPR _)] at h₁
  have h₂ := distance_smul_both ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem square_distance_inequality (hR : R.is_extremal_condition) (h : all_four_evals_vanish X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * cross_ratio_def X R R +
    2 * ((p + 1) * dist (X.midpoint_def OnePoint.infty) (R.midpoint_def OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := exists_weighted_element hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have total_coeff_degree : ∀ Z : full_equivalence_data a, field_extension_degree Z (to_multilinear_map R) = (p - 1) * field_extension_degree Z w := fun Z => by
    have h₁ : field_extension_degree Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * field_extension_degree Z w := transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := S_difference_bound_by_distance h
  rw [total_coeff_degree, total_coeff_degree, hw.frame_sum_formula h, hw.frame_sum_formula R.equiv_relation_reflexive, between_distance_formula (Le.Le_refl R) R.equiv_relation_reflexive R.equiv_relation_reflexive] at h₁
  linarith

section cone_module_product_expansion
variable (hc : all_four_evals_vanish T T') (hW : good_tuple_structure_growth_sequence_moments (((p : ℝ≥0) + 1) • G) T' W) (hW' : good_tuple_structure_growth_sequence_moments ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem subordinate_pair : all_four_evals_vanish G T ∧ all_four_evals_vanish G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨collinear_smul_left_cancel hk (hW.symm.triangle_mem_left_third hc.symm (between_collinear_right hW')), collinear_smul_left_cancel hk hW.1⟩

omit hc in
theorem pairing_identity_collinear_betweenness_and_frame_decomposition_2 {Z : full_equivalence_data a} (hG : all_four_evals_vanish G Z) (hL : all_four_evals_vanish L Z) (hT : all_four_evals_vanish T Z) (hT' : all_four_evals_vanish T' Z) :
    (p + 1) * f_zero_distance G Z + f_zero_distance T' Z = 2 * f_zero_distance L Z + f_zero_distance T Z := by
  have h₁ := hW.f_zero_distance (le_smul_left hG _) hT'
  have h₂ := hW'.f_zero_distance (le_smul_left hL _) hT
  rw [inner_product_smul_left_inner_product_convergence] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end cone_module_product_expansion

theorem star_one_decomposition_bounded_linear_combination_extremality (hL : L.is_extremal_condition) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : Le T (c • L))
    (hT' : Le T' (c • L)) (hc : all_four_evals_vanish T T') (h0 : f_zero_distance T T' = 0) (hW : good_tuple_structure_growth_sequence_moments (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : good_tuple_structure_growth_sequence_moments ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (onepoint_embedding_zmodp_to_k p s) = T.midpoint_def s ⊞₂ T'.midpoint_def s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨subordinate_pair_2, subordinate_pair_3⟩ := subordinate_pair hc hW hW'
  have bound_result_2 := h₁.Le_implies_mem
  have h_le_smul_symm := (le_smul_collinear hT).symm
  have le_smul_symm := (le_smul_collinear hT').symm
  have gb_result := pairing_identity_collinear_betweenness_and_frame_decomposition_2 hW hW' G.equiv_relation_reflexive bound_result_2.symm subordinate_pair_2.symm subordinate_pair_3.symm
  have eL := pairing_identity_collinear_betweenness_and_frame_decomposition_2 hW hW' bound_result_2 L.equiv_relation_reflexive h_le_smul_symm.symm le_smul_symm.symm
  have eT := pairing_identity_collinear_betweenness_and_frame_decomposition_2 hW hW' subordinate_pair_2 h_le_smul_symm T.equiv_relation_reflexive hc.symm
  have h_pairing_collinear := pairing_identity_collinear_betweenness_and_frame_decomposition_2 hW hW' subordinate_pair_3 le_smul_symm hc T'.equiv_relation_reflexive
  rw [inner_product_symmetry_inner_product_convergence T' T, h0] at eT
  rw [h0] at h_pairing_collinear
  obtain ⟨ξ, hξ⟩ := existence_of_w_for_L hL hT
  have pairing_eq_f_zero : field_extension_degree G ξ = f_zero_distance T T / 2 := by
    rw [hξ.deg G bound_result_2, cross_ratio_symm, between_distance_formula h₁ subordinate_pair_2 h_le_smul_symm]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).is_extremal_condition := by simpa only [zpow_neg_one] using hL.integer_power_smul_preserves hM (-1)
  have h₂' : Le ((p : ℝ≥0)⁻¹ • L) G := by simpa only [smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨index_map_x, neg_varpi_le_xi⟩ := existence_of_w_for_L (G := T') (c := c * p) hL' (by rwa [← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, smul_smul_inv_cancel hp])
  have pairing_eq_zero_dist : field_extension_degree G index_map_x = f_zero_distance T' T' / 2 := by
    rw [neg_varpi_le_xi.deg G h₂'.Le_implies_mem.symm, between_distance_formula h₂' (le_smul_left le_smul_symm _) subordinate_pair_3, inner_product_smul_left_inner_product_convergence]
    have : f_zero_distance T' T' = 2 * f_zero_distance L T' - (p + 1) * f_zero_distance G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have total_coeff_degree : field_extension_degree G ξ + field_extension_degree G index_map_x ≤ field_extension_degree G (ξ ⊞₂ index_map_x) := transcendental_extension_transcendental_valuation_approximation_2.finite_height_sup_additivity_prop _ _ hξ.fin neg_varpi_le_xi.fin
  have hip : inner_product_form ξ index_map_x ≤ 0 := by
    simpa only [hξ.fib, neg_varpi_le_xi.fib, cross_eval_same_index hc, h0, zero_div] using transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation ξ index_map_x (onepoint_embedding_zmodp_to_k p s)
  have h_red := norm_add_sq_x ξ index_map_x
  rw [hξ.rep_norm_squared, neg_varpi_le_xi.rep_norm_squared] at h_red
  have hS : G.S ^ 2 ≤ f_zero_distance T T / 2 + f_zero_distance T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ distance_p1X_2L G L ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (S_le_distance hM G hL) 2
    rw [distance_squared_formula_bounded_linear_combination_extremality_2 bound_result_2, ← bilinear_form_self_eq_sq, ← bilinear_form_self_eq_sq] at h₃
    rw [inner_product_symmetry_inner_product_convergence T' G, inner_product_symmetry_inner_product_convergence L G, inner_product_symmetry_inner_product_convergence T G] at gb_result
    rw [inner_product_symmetry_inner_product_convergence T' L, inner_product_symmetry_inner_product_convergence T L] at eL
    nlinarith
  have hh : ξ ⊞₂ index_map_x = to_multilinear_map G := (pairing_property_of_map G).eq_of_le_and_rev_le (hξ.fin.box neg_varpi_le_xi.fin) (by
    change _ ≤ 2 * field_extension_degree G (ξ ⊞₂ index_map_x) - _
    rw [lift_finset_norm_squared_formula]
    linarith)
  have inner_product_nonneg : 0 ≤ inner_product_form ξ index_map_x := by
    rw [hh, self_equals_S_squared_collinear_betweenness_and_frame_decomposition_2] at total_coeff_degree
    rw [hh, lift_finset_norm_squared_formula] at h_red
    linarith
  rw [← star_one_evaluation_identity, ← hh, transcendental_extension_transcendental_valuation_approximation_2.map_add_under_bound, hξ.fib, neg_varpi_le_xi.fib]
  rwa [hξ.fib, neg_varpi_le_xi.fib, cross_eval_same_index hc, h0, zero_div]

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
