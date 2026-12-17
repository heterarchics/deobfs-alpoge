module

public import Proofs.projective_line_bilinear_form

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {G B L Z : full_equivalence_data a} {w η : linear_recurrence_and_polynomial_bounds p M}
structure frame_metric_structure (L G : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) : Prop where
  fin : η.martingale_integrable
  norm_sq_of_G_eq_j_times_v : p_adic_norm_formula η ^ 2 = f_zero_distance G G / 2
  full : ∀ s, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (G.half_sum_def s) η = f_zero_distance G G / 2
  con : ∀ s, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (L.half_sum_def s) η = f_zero_distance L G / 2
  dg : η.digit_weighted_with_piecewise_gamma = f_zero_distance L G
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem embedding_injective_collinear_betweenness_and_frame_decomposition {s t : OnePoint (ZMod p)} (h : s ≠ t) : proportional_entries_from (K := K) p s ≠ proportional_entries_from p t :=
  (proportional_entries_from p).injective.ne h
namespace frame_metric_structure
theorem param_matrix (h : frame_metric_structure L G η) {s t u} (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (htu : t ≠ u) :
    Frame η (proportional_entries_from p s) (proportional_entries_from p t) (proportional_entries_from p u) (L.half_sum_def s) (L.half_sum_def t) (G.half_sum_def u) :=
  ⟨embedding_injective_collinear_betweenness_and_frame_decomposition hst, embedding_injective_collinear_betweenness_and_frame_decomposition transcendence_basis_implies_intermediate_field_generation, embedding_injective_collinear_betweenness_and_frame_decomposition htu, L.distinct_index_orthogonality hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [norm_squared_half_of_f_zero G u, h.norm_sq_of_G_eq_j_times_v, h.full u]⟩
theorem box_sum_over_finite_set (h : frame_metric_structure L G η) (s) : η.box_sum_over_finite_set (proportional_entries_from p s) = G.half_sum_def s :=
  pairing_equality_implies_projection (by linarith [norm_squared_half_of_f_zero G s, h.norm_sq_of_G_eq_j_times_v, h.full s])
theorem frame_value_subtraction (h : frame_metric_structure L G η) (one_point_weighted_sum_probabilistic_independence_bounds : all_four_evals_vanish Z L) (s) :
    martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (Z.half_sum_def s) η = f_zero_distance L G / 2 - cross_ratio_def Z L G := by
  obtain ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩ := one_point_zmod_has_three_distinct_elements s
  rw [(h.param_matrix hst transcendence_basis_implies_intermediate_field_generation htu).frame_value_subtraction (triple_product_same_index_combined_element_construction one_point_weighted_sum_probabilistic_independence_bounds hst), h.con, expansion_bounded_linear_combination_extremality Z L G hst transcendence_basis_implies_intermediate_field_generation htu]
  ring
theorem as_sum_minus_const (h : frame_metric_structure L G η) (one_point_weighted_sum_probabilistic_independence_bounds : all_four_evals_vanish Z L) :
    degree_2 Z η = (p - 1) * f_zero_distance L G / 2 - (p + 1) * cross_ratio_def Z L G := by
  rw [adelic_transcendence_setup.as_sum_minus_const, Finset.sum_congr rfl fun s _ => h.frame_value_subtraction one_point_weighted_sum_probabilistic_independence_bounds s, sum_over_equals_indexed_sum, h.dg]
  ring
end frame_metric_structure
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem uniform_bound_rigidity {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have cubic_diophantine_bound_for_helper_fn : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, monic_root_height_bound, hst⟩ := one_point_zmod_has_three_distinct_elements r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, monic_root_height_bound]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, onepoint_image_card_eq_k, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := one_point_zmod_has_three_distinct_elements (OnePoint.infty : OnePoint (ZMod p))
  rw [Finset.sum_congr rfl fun s _ => cubic_diophantine_bound_for_helper_fn s, sum_over_equals_indexed_sum] at h
  exact ⟨cubic_diophantine_bound_for_helper_fn, by linarith [hD s t hst, cubic_diophantine_bound_for_helper_fn s, cubic_diophantine_bound_for_helper_fn t]⟩
theorem exists_self_frame_metric (hL : L.is_extremal_condition) :
    ∃ w : linear_recurrence_and_polynomial_bounds p M, frame_metric_structure L L w ∧ ((p : ℝ≥0) - 1) • w = base_structure_exists L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le), NNReal.coe_natCast,
      NNReal.coe_one]
  have hc0 : (p : ℝ≥0) - 1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    exact ne_of_gt (by linarith [p_at_least_two (p := p)])
  set w := ((p : ℝ≥0) - 1)⁻¹ • base_structure_exists L
  have hU := (S_characterization_via_infty L).1 hL
  have hfin : w.martingale_integrable := (quadratic_form_optimality_evaluation L).fin.smul _
  have norm_sq_bound_5 : p_adic_norm_formula w ^ 2 = f_zero_distance L L / 2 := by
    rw [norm_smul_nnreal, lifted_sum_norm_squared, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [p_at_least_two (p := p)]), one_mul, norm_squared_half_of_f_zero]
  have hd : w.digit_weighted_with_piecewise_gamma = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * (base_structure_exists L).digit_weighted_with_piecewise_gamma := by
    simp only [w, martingale_type_via_monotone_linear_growth.digit_weighted_with_piecewise_gamma, martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have total_coeff_degree := self_equals_S_squared_collinear_betweenness_and_frame_decomposition_3 L
  rw [as_sum_minus_const, hU, mul_pow, norm_squared_half_of_f_zero] at total_coeff_degree
  have hx : ∀ s, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (L.half_sum_def s) w ≤ f_zero_distance L L / 2 := fun s => by
    linarith [pairing_am_gm_inequality (proportional_entries_from p s) (L.half_sum_def s) w, norm_squared_half_of_f_zero L s]
  obtain ⟨cubic_diophantine_bound_for_helper_fn, hD⟩ := uniform_bound_rigidity hx
    (fun s t hst => subadditivity_of_pairing_bound (embedding_injective_collinear_betweenness_and_frame_decomposition hst) (L.distinct_index_orthogonality hst) hfin) (by
    simp only [w, martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, ← Finset.mul_sum, hd, ← mul_sub, total_coeff_degree, NNReal.coe_inv, hc]
    field_simp
    rfl)
  refine ⟨w, ⟨hfin, norm_sq_bound_5, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, by rw [hD]; ring⟩, ?_⟩
  rw [_root_.smul_smul, mul_inv_cancel₀ hc0, _root_.one_smul]
section
variable (hw : frame_metric_structure L L w) (h : structured_height_bound G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_decomposition_collinear_betweenness_and_frame_decomposition :
    f_zero_distance L G = f_zero_distance G G + f_zero_distance B G ∧ f_zero_distance L B = f_zero_distance B G + f_zero_distance B B ∧ f_zero_distance L L = f_zero_distance L G + f_zero_distance L B := by
  have bound_result : all_four_evals_vanish G L := Le.sub_right_in ⟨B, h⟩
  have h_alg_indep_basis : all_four_evals_vanish B L := Le.sub_right_in ⟨G, h.symm⟩
  refine ⟨h.f_zero_distance G.reflexive_bounded_linear_combination_extremality h.1.symm, ?_, ?_⟩
  · rw [h.f_zero_distance h.1 B.reflexive_bounded_linear_combination_extremality, inner_product_symmetry_inner_product_convergence G B]
  · rw [h.f_zero_distance bound_result h_alg_indep_basis, inner_product_symmetry_inner_product_convergence G L, inner_product_symmetry_inner_product_convergence B L]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem section_decomposition_collinear_betweenness_and_frame_decomposition {c e} (hce : c ≠ e) : G.half_sum_def c = L.half_sum_def c ⊞₂ B.half_sum_def e := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition_collinear_betweenness_and_frame_decomposition h
  have hsq : p_adic_norm_formula (L.half_sum_def c ⊞₂ B.half_sum_def e) ^ 2 = f_zero_distance G G / 2 := by
    rw [norm_sq_expansion, norm_squared_half_of_f_zero, norm_squared_half_of_f_zero, bilinear_form_eval_diff_index (Le.sub_right_in ⟨G, h.symm⟩).symm hce]
    linarith
  refine op_characterization (le_of_eq ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1
    (by rw [hsq, norm_squared_half_of_f_zero]))) ?_
  rw [hsq, bilinear_form_eval_same_index (Le.sub_right_in ⟨B, h⟩), bilinear_form_eval_diff_index h.1 hce, inner_product_symmetry_inner_product_convergence G L, inner_product_symmetry_inner_product_convergence G B]
  linarith
include hw
theorem weight_negative_pairing (e) : fin_sum_inclusion w (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)) = -f_zero_distance L B / 2 := by
  obtain ⟨t, u, het, h_u_distinct, htu⟩ := one_point_zmod_has_three_distinct_elements e
  rw [(hw.param_matrix het h_u_distinct htu).frame_distance_equality (triple_product_same_index_combined_element_construction (Le.sub_right_in ⟨G, h.symm⟩) het),
    bilinear_form_eval_diff_index (Le.sub_right_in ⟨G, h.symm⟩).symm h_u_distinct.symm]
theorem join_squared_norm (e) : p_adic_norm_formula (w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)) ^ 2 = f_zero_distance G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition_collinear_betweenness_and_frame_decomposition h
  rw [norm_sq_expansion, ← norm_sq_eq_sq_norm (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ _), martingale_type_via_monotone_linear_growth.frame_distance_equality, norm_sq_eq_sq_norm, weight_negative_pairing hw h, hw.norm_sq_of_G_eq_j_times_v,
    norm_squared_half_of_f_zero]
  linarith
theorem join_frame_inequality {s e c} (orthogonal_bracket_yields_scalar : s ≠ e) (eval2_homogeneous_scaling_compatible_embedding_lifting : s ≠ c) (valued_unique_under_divisibility : e ≠ c) :
    Frame (w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)) (proportional_entries_from p s) (proportional_entries_from p e) (proportional_entries_from p c) (L.half_sum_def s) (L.half_sum_def e)
      (G.half_sum_def c) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition_collinear_betweenness_and_frame_decomposition h
  have h_log_le_3 := (Le.sub_right_in ⟨G, h.symm⟩).symm
  have h_extra_10 := inner_product_symmetry_inner_product_convergence G B
  have hfin := hw.fin.box (module_element_is_in_span (B.half_sum_def e))
  have key := three_point_cocycle_shift_inequality (embedding_injective_collinear_betweenness_and_frame_decomposition orthogonal_bracket_yields_scalar) (embedding_injective_collinear_betweenness_and_frame_decomposition eval2_homogeneous_scaling_compatible_embedding_lifting) (embedding_injective_collinear_betweenness_and_frame_decomposition valued_unique_under_divisibility) (L.half_sum_def s) (L.half_sum_def e) (G.half_sum_def c)
    (B.half_sum_def e) hw.fin
  have hc := martingale_type_via_monotone_linear_growth.height_subadditivity_limit w (proportional_entries_from p c) (L.half_sum_def c) (B.half_sum_def e)
  rw [← section_decomposition_collinear_betweenness_and_frame_decomposition h valued_unique_under_divisibility.symm, hw.con, hermitian_trace_form_symmetric, weight_negative_pairing hw h] at hc
  rw [hw.con, hw.con, hw.dg, bilinear_form_eval_diff_index h_log_le_3 orthogonal_bracket_yields_scalar, bilinear_form_eval_same_index h_log_le_3, bilinear_form_eval_diff_index h.1 valued_unique_under_divisibility.symm] at key
  have two := subadditivity_of_pairing_bound (embedding_injective_collinear_betweenness_and_frame_decomposition orthogonal_bracket_yields_scalar) (L.distinct_index_orthogonality orthogonal_bracket_yields_scalar) hfin
  have up := pairing_am_gm_inequality (proportional_entries_from p c) (G.half_sum_def c) (w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e))
  rw [norm_squared_half_of_f_zero, join_squared_norm hw h] at up
  refine ⟨embedding_injective_collinear_betweenness_and_frame_decomposition orthogonal_bracket_yields_scalar, embedding_injective_collinear_betweenness_and_frame_decomposition eval2_homogeneous_scaling_compatible_embedding_lifting, embedding_injective_collinear_betweenness_and_frame_decomposition valued_unique_under_divisibility, L.distinct_index_orthogonality orthogonal_bracket_yields_scalar, hfin, by linarith, ?_⟩
  rw [norm_squared_half_of_f_zero, join_squared_norm hw h]
  linarith
theorem weight_lower_bound_collinear_betweenness_and_frame_decomposition (e) : f_zero_distance L G / 2 ≤ fin_sum_inclusion w (w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition_collinear_betweenness_and_frame_decomposition h
  linarith [additive_pairing w w (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)), norm_sq_eq_sq_norm w, hw.norm_sq_of_G_eq_j_times_v, weight_negative_pairing hw h e]
theorem join_independent_of_point (s e) : w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def s) = w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e) := by
  rcases eq_or_ne s e with rfl | orthogonal_bracket_yields_scalar
  · rfl
  obtain ⟨c, eval2_homogeneous_scaling_compatible_embedding_lifting, valued_unique_under_divisibility⟩ := exists_distinct_point s e
  have hcst := (join_frame_inequality hw h orthogonal_bracket_yields_scalar eval2_homogeneous_scaling_compatible_embedding_lifting valued_unique_under_divisibility).frame_distance_equality (triple_product_same_index_combined_element_construction (Le.sub_right_in ⟨G, h.symm⟩) orthogonal_bracket_yields_scalar)
  rw [bilinear_form_eval_diff_index h.1 eval2_homogeneous_scaling_compatible_embedding_lifting.symm] at hcst
  have := additive_pairing (w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)) w (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def s))
  refine norm_equality_from_bound ?_
  rw [join_squared_norm hw h, join_squared_norm hw h, hermitian_trace_form_symmetric]
  linarith [weight_lower_bound_collinear_betweenness_and_frame_decomposition hw h e, hermitian_trace_form_symmetric w (w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)), (pairing_decomposition_collinear_betweenness_and_frame_decomposition h).1,
    inner_product_symmetry_inner_product_convergence G B]
theorem join_satisfies_frame_metric (e) : frame_metric_structure L G (w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)) := by
  set ξ := w ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.half_sum_def e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (proportional_entries_from p s) (proportional_entries_from p t) (proportional_entries_from p u) (L.half_sum_def s) (L.half_sum_def t) (G.half_sum_def u) :=
    fun hst transcendence_basis_implies_intermediate_field_generation htu => by have := join_frame_inequality hw h hst transcendence_basis_implies_intermediate_field_generation htu; rwa [join_independent_of_point hw h _ e] at this
  have full : ∀ s, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (G.half_sum_def s) ξ = f_zero_distance G G / 2 := fun s => by
    obtain ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩ := one_point_zmod_has_three_distinct_elements s
    have := (fr htu hst.symm transcendence_basis_implies_intermediate_field_generation.symm).full
    have up := pairing_am_gm_inequality (proportional_entries_from p s) (G.half_sum_def s) ξ
    rw [norm_squared_half_of_f_zero, join_squared_norm hw h] at this up
    linarith
  have con : ∀ s, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (L.half_sum_def s) ξ = f_zero_distance L G / 2 := fun s => by
    obtain ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩ := one_point_zmod_has_three_distinct_elements s
    have := (fr hst transcendence_basis_implies_intermediate_field_generation htu).frame_value_subtraction (triple_product_same_index_combined_element_construction (Le.sub_right_in ⟨B, h⟩) hst)
    rw [full, ← neg_neg (fin_sum_inclusion _ _), ← expansion_bounded_linear_combination_extremality G L G hst transcendence_basis_implies_intermediate_field_generation htu, symmetry_bounded_linear_combination_extremality, special_value_bounded_linear_combination_extremality h h.1.symm] at this
    linarith [(pairing_decomposition_collinear_betweenness_and_frame_decomposition h).1]
  obtain ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩ := one_point_zmod_has_three_distinct_elements (OnePoint.infty : OnePoint (ZMod p))
  have := (fr hst transcendence_basis_implies_intermediate_field_generation htu).dg
  have two := subadditivity_of_pairing_bound (embedding_injective_collinear_betweenness_and_frame_decomposition hst) (L.distinct_index_orthogonality hst) (fr hst transcendence_basis_implies_intermediate_field_generation htu).fin
  exact ⟨(fr hst transcendence_basis_implies_intermediate_field_generation htu).fin, join_squared_norm hw h e, full, con, by linarith [con OnePoint.infty, con t]⟩
end
end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
