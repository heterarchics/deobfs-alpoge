module

public import Proofs.kernel_equivariance_local
public import Proofs.convex_cone_partial_sums
import Proofs.probabilistic_independence_bounds_4
import Proofs.probabilistic_independence_bounds_5
import Proofs.normed_cone_structure
import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) [W.IsDense] {Γ Δ Θ : Type}

namespace Bracket

theorem scaled_vector_satisfies_bracket_operations_and_norm_bounds_2 {c : product_finite_type → Δ} (hc : Loc c) (ρ : ℝ≥0) : stabilizer_of_coloring c (ρ • kernel_quotient_path_construction W c) :=
  (fixed_set_of_cocycle_nonempty_closed c).1.smul ρ _ (W_Z_satisfies_predicate hc)

theorem zero_is_in_cone : is_nonpositive_on_special_set (0 : W.M.F) := fun p _ => by simp

theorem scaled_vector_satisfies_bracket_operations_and_norm_bounds_3 {c : product_finite_type → Δ} (hc : Loc c) (ρ : ℝ≥0) : is_nonpositive_on_special_set (ρ • kernel_quotient_path_construction W c) :=
  (loc_implies_of_construction hc).smul ρ

theorem bracket_scalar_addition (y : W.M.F) (m : ℝ≥0) : y ⊞₂ m • y = (1 + m) • y := by
  rw [← op_smul_add, one_smul]

theorem bracket_iterated_scalar_combination {Z : product_finite_type → Θ} {c : product_finite_type → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_alpha_coord_eq : is_nonpositive_on_special_set x)
    (hx : stabilizer_of_coloring Z x) (m : ℝ≥0) : (x ⊞₂ kernel_quotient_path_construction W c) ⊞₂ m • kernel_quotient_path_construction W c = x ⊞₂ (1 + m) • kernel_quotient_path_construction W c := by
  have h := (pythagorean_indep_families hZc h_alpha_coord_eq (zero_is_in_cone W) (by rwa [op_zero_right]) hx (fixed_set_of_cocycle_nonempty_closed Z).1.zero (W_Z_satisfies_predicate (W := W) hc)
    (scaled_vector_satisfies_bracket_operations_and_norm_bounds_2 W hc m)).2.2
  rw [midpoint_zero_left, op_zero_right] at h
  rw [h, bracket_scalar_addition]

theorem bracket_inner_product_equals_Hc {Z : product_finite_type → Θ} {c : product_finite_type → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_alpha_coord_eq : is_nonpositive_on_special_set x)
    (hx : stabilizer_of_coloring Z x) : inner_product_form (kernel_quotient_path_construction W c) (x ⊞₂ kernel_quotient_path_construction W c) = H c := by
  have h := (pythagorean_indep_families hZc (zero_is_in_cone W) h_alpha_coord_eq (by rwa [midpoint_zero_left]) (fixed_set_of_cocycle_nonempty_closed Z).1.zero hx (W_Z_satisfies_predicate (W := W) hc)
    (W_Z_satisfies_predicate (W := W) hc)).2.1
  rw [midpoint_zero_left, zero_cone_shift_subtraction_properties, zero_add, norm_sq_eq_sq_norm, norm_sq_W_eq_H hc] at h
  exact h

theorem single_map_norm_bound {c : product_finite_type → Δ} (hc : Loc c) {T : ℝ} (hT : H c ≤ T) : norm_from_origin (kernel_quotient_path_construction W c) ≤ Real.sqrt T := by
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W c)), norm_sq_W_eq_H hc]
  exact Real.sqrt_le_sqrt hT

end Bracket

open Bracket

theorem main_inequality_three_families {U : product_finite_type → Γ} {V : product_finite_type → Δ} {Z : product_finite_type → Θ} (hU : Loc U) (hV : Loc V) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hUV : Indep U V) (h_shifted_indep : Indep (shifted_pair Z U) V) {a x : W.M.F} (ha : a.step_mean = 0) (h_alpha_coord_eq : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (coroot_commutes_with_other_e : 0 ≤ e') (h_sub_map_le_sub : H U ≤ T) (special_repr_impl : H V ≤ T)
    (hd : dist (a ⊞₂ kernel_quotient_path_construction W V) (x ⊞₂ kernel_quotient_path_construction W V) ≤ e) (h_lift_preserves_pair : inner_product_form a (kernel_quotient_path_construction W (shifted_pair U V)) ≤ e')
    (ideal_restriction_norm_bound : 0 ≤ inner_product_form a (kernel_quotient_path_construction W U) + e') :
    inner_product_form x (kernel_quotient_path_construction W U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  obtain ⟨l, l_eq_x⟩ : ∃ l : ℝ≥0, (l : ℝ) = Λ := ⟨⟨Λ, by linarith⟩, rfl⟩
  have l_ne_one : (1 : ℝ≥0) ≤ l := by rw [← NNReal.coe_le_coe, l_eq_x, NNReal.coe_one]; exact hΛ
  obtain ⟨m, hlm, h_abs_m_eq⟩ : ∃ m : ℝ≥0, 1 + m = l ∧ (m : ℝ) = Λ - 1 :=
    ⟨l - 1, add_tsub_cancel_of_le l_ne_one, by rw [NNReal.coe_sub l_ne_one, NNReal.coe_one, l_eq_x]⟩
  have hm0 : (0 : ℝ) ≤ m := m.2
  have h_gauss_additivity := indep_pair_map_add_and_orthogonal (W := W) hUV
  have h_param_10 : is_nonpositive_on_special_set (kernel_quotient_path_construction W U) := loc_implies_of_construction hU
  have h_disj_property : is_nonpositive_on_special_set (kernel_quotient_path_construction W V) := loc_implies_of_construction hV
  have hfU : stabilizer_of_coloring U (kernel_quotient_path_construction W U) := W_Z_satisfies_predicate hU
  have h_f_property : stabilizer_of_coloring V (kernel_quotient_path_construction W V) := W_Z_satisfies_predicate hV
  have h_entropy_nonneg_2 : 0 ≤ H U := entropy_nonneg_of_random_variable U
  have entropy_nonneg : 0 ≤ H V := entropy_nonneg_of_random_variable V
  have valuation_subring_integral : 0 ≤ T := h_entropy_nonneg_2.trans h_sub_map_le_sub
  have hsplit : (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) ⊞₂ m • (kernel_quotient_path_construction W U) = l • kernel_quotient_path_construction W (shifted_pair U V) := by
    have h := (pythagorean_indep_families hUV h_param_10 (h_param_10.smul m) (by rw [bracket_scalar_addition]; exact h_param_10.smul _) hfU
      ((fixed_set_of_cocycle_nonempty_closed U).1.smul m _ hfU) ((fixed_set_of_cocycle_nonempty_closed V).1.smul l _ h_f_property) (fixed_set_of_cocycle_nonempty_closed V).1.zero).2.2
    rw [op_zero_right, op_zero_right, bracket_scalar_addition, hlm] at h
    rw [h, h_gauss_additivity.1, smul_dist_add]
  have h_sum_le_tower : inner_product_form a (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) ≤ (2 * Λ - 1) * e' := by
    have h1 := additive_pairing a (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) (m • (kernel_quotient_path_construction W U))
    rw [hsplit, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, l_eq_x, h_abs_m_eq] at h1
    have h2 : (Λ - 1) * (-e') ≤ (Λ - 1) * inner_product_form a (kernel_quotient_path_construction W U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Λ * inner_product_form a (kernel_quotient_path_construction W (shifted_pair U V)) ≤ Λ * e' := mul_le_mul_of_nonneg_left h_lift_preserves_pair (by linarith)
    nlinarith
  have hng : norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) ^ 2 = H U + Λ ^ 2 * H V := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, h_gauss_additivity.2, norm_sq_W_eq_H hU, mul_pow, norm_sq_W_eq_H hV, l_eq_x]
    ring
  have h_support_subset_5 : norm_from_origin (kernel_quotient_path_construction W V) ^ 2 = H V := norm_sq_W_eq_H hV
  have g_le_n : 2 * Λ * (norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) * norm_from_origin (kernel_quotient_path_construction W V) - Λ * H V) ≤ H U := by
    have hG := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V)
    have hN := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W V)
    have hsq : (2 * Λ * (norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) * norm_from_origin (kernel_quotient_path_construction W V))) ^ 2 ≤ (2 * Λ ^ 2 * H V + H U) ^ 2 := by
      have : (2 * Λ * (norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) * norm_from_origin (kernel_quotient_path_construction W V))) ^ 2 = 4 * Λ ^ 2 * ((H U + Λ ^ 2 * H V) * H V) := by
        rw [← hng, ← h_support_subset_5]; ring
      rw [this]; nlinarith [sq_nonneg (H U)]
    have hR : 0 ≤ 2 * Λ ^ 2 * H V + H U := add_nonneg (mul_nonneg (by positivity) entropy_nonneg) h_entropy_nonneg_2
    have hL : 0 ≤ 2 * Λ * (norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) * norm_from_origin (kernel_quotient_path_construction W V)) := mul_nonneg (by linarith) (mul_nonneg hG hN)
    have factorization_eq : 2 * Λ * (norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) * norm_from_origin (kernel_quotient_path_construction W V)) ≤ 2 * Λ ^ 2 * H V + H U := by nlinarith
    nlinarith [factorization_eq]
  have h1 : inner_product_form (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W U) + Λ * inner_product_form (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W V) ≤ inner_product_form (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) := by
    have := additive_pairing (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W U) (l • (kernel_quotient_path_construction W V))
    rwa [inner_smul_right_normed_cone_structure, l_eq_x] at this
  have h2 : inner_product_form (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) ≤ inner_product_form a (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) + norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) * norm_from_origin (kernel_quotient_path_construction W V) := by
    have := inner_lipschitz_in_second_arg (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) (a ⊞₂ (kernel_quotient_path_construction W V)) a
    rw [dist_comm, dist_op_right, inner_symm_normed_cone_structure (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V), inner_symm_normed_cone_structure (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V)] at this
    linarith
  have h_stabilizer_37 : stabilizer_of_coloring (shifted_pair Z U) x := hx.mono (independent_family_measure.indep_left Z U)
  have stabilizer_fixed_point : stabilizer_of_coloring (shifted_pair Z U) (kernel_quotient_path_construction W U) := hfU.mono (independent_family_measure.indep_right Z U)
  have term_nsikaa := h_shifted_indep.symm
  have h5 : inner_product_form (x ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W U) = inner_product_form x (kernel_quotient_path_construction W U) := by
    have h := (pythagorean_indep_families term_nsikaa h_disj_property (zero_is_in_cone W) (by rwa [op_zero_right]) h_f_property (fixed_set_of_cocycle_nonempty_closed V).1.zero h_stabilizer_37 stabilizer_fixed_point).2.1
    rwa [midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add, op_commutativity] at h
  have reduction_coordinate_height_dichotomy : inner_product_form (x ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W V) = H V := by
    have h := (pythagorean_indep_families term_nsikaa h_disj_property h_disj_property (by rw [show (kernel_quotient_path_construction W V) ⊞₂ (kernel_quotient_path_construction W V) = (1 + 1 : ℝ≥0) • (kernel_quotient_path_construction W V) by rw [← op_smul_add, one_smul]]; exact h_disj_property.smul _) h_f_property h_f_property h_stabilizer_37
      (fixed_set_of_cocycle_nonempty_closed (shifted_pair Z U)).1.zero).2.1
    rwa [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero, norm_sq_eq_sq_norm, h_support_subset_5, op_commutativity] at h
  have h_mul_le_26 : norm_from_origin (kernel_quotient_path_construction W U) ≤ Real.sqrt T := single_map_norm_bound W hU h_sub_map_le_sub
  have h_boundary_result : norm_from_origin (kernel_quotient_path_construction W V) ≤ Real.sqrt T := single_map_norm_bound W hV special_repr_impl
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hdU : inner_product_form (x ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W U) ≤ inner_product_form (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W U) + Real.sqrt T * e := by
    have h := cross_inner_product_approx (kernel_quotient_path_construction W U) (a ⊞₂ (kernel_quotient_path_construction W V)) (x ⊞₂ (kernel_quotient_path_construction W V))
    have h' : norm_from_origin (kernel_quotient_path_construction W U) * dist (a ⊞₂ (kernel_quotient_path_construction W V)) (x ⊞₂ (kernel_quotient_path_construction W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_mul_le_26 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [inner_symm_normed_cone_structure (kernel_quotient_path_construction W U), inner_symm_normed_cone_structure (kernel_quotient_path_construction W U)] at h
    linarith [(abs_le.mp h).1]
  have h_derivative : inner_product_form (x ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W V) ≤ inner_product_form (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W V) + Real.sqrt T * e := by
    have h := cross_inner_product_approx (kernel_quotient_path_construction W V) (a ⊞₂ (kernel_quotient_path_construction W V)) (x ⊞₂ (kernel_quotient_path_construction W V))
    have h' : norm_from_origin (kernel_quotient_path_construction W V) * dist (a ⊞₂ (kernel_quotient_path_construction W V)) (x ⊞₂ (kernel_quotient_path_construction W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_boundary_result hd dist_nonneg (Real.sqrt_nonneg T)
    rw [inner_symm_normed_cone_structure (kernel_quotient_path_construction W V), inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at h
    linarith [(abs_le.mp h).1]
  rw [h5] at hdU
  rw [reduction_coordinate_height_dichotomy] at h_derivative
  have h_inner_product_bound_3 : Λ * H V ≤ Λ * inner_product_form (a ⊞₂ (kernel_quotient_path_construction W V)) (kernel_quotient_path_construction W V) + Λ * (Real.sqrt T * e) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_derivative (by linarith)
  have h_norm_nonzero : 0 < 2 * Λ := by linarith
  have hq : norm_from_origin (kernel_quotient_path_construction W U ⊞₂ l • kernel_quotient_path_construction W V) * norm_from_origin (kernel_quotient_path_construction W V) - Λ * H V ≤ T / (2 * Λ) := by
    rw [le_div_iff₀ h_norm_nonzero]; nlinarith
  nlinarith

theorem inner_product_bound_via_norm_difference {c : product_finite_type → Δ} {Z : product_finite_type → Θ} (hc : Loc c) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.step_mean = 0) (hx' : x'.step_mean = 0) (h_alpha_coord_eq : is_nonpositive_on_special_set x') (hfix : stabilizer_of_coloring Z x') {e e' T : ℝ}
    (h_continuous_on : H c ≤ T) (hna : norm_from_origin a ≤ 2 * Real.sqrt T) (hnx : norm_from_origin x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c) ≤ e) (hn : |norm_from_origin a ^ 2 - norm_from_origin x' ^ 2| ≤ e') :
    |inner_product_form a (kernel_quotient_path_construction W c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  have hH : norm_from_origin (kernel_quotient_path_construction W c) ^ 2 = H c := norm_sq_W_eq_H hc
  have valuation_subring_integral : 0 ≤ T := (entropy_nonneg_of_random_variable c).trans h_continuous_on
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt valuation_subring_integral
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hx0 : inner_product_form x' (kernel_quotient_path_construction W c) = 0 := inner_indep_families_zero hZc h_alpha_coord_eq hfix (W_Z_satisfies_predicate hc)
  have hA := norm_sq_expansion a (kernel_quotient_path_construction W c)
  have hB := norm_sq_expansion x' (kernel_quotient_path_construction W c)
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hAB : |norm_from_origin (a ⊞₂ kernel_quotient_path_construction W c) - norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c)| ≤ e :=
    (abs_dist_sub_le (a ⊞₂ kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c) 0).trans hd
  have hB0 := norm_nonneg_normed_cone_structure_3 (x' ⊞₂ kernel_quotient_path_construction W c)
  have h_poly_coeff_nonneg := norm_nonneg_normed_cone_structure_3 (a ⊞₂ kernel_quotient_path_construction W c)
  have p_adic_instances : norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c) ≤ 3 * Real.sqrt T := by
    have hx2 : norm_from_origin x' ^ 2 ≤ 4 * T := by
      have := mul_le_mul hnx hnx (norm_nonneg_normed_cone_structure_3 x') (by positivity)
      nlinarith
    have etale_lifting_3 : norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c) ^ 2 ≤ (3 * Real.sqrt T) ^ 2 := by
      rw [hB, hx0, hH]; nlinarith
    nlinarith
  have hsum : norm_from_origin (a ⊞₂ kernel_quotient_path_construction W c) + norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c) ≤ 6 * Real.sqrt T + e := by
    linarith [(abs_le.mp hAB).2]
  have v_le_bound_expr : |norm_from_origin (a ⊞₂ kernel_quotient_path_construction W c) ^ 2 - norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c) ^ 2| ≤ e * (6 * Real.sqrt T + e) := by
    rw [show norm_from_origin (a ⊞₂ kernel_quotient_path_construction W c) ^ 2 - norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c) ^ 2 =
        (norm_from_origin (a ⊞₂ kernel_quotient_path_construction W c) - norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c)) * (norm_from_origin (a ⊞₂ kernel_quotient_path_construction W c) + norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg h_poly_coeff_nonneg hB0)]
    exact mul_le_mul hAB hsum (add_nonneg h_poly_coeff_nonneg hB0) he
  have h2 : 2 * inner_product_form a (kernel_quotient_path_construction W c) =
      (norm_from_origin (a ⊞₂ kernel_quotient_path_construction W c) ^ 2 - norm_from_origin (x' ⊞₂ kernel_quotient_path_construction W c) ^ 2) - (norm_from_origin a ^ 2 - norm_from_origin x' ^ 2) := by
    rw [hA, hB, hx0]; ring
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := abs_le.mp v_le_bound_expr
  obtain ⟨n1, composite_ceil⟩ := abs_le.mp hn
  rw [abs_le]
  constructor <;> linarith

theorem scaled_distance_squared_bound {c : product_finite_type → Δ} {Z : product_finite_type → Θ} (hc : Loc c) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.step_mean = 0) (hx' : x'.step_mean = 0) (h_alpha_coord_eq : is_nonpositive_on_special_set x') (hfix : stabilizer_of_coloring Z x') {e e' T : ℝ}
    (h_continuous_on : H c ≤ T) (hna : norm_from_origin a ≤ 2 * Real.sqrt T) (hnx : norm_from_origin x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c) ≤ e) (hn : |norm_from_origin a ^ 2 - norm_from_origin x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • kernel_quotient_path_construction W c) (x' ⊞₂ ρ • kernel_quotient_path_construction W c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  have hH : norm_from_origin (kernel_quotient_path_construction W c) ^ 2 = H c := norm_sq_W_eq_H hc
  have h_le_hi : inner_product_form (kernel_quotient_path_construction W c) (kernel_quotient_path_construction W c) = H c := by rw [norm_sq_eq_sq_norm, hH]
  have hx0 : inner_product_form x' (kernel_quotient_path_construction W c) = 0 := inner_indep_families_zero hZc h_alpha_coord_eq hfix (W_Z_satisfies_predicate hc)
  have rho_le_bound : 1 + (ρ - 1) = ρ := add_tsub_cancel_of_le hρ
  have h_abs_m_eq : ((ρ - 1 : ℝ≥0) : ℝ) = (ρ : ℝ) - 1 := by rw [NNReal.coe_sub hρ, NNReal.coe_one]
  have rho_cont_diff : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_frobenius_defect_eq := bracket_iterated_scalar_combination W hc hZc h_alpha_coord_eq hfix (ρ - 1)
  rw [rho_le_bound] at h_frobenius_defect_eq
  have hP : inner_product_form (a ⊞₂ ρ • kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c) + ((ρ : ℝ) - 1) * inner_product_form (a ⊞₂ ρ • kernel_quotient_path_construction W c) (kernel_quotient_path_construction W c) ≤
      inner_product_form (a ⊞₂ ρ • kernel_quotient_path_construction W c) (x' ⊞₂ ρ • kernel_quotient_path_construction W c) := by
    have := additive_pairing (a ⊞₂ ρ • kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c) ((ρ - 1) • kernel_quotient_path_construction W c)
    rwa [h_frobenius_defect_eq, inner_smul_right_normed_cone_structure, h_abs_m_eq] at this
  have hQ : inner_product_form a (x' ⊞₂ kernel_quotient_path_construction W c) + ρ * H c ≤ inner_product_form (a ⊞₂ ρ • kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c) := by
    have := additive_pairing (x' ⊞₂ kernel_quotient_path_construction W c) a (ρ • kernel_quotient_path_construction W c)
    rw [inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure _ (kernel_quotient_path_construction W c), bracket_inner_product_equals_Hc W hc hZc h_alpha_coord_eq hfix] at this
    rw [inner_symm_normed_cone_structure a, inner_symm_normed_cone_structure (a ⊞₂ ρ • kernel_quotient_path_construction W c)]
    exact this
  have hR : inner_product_form a (kernel_quotient_path_construction W c) + ρ * H c ≤ inner_product_form (a ⊞₂ ρ • kernel_quotient_path_construction W c) (kernel_quotient_path_construction W c) := by
    have := additive_pairing (kernel_quotient_path_construction W c) a (ρ • kernel_quotient_path_construction W c)
    rw [inner_smul_right_normed_cone_structure, h_le_hi] at this
    rw [inner_symm_normed_cone_structure a, inner_symm_normed_cone_structure (a ⊞₂ ρ • kernel_quotient_path_construction W c)]
    exact this
  have hR' : ((ρ : ℝ) - 1) * (inner_product_form a (kernel_quotient_path_construction W c) + ρ * H c) ≤ ((ρ : ℝ) - 1) * inner_product_form (a ⊞₂ ρ • kernel_quotient_path_construction W c) (kernel_quotient_path_construction W c) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  have hS : norm_from_origin a ^ 2 + inner_product_form a (kernel_quotient_path_construction W c) - 2 * Real.sqrt T * e ≤ inner_product_form a (x' ⊞₂ kernel_quotient_path_construction W c) := by
    have h1 := additive_pairing a a (kernel_quotient_path_construction W c)
    rw [norm_sq_eq_sq_norm] at h1
    have h2 := inner_lipschitz_in_second_arg a (a ⊞₂ kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c)
    have h3 : norm_from_origin a * dist (a ⊞₂ kernel_quotient_path_construction W c) (x' ⊞₂ kernel_quotient_path_construction W c) ≤ 2 * Real.sqrt T * e :=
      mul_le_mul hna hd dist_nonneg (by positivity)
    linarith
  have norm_eq_a : norm_from_origin (a ⊞₂ ρ • kernel_quotient_path_construction W c) ^ 2 = norm_from_origin a ^ 2 + (ρ : ℝ) ^ 2 * H c + 2 * (ρ * inner_product_form a (kernel_quotient_path_construction W c)) := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, mul_pow, hH]
  have h_descent_approx : norm_from_origin (x' ⊞₂ ρ • kernel_quotient_path_construction W c) ^ 2 = norm_from_origin x' ^ 2 + (ρ : ℝ) ^ 2 * H c := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, mul_pow, hH, hx0]; ring
  rw [dist_sq_expansion_normed_cone_structure, norm_eq_a, h_descent_approx]
  obtain ⟨n1, composite_ceil⟩ := abs_le.mp hn
  nlinarith

theorem bracket_preserves_distance {X : product_finite_type → Γ} {c : product_finite_type → Δ} (hX : Loc X) (hc : Loc c) (h_analytic_at_2 : Indep X c)
    {x x' : W.M.F} (h_alpha_coord_eq : is_nonpositive_on_special_set x) (exists_not_le_2 : is_nonpositive_on_special_set x') (h_sum_nonpos : is_nonpositive_on_special_set (x ⊞₂ x')) (hx : stabilizer_of_coloring X x) (hx' : stabilizer_of_coloring X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • kernel_quotient_path_construction W c) (x' ⊞₂ ρ • kernel_quotient_path_construction W c) = dist x x' := by
  have h := (pythagorean_indep_families h_analytic_at_2 h_alpha_coord_eq exists_not_le_2 h_sum_nonpos hx hx' (scaled_vector_satisfies_bracket_operations_and_norm_bounds_2 W hc ρ) (scaled_vector_satisfies_bracket_operations_and_norm_bounds_2 W hc ρ)).1
  rw [dist_self] at h
  have h' : dist (x ⊞₂ ρ • kernel_quotient_path_construction W c) (x' ⊞₂ ρ • kernel_quotient_path_construction W c) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h'

theorem bracket_projection_recovers_original {X : product_finite_type → Γ} {c : product_finite_type → Δ} (hX : Loc X) (hc : Loc c) (h_analytic_at_2 : Indep X c)
    {x : W.M.F} (h_alpha_coord_eq : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring X x) (ρ : ℝ≥0) :
    preserves_truncation X (x ⊞₂ ρ • kernel_quotient_path_construction W c) = x := by
  have hk : measurable_wrt (fun _ : product_finite_type => ()) c := fun _ _ _ => rfl
  have h1 : measurable_wrt (shifted_pair X fun _ : product_finite_type => ()) X := fun _ _ h => by simp [shifted_pair, h]
  rw [barycenter_eq_of_equivalent (independent_family_measure.indep_left X (fun _ : product_finite_type => ())) h1, projection_commutes_with_addition h_analytic_at_2 hk h_alpha_coord_eq hx (scaled_vector_satisfies_bracket_operations_and_norm_bounds_2 W hc ρ),
    barycenter_constant_eq_projection, (zero_iff_projection_zero _).mp (scaled_vector_satisfies_bracket_operations_and_norm_bounds_3 W hc ρ), op_zero_right]

end spectral_character_approximation.jacobian_chart_compatibility_lifting
