module

public import Proofs.admissibility_rescaling
public import Proofs.distance_log_bound
public import Proofs.modular_decay_bound
public import Proofs.cone_lower_bounds
public import Proofs.convolution_lower_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem subadditivity_of_seminorm {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] (x y : Y) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h1 := dist_triangle (x ⊞₂ y) x 0
  have h2 : dist (x ⊞₂ y) x = norm_from_origin y := by rw [dist_comm, dist_op_right]
  have h3 : norm_from_origin (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
  have h4 : norm_from_origin x = dist x 0 := rfl
  linarith

private theorem norm_sq_lipschitz {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] {a b : Y} {δ : ℝ}
    (h : dist a b ≤ δ) : |norm_from_origin a ^ 2 - norm_from_origin b ^ 2| ≤ δ * (2 * norm_from_origin a + δ) := by
  have h1 : |norm_from_origin a - norm_from_origin b| ≤ δ := (abs_dist_sub_le a b 0).trans h
  have ha := norm_nonneg_normed_cone_structure_3 a
  have hb := norm_nonneg_normed_cone_structure_3 b
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [show norm_from_origin a ^ 2 - norm_from_origin b ^ 2 = (norm_from_origin a - norm_from_origin b) * (norm_from_origin a + norm_from_origin b) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ norm_from_origin a + norm_from_origin b)]
  have h2 : norm_from_origin a + norm_from_origin b ≤ 2 * norm_from_origin a + δ := by linarith [(abs_le.1 h1).1]
  exact mul_le_mul h1 h2 (by positivity) hδ

private theorem error_bound_arithmetic {T e δ ε : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 4)⁻¹) (h_delta_nonneg_3 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) (hε : ε ≤ (T ^ 4)⁻¹) :
    100 * e * T + 2 * (ε + 100 * e * T) + δ * (6 * √T + δ) ≤ 1 / T ∧ 200 * e * T + √T * δ ≤ 1 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  set y := (T ^ 4)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y * T = (T ^ 3)⁻¹ := by
    rw [hy, show T ^ 4 = T ^ 3 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
  have v_le_bound_expr : 309 * (T ^ 3)⁻¹ ≤ 1 / T := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity), show T⁻¹ * T ^ 3 = T ^ 2 by
      field_simp]
    nlinarith
  have h_mul_le_26 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have t_positive := Real.sqrt_nonneg T
  have h1 : e * T ≤ y * T := mul_le_mul_of_nonneg_right he valuation_subring_integral.le
  have hy1 : y ≤ y * T := le_mul_of_one_le_right hy0.le (by linarith)
  have h_eval_pair : y * y ≤ y * T := mul_le_mul_of_nonneg_left (by
    have : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith) hy0.le
  have h3 : δ * (6 * √T + δ) ≤ y * (6 * T + y) :=
    mul_le_mul hδ (by linarith) (by positivity) hy0.le
  have h4 : √T * δ ≤ T * y := mul_le_mul h_mul_le_26 hδ h_delta_nonneg_3 valuation_subring_integral.le
  constructor <;> nlinarith

private theorem main_approximation_estimate_smooth_number_approximation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {s : sieve_parameter_context} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.field_sieve_data s Q₀ a) (B₀ : product_finite_type → ZMod Q₀) (X : product_finite_type → ZMod q) (hBX : uniform_random_variable (shifted_pair B₀ X))
    (h_mem_3 : (q : ℝ) ≤ Q₀) (nonvanishing_log_representation : Real.log Q₀ ≤ s.T / 2) {δ ε : ℝ}
    (hd : dist (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)
      (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ δ)
    (h_morphism_eval_4 : inner_product_form (J₀.Y (shift_label B₀ (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ ε) (hε : 0 ≤ ε) :
    |norm_from_origin (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve s.n a a| ≤
        100 * s.e * s.T + 2 * (ε + 100 * s.e * s.T) + δ * (6 * √s.T + δ) ∧
      single_weight_integral_sum s.n a - 200 * s.e * s.T - √s.T * δ ≤
        inner_product_form (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ∧
      inner_product_form (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤
        inner_product_form (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) + √s.T * δ := by
  obtain ⟨hB, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  obtain ⟨hV, poly_inequality⟩ : uniform_random_variable (shift_label B₀ (lift_vec_to_O X)) ∧ Indep (shift_label B₀ (lift_vec_to_O X)) X :=
    Indep.rel_update hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)
  set V := shift_label B₀ (lift_vec_to_O X) with h_eval_2
  set u := J₀.Y V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ with hu
  set ζ := preserves_truncation X u with hζ
  have hT := s.sc_T_lower_bound
  have valuation_subring_integral : 0 < s.T := by linarith
  have h_mul_le_26 := Real.sqrt_nonneg s.T
  have hsq : √s.T ^ 2 = s.T := Real.sq_sqrt valuation_subring_integral.le
  have he := s.chain_edge_lengths_positive
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have sum_nonneg_2 : H B₀ = Real.log Q₀ := by rw [uniform_random_variable.H hB, ZMod.card]
  have h_continuous_on_3 : H X = Real.log q := by rw [uniform_random_variable.H hX, ZMod.card]
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_log_le_q : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have log_q_le_log_q0 : Real.log q ≤ Real.log Q₀ := Real.log_le_log (by linarith) h_mem_3
  have hnB : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ^ 2 = Real.log Q₀ := by rw [norm_sq_W_eq_H hB.1, sum_nonneg_2]
  have h_n_le_x : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ^ 2 = Real.log q := by rw [norm_sq_W_eq_H hX.1, h_continuous_on_3]
  have pair_height_cond : stabilizer_of_coloring X ζ := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed X).1 (fixed_set_of_cocycle_nonempty_closed X).2 u).1
  have h_pow_in_b : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ζ = 0 := by
    have h := (pythagorean_indep_families hi (loc_implies_of_construction hB.1) convex_finset_sum_and_digit_independence.zero_is_in_cone (by rw [op_zero_right]; exact loc_implies_of_construction hB.1)
      (W_Z_satisfies_predicate hB.1) ((fixed_set_of_cocycle_nonempty_closed B₀).1.zero) ((fixed_set_of_cocycle_nonempty_closed X).1.zero) pair_height_cond).2.1
    simpa using h
  have hcomm : ζ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ := op_commutativity _ _
  have h_norm_sq_identity : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ) ^ 2 = Real.log Q₀ + norm_from_origin ζ ^ 2 := by
    rw [norm_sq_expansion, h_pow_in_b, hnB]; ring
  have norm_sq_eq_3 : norm_from_origin u ^ 2 = norm_from_origin (J₀.Y V) ^ 2 + Real.log Q₀ + 2 * inner_product_form (J₀.Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) := by
    rw [hu, norm_sq_expansion, hnB]
  have hd' : dist u (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ) ≤ δ := by rw [← hcomm]; exact hd
  have hr := norm_sq_lipschitz hd'
  rw [h_norm_sq_identity] at hr
  have left_kernel_of_one_minus_eps := J₀.squared_norm_approx_error_bound w hV
  have h_j_le_pow_n := J₀.ball_bounds w hV
  have ideal_restriction_norm_bound := J₀.lower_bound_y_x_z w hV hB.1 (by rw [sum_nonneg_2]; linarith)
  have h_n_lt_len : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ √s.T := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), hnB]; exact Real.sqrt_le_sqrt (by linarith)
  have h_norm_bound_29 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ √s.T := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), h_n_le_x]; exact Real.sqrt_le_sqrt (by linarith)
  have h_product_bound_7 : norm_from_origin u ≤ 3 * √s.T := by
    have := subadditivity_of_seminorm (J₀.Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)
    rw [← hu] at this
    linarith
  have hr' : |norm_from_origin u ^ 2 - (Real.log Q₀ + norm_from_origin ζ ^ 2)| ≤ δ * (6 * √s.T + δ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at left_kernel_of_one_minus_eps hr' ⊢
    constructor <;> linarith
  ·
    have hLP : Loc (shifted_pair B₀ X) := hBX.1
    have abs_fp_eq_fp : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := (indep_pair_map_add_and_orthogonal hi).1
    have h_kernel_additive : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := by
      rw [← (indep_pair_map_add_and_orthogonal poly_inequality).1]
      refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · simp only [shifted_pair, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [h_eval_2, shift_label, lift_vec_to_O] at h1
        rw [h.2] at h1
        exact add_right_cancel h1
      · simp only [shifted_pair, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        simp only [h_eval_2, shift_label, lift_vec_to_O]
        rw [h.1, h.2]
    have H_product_rule : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) = Real.log Q₀ + inner_product_form ζ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
      have h2 : is_nonpositive_on_special_set (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) := by
        have h2' := (loc_implies_of_construction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB.1).smul 2
        have e2 : (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, ← op_smul_add, one_smul]
        rwa [e2] at h2'
      have h := (pythagorean_indep_families hi (loc_implies_of_construction hB.1) (loc_implies_of_construction hB.1) h2 (W_Z_satisfies_predicate hB.1) (W_Z_satisfies_predicate hB.1) pair_height_cond (W_Z_satisfies_predicate hX.1)).2.1
      rw [h, norm_sq_eq_sq_norm, hnB]
    have theta_in_nonunits : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) = Real.log Q₀ := by
      rw [inner_W_eq_H hLP (fun ω ω' h => by simp only [shifted_pair, Prod.mk.injEq] at h; exact h.1), sum_nonneg_2]
    have hsup : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) (J₀.Y V) + inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤
        inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) u := additive_pairing _ _ _
    have h_sup_eq_max := additive_pairing (J₀.Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)
    have eA : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) (J₀.Y V) = inner_product_form (J₀.Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by rw [inner_symm_normed_cone_structure, h_kernel_additive]
    have top_val_eq := J₀.cone_value_approximation w hV
    have hJX := J₀.lower_bound_y_x_z w hV hX.1 (by rw [h_continuous_on_3]; linarith)
    have h_remaining_assumption : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) ≤ √s.T := by
      rw [abs_fp_eq_fp, ← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_expansion, hnB, h_n_le_x, (indep_pair_map_add_and_orthogonal hi).2]
      exact Real.sqrt_le_sqrt (by linarith)
    have homogeneous_component_preserved_under_move := cross_inner_product_approx (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) u (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ)
    have h_inner_diff_bound : |inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) u - inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      homogeneous_component_preserved_under_move.trans (mul_le_mul h_remaining_assumption hd' dist_nonneg h_mul_le_26)
    have mod_qn_lift : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B₀ X)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ) = Real.log Q₀ + inner_product_form ζ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
      rw [inner_symm_normed_cone_structure, abs_fp_eq_fp, H_product_rule]
    rw [abs_le] at top_val_eq h_inner_diff_bound
    linarith [top_val_eq.1, h_inner_diff_bound.1]
  · have h_homogeneous : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) = inner_product_form ζ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := modular_pair_constructions.indep_add_left_cancels hi (loc_implies_of_construction hB.1) (W_Z_satisfies_predicate hB.1) pair_height_cond (W_Z_satisfies_predicate hX.1)
    have homogeneous_component_preserved_under_move := cross_inner_product_approx (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) u (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ)
    have h_inner_diff_bound : |inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) u - inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      homogeneous_component_preserved_under_move.trans (mul_le_mul h_norm_bound_29 hd' dist_nonneg h_mul_le_26)
    rw [inner_symm_normed_cone_structure (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) u, inner_symm_normed_cone_structure (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ ⊞₂ ζ), h_homogeneous] at h_inner_diff_bound
    rw [abs_le] at h_inner_diff_bound
    linarith [h_inner_diff_bound.1]

private theorem quadratic_error_bound_smooth_number_approximation {T e δ : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 5)⁻¹) (h_delta_nonneg_3 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) : 100 * e * T ^ 2 + √T * δ ≤ 1 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_mul_le_26 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 100 * e * T ^ 2 ≤ 100 * (T ^ 5)⁻¹ * T ^ 2 := by gcongr
  have h2 : √T * δ ≤ T * (T ^ 4)⁻¹ := mul_le_mul h_mul_le_26 hδ h_delta_nonneg_3 valuation_subring_integral.le
  have e1 : 100 * (T ^ 5)⁻¹ * T ^ 2 = 100 / T ^ 3 := by field_simp
  have e2 : T * (T ^ 4)⁻¹ = 1 / T ^ 3 := by field_simp
  have eval_rename_sum_inr_eq_aeval_map : 101 / T ^ 3 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) valuation_subring_integral]
    nlinarith
  rw [e1] at h1
  rw [e2] at h2
  have : 100 / T ^ 3 + 1 / T ^ 3 = 101 / T ^ 3 := by ring
  linarith

private theorem correlation_upper_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {s : sieve_parameter_context} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.field_sieve_data s Q₀ a) (B₀ : product_finite_type → ZMod Q₀) (X : product_finite_type → ZMod q) (hBX : uniform_random_variable (shifted_pair B₀ X))
    (hq : Real.log q ≤ s.T ^ 2) :
    inner_product_form (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤
      single_weight_integral_sum s.n a + 100 * s.e * s.T ^ 2 := by
  obtain ⟨hB, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  obtain ⟨-, -, hi'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX.swap
  have hV : uniform_random_variable (shift_label B₀ (lift_vec_to_O X)) :=
    (Indep.rel_update hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  obtain ⟨B, block_exists, hoff⟩ := uniform_random_variable.indep_implies_exists_basis hX hi'
  have htop : B.top w.A.toadmissible_structure_entropy_decomposition_determinant = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := block_exists.top
  have h_red : norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ s.T ^ 2 := by
    rw [htop, norm_sq_W_eq_H hX.1, uniform_random_variable.H hX, ZMod.card]
    exact hq
  have h1 := J₀.lower_bound_y_x_b w hV B h_red
  have h_le_two_s_minus_t : B.top w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := B.top_relation
  have h2 := additive_pairing (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant)
    (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
  rw [h_le_two_s_minus_t, inner_zero_right_normed_cone_structure_3, htop] at h2
  have h3 := additive_pairing (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (J₀.Y (shift_label B₀ (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)
  have h4 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = 0 := by
    have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) :=
      partition_block.separation_under_open_subset (stabilizer_of_coloring.sqrt_2 (W_Z_satisfies_predicate hB.1) hoff)
    have h5 := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization B.top_relation _).1 hk
    have h0 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) = 0 := (indep_pair_map_add_and_orthogonal hi).2
    rw [htop] at h5
    linarith
  rw [inner_symm_normed_cone_structure (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (J₀.Y (shift_label B₀ (lift_vec_to_O X))),
    inner_symm_normed_cone_structure (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀), h4,
    inner_symm_normed_cone_structure (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)] at h3
  linarith

theorem main_existence_theorem_smooth_number_approximation (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (s : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c s g q₀ l L m a q →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * s.T ^ c ≤ Q₀ → Real.log Q₀ ≤ s.T / 2 →
      ∀ (J₀ : w.field_sieve_data s Q₀ a) (B₀ : product_finite_type → ZMod Q₀) (X : product_finite_type → ZMod q), uniform_random_variable (shifted_pair B₀ X) →
        |norm_from_origin (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve s.n a a| ≤ 1 / s.T ∧
        |inner_product_form (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) - single_weight_integral_sum s.n a| ≤
          1 / s.T ∧
        w.approximation_sequence (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨cS, hSt⟩ := dist_bound_by_inverse_T_power hS 4
  obtain ⟨cF, hFi⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hS 4
  refine ⟨cS + cF + 20, ?_⟩
  intro w s g q₀ l L m a q _ h_set_eq_singleton Q₀ _ hQ h_log_eq J₀ B₀ X hBX
  have hT := s.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ s.T := by linarith
  have house_pow_le_pow_house : ∀ j, j ≤ cS + cF + 20 → s.T ^ j ≤ s.T ^ (cS + cF + 20) := fun j hj => pow_le_pow_right₀ analytic_approx hj
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_good_pair_2 : ∀ j, j ≤ cS + cF + 20 → (q : ℝ) * s.T ^ j ≤ Q₀ := fun j hj =>
    (mul_le_mul_of_nonneg_left (house_pow_le_pow_house j hj) zero_character_bounded_denominator).trans hQ
  have hd := hSt w s g q₀ l L m a q (h_set_eq_singleton.mono (by omega)) Q₀ (h_good_pair_2 cS (by omega)) h_log_eq J₀ B₀ X hBX
  obtain ⟨hR, hG, hq₀, mem_iunion_witness, h_lift_mem_span, hL, hm, hst, hle, hon, h_ball_bound_2, hq, h_log_inverse_eq⟩ := h_set_eq_singleton
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hR.2.2.2.1
  have beta_in_t : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have h_morphism_eval_4 := hFi w s g (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR) ((pow_le_pow_right₀ beta_in_t (by omega)).trans hG) q₀ hq₀ mem_iunion_witness
    l L h_lift_mem_span hL a m hm hst hle hon h_ball_bound_2 q
    ((mul_le_mul_of_nonneg_left (house_pow_le_pow_house cF (by omega)) (by positivity)).trans hq) Q₀ (h_good_pair_2 10 (by omega)) h_log_eq
    J₀ B₀ X hBX
  have he : s.e ≤ (s.T ^ (cS + cF + 20))⁻¹ := hR.1.1
  have h_e_sq_le_iterate : s.e ≤ (s.T ^ 5)⁻¹ := he.trans (inv_anti₀ (by positivity) (house_pow_le_pow_house 5 (by omega)))
  have h_component_weight_3 : s.e ≤ (s.T ^ 4)⁻¹ :=
    h_e_sq_le_iterate.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  have h_mem_3 : (q : ℝ) ≤ Q₀ := (le_mul_of_one_le_right zero_character_bounded_denominator (one_le_pow₀ analytic_approx)).trans hQ
  obtain ⟨hn, hlo, bound_monotone_exponent⟩ := main_approximation_estimate_smooth_number_approximation J₀ B₀ X hBX h_mem_3 h_log_eq hd h_morphism_eval_4 (by positivity)
  have log_q_upper_bound : Real.log q ≤ s.T ^ 2 := by nlinarith
  have h_mu_bound_2 := correlation_upper_bound w J₀ B₀ X hBX log_q_upper_bound
  obtain ⟨h_quad_bound, h_last_component_20⟩ := error_bound_arithmetic hT h_component_weight_3 (by positivity) le_rfl le_rfl
  have h_final_bound_3 := quadratic_error_bound_smooth_number_approximation hT h_e_sq_le_iterate (by positivity) le_rfl
  refine ⟨hn.trans h_quad_bound, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have group_power_bound : s.T ^ 20 ≤ s.G :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hβ) 20).trans
      ((pow_le_pow_right₀ beta_in_t (by omega)).trans hG)
  have e2_intertwining : s.e ≤ (s.T ^ 2)⁻¹ :=
    h_e_sq_le_iterate.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  exact spectral_character_approximation.convolution_lower_bound_2.convolution_lower_bound w s group_power_bound e2_intertwining h_log_eq J₀ B₀ X hBX

end spectral_character_approximation.smooth_number_approximation
