module

public import Proofs.filtration_step_complementarity
public import Proofs.shifted_antitone_bound
import Proofs.submodule_rank_reindex

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (G : orthogonal_decomposition_probabilistic_independence_bounds M)

theorem linear_map_finset_sum {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.of_Over_pair (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.of_Over_pair (c j) :=
  G.right_cancellation_generators fun i => by
    simp only [G.right_mul_pi_as_smul, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
theorem linear_map_zero_frobenius_manin_step_functions_3 : G.of_Over_pair (fun _ => 0) = 0 := G.right_cancellation_generators fun i => by simp [G.right_mul_pi_as_smul]
theorem support_bound_linear_map {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : sub_of_unit (G.of_Over_pair c) ≤ sub_of_unit (G.probability_x s) := by
  rw [support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization s), orthogonal_decomposition_probabilistic_independence_bounds.probability_x, ← G.operator_multiplicative]
  congr 1 with H
  by_cases hH : H ∈ s <;> simp [hH, h]

private theorem tov_step_mem_filter (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (v : M.W) : f.1 v ∈ submodule_of_sub (sub_of_unit f) :=
  ⟨fun _ => v, trivial, rfl⟩

theorem gaction_coeq_zero_below_mem {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) :
    (G.of_Over_pair c).1 v ∈ submodule_of_sub (G.upper_tail_sup i) :=
  sub_le_implies_sub_le (G.upper_tail_eq_indicator_icci i ▸ support_bound_linear_map G fun H hH => h H (not_le.1 hH)) (tov_step_mem_filter _ v)
theorem gaction_coeq_zero_above_mem {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) :
    (G.of_Over_pair c).1 v ∈ submodule_of_sub (G.lower_tail_sup i) :=
  sub_le_implies_sub_le (G.lower_tail_eq_indicator_icio i ▸ support_bound_linear_map G fun H hH => h H (not_lt.1 hH)) (tov_step_mem_filter _ v)
theorem gaction_coeq_agree_on_support {s : Set ℤ} {v : M.W} (boolean_component_weight : (G.probability_x s).1 v = v) {c c' : ℤ → K}
    (h : ∀ H ∈ s, c H = c' H) : (G.of_Over_pair c).1 v = (G.of_Over_pair c').1 v := by
  have e : c * s.indicator 1 = c' * s.indicator 1 :=
    funext fun H => by by_cases hH : H ∈ s <;> simp [hH, h]
  rw [← boolean_component_weight]
  change (G.of_Over_pair c * G.probability_x s).1 v = (G.of_Over_pair c' * G.probability_x s).1 v
  rw [orthogonal_decomposition_probabilistic_independence_bounds.probability_x, ← G.operator_multiplicative, ← G.operator_multiplicative, e]
theorem neg_one_recurrence (b : ℤ) (n : ℕ) :
    binomial_coefficient_seq K (-1) (b + 1) (n + 1) = binomial_coefficient_seq K (-1) b n + binomial_coefficient_seq K (-1) b (n + 1) := by
  funext i
  simp only [binomial_coefficient_seq, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
theorem antitone_binomial_extension {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, shifted_antitone_bound P n (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n))) (R n : ℕ) :
    shifted_antitone_bound P n (G.of_Over_pair (binomial_coefficient_seq K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact val_neg_one_zero_bound G anti h n
  | succ R ih =>
    rcases n with _ | n
    · rw [filtration_bounds_and_binomial_weights.base_zero, G.operator_preserves_one]
      exact shifted_antitone_bound.stab_one
    · rw [Nat.cast_succ, frobenius_manin_step_functions.neg_one_recurrence, G.operator_additive_filtration_shift_and_stabilization]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))
def step_function_neg_half : M.F := G.step_filtration_upper.translate_step (-(1 / 2))
def step_function_half : M.F := G.w'.translate_step (1 / 2)

theorem forward_step_eq_ceil (a : ℝ) : (step_function_neg_half G).step a = G.upper_tail_sup ⌈a⌉ := by
  rw [step_function_neg_half, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, G.upper_step_eval, sub_neg_eq_add, add_sub_cancel_right]
theorem backward_step_eq_one_minus_ceil (a : ℝ) : (step_function_half G).step a = G.lower_tail_sup (1 - ⌈a⌉) := by
  rw [step_function_half, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, G.step_function_identity_filtration_shift_and_stabilization, sub_sub, add_halves, Int.ceil_sub_one, neg_sub]
theorem forward_backward_sum_zero : (step_function_neg_half G).step_mean + (step_function_half G).step_mean = 0 := by
  rw [step_function_neg_half, step_function_half, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, G.compatible_pair_filtration_shift_and_stabilization.step_mean]
  ring
theorem step_complementarity (R : ℕ) (m : ℤ) :
    IsCompl ((trunc_id_of_bounded R (step_function_neg_half G)).step m) ((trunc_id_of_bounded R (step_function_half G)).step (1 - m)) := by
  rw [← Int.cast_one, ← Int.cast_sub, trunc_step_eq_ceil, trunc_step_eq_ceil, forward_step_eq_ceil,
    backward_step_eq_one_minus_ceil, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
  split_ifs <;> first | omega | exact isCompl_top_bot | exact isCompl_bot_top | exact G.is_compl m
def approximation_step_frobenius_approximation_convergence (b : M.F) (R : ℕ) : triple_complementary_flag M :=
  ⟨trunc_id_of_bounded R (step_function_neg_half G), trunc_id_of_bounded R (step_function_half G), trunc_id_of_bounded R b, R, trunc_satisfies_bound _ _, trunc_satisfies_bound _ _,
    trunc_satisfies_bound _ _, step_complementarity G R⟩

theorem degree_bound_by_triple (T : triple_complementary_flag M) (e : ℕ) : poly_degree_bound_structure T.A T.A' T.P e T.R ≤ T.choose_bounded_ideal_data.step_infimum_submodule e := by
  refine le_iInf (α := M.Sub (Fin e)) fun v => ?_
  intro f hf
  obtain ⟨h₁, h₂⟩ := mem_characterization_filtration_bounds_and_binomial_weights.1 hf
  fin_cases v
  · refine ⟨f, (pi_mem_iff_forall _ _).2 fun j => (h₁ j).1, ?_⟩
    show base_tag_true M.W (matrix_from_poly_coeffs 1 e) f = f
    rw [matrix_fn_identity, matrix_vec_mul_one]
  · refine ⟨fun j => f j.rev, (pi_mem_iff_forall _ _).2 fun j => ?_,
      funext fun i => (triple_complementary_flag.action_is_reverse e _ i).trans (congrArg f (Fin.rev_rev i))⟩
    have h := (h₁ j.rev).2
    rw [show e - 1 - (j.rev : ℕ) = j by rw [Fin.val_rev]; omega] at h
    exact h
  · refine ⟨base_tag_true M.W (binomial_power_matrix K e) f, (pi_mem_iff_forall _ _).2 fun j => ?_, ?_⟩
    · have h := h₂ j
      rw [triple_complementary_flag.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · show base_tag_true M.W (matrix_from_poly_coeffs (triple_complementary_flag.threshold_Y_S K 2) e) _ = f
      rw [matrix_to_linear_map_mul_apply, mul_eq_one_comm.1 (triple_complementary_flag.times_equals_one_three_step_matrix_construction e), matrix_vec_mul_one]
def binomial_poly_def (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

private theorem difference_lower_bound (z : M.F) (n : ℕ) :
    z.step (R - n : ℤ) ≤ (trunc_id_of_bounded R z).step ((R : ℝ) - n) := by
  exact_mod_cast step_upper_bound_above_R z (R := R) (m := R - n) (by omega)

theorem explicit_formula_frobenius_manin_step_functions (h : H ∈ Set.Icc (-R : ℤ) R) : binomial_poly_def K R m H = (X - C 1) ^ m * X ^ (R - H).toNat :=
  if_pos h
theorem high_coeff_vanishes {i : ℕ} (h : H < R - i) : (binomial_poly_def K R m H).coeff i = 0 := by
  unfold binomial_poly_def
  split_ifs
  · rw [coeff_mul_X_pow', if_neg (by omega)]
  · exact coeff_zero i
theorem low_coeff_vanishes {i : ℕ} (h : (R + m : ℤ) - i < H) : (binomial_poly_def K R m H).coeff i = 0 := by
  unfold binomial_poly_def
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_pow_le_of_le m (natDegree_X_sub_C_le (1 : K))
    have := hH.2
    rw [natDegree_X_pow]
    omega
  · exact coeff_zero i
theorem poly_degree_bound_frobenius_manin_step_functions_3 : (binomial_poly_def K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact low_coeff_vanishes (by have := hH.1; omega)
  · rw [binomial_poly_def, if_neg hH, coeff_zero]

private theorem poly_nat_degree_bound_frobenius_manin_step_functions : (binomial_poly_def K R m H).natDegree < 2 * R + m + 1 := by
  by_cases h : binomial_poly_def K R m H = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 poly_degree_bound_frobenius_manin_step_functions_3

theorem taylor_coeff_formula_frobenius_manin_step_functions_3 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (binomial_poly_def K R m H)).coeff j =
    if m ≤ j then binomial_coefficient_seq K (-1) R (j - m) H else 0 := by
  have hn : (((R - H).toNat : ℕ) : ℤ) = -1 * H + R := by have := h.2; omega
  rw [explicit_formula_frobenius_manin_step_functions h, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul']
  split_ifs
  · simp only [binomial_coefficient_seq, C_1, coeff_X_add_one_pow]
    rw [← hn, Ring.choose_natCast, Int.cast_natCast]
  · rfl
theorem poly_eval_formula (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (binomial_poly_def K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [explicit_formula_frobenius_manin_step_functions h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X, mul_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h.2), zpow_sub₀ ht, zpow_natCast, inv_zpow,
    div_eq_mul_inv]
variable (R m) in
def submodule_map_by_matrix (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.of_Over_pair fun H => (binomial_poly_def K R m H).coeff i).1 v

theorem linear_map_coeff_sum_identity (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • submodule_map_by_matrix G R m v i =
      (G.of_Over_pair fun H => (T (binomial_poly_def K R m H)).coeff r).1 v := by
  have e : (fun H => (T (binomial_poly_def K R m H)).coeff r) = fun H =>
      ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r * (binomial_poly_def K R m H).coeff i := by
    funext H
    conv_lhs => rw [as_sum_range' _ _ poly_nat_degree_bound_frobenius_manin_step_functions]
    rw [map_sum, finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [e, linear_map_finset_sum G]
  simp [submodule_map_by_matrix]
variable {b : M.F} {v : M.W}

theorem vector_in_submodule_membership (low : ∀ n, shifted_antitone_bound (fun l : ℤ => b.step l) n (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)))
    (boolean_component_weight : (G.probability_x (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ submodule_of_sub (b.step (R - m : ℤ))) :
    submodule_map_by_matrix G R m v ∈ (poly_degree_bound_structure (approximation_step_frobenius_approximation_convergence G b R).A (approximation_step_frobenius_approximation_convergence G b R).A' (approximation_step_frobenius_approximation_convergence G b R).P (2 * R + m + 1) R).1 := by
  refine mem_characterization_filtration_bounds_and_binomial_weights.2 ⟨fun i => ⟨sub_le_implies_sub_le (difference_lower_bound _ _) ?_, sub_le_implies_sub_le (difference_lower_bound _ _) ?_⟩, fun j => ?_⟩
  · rw [forward_step_eq_ceil, Int.ceil_intCast]
    exact gaction_coeq_zero_below_mem G (fun H hH => high_coeff_vanishes hH) v
  · rw [backward_step_eq_one_minus_ceil, Int.ceil_intCast]
    exact gaction_coeq_zero_above_mem G (fun H hH => low_coeff_vanishes (by have := i.2; omega)) v
  have h := linear_map_coeff_sum_identity G v (taylor 1) j (R := R) (m := m)
  simp only [taylor_X_pow, C_1, coeff_X_add_one_pow,
    gaction_coeq_agree_on_support G boolean_component_weight fun H hH => taylor_coeff_formula_frobenius_manin_step_functions_3 hH j] at h
  refine sub_le_implies_sub_le (step_upper_bound_above_R b (m := R - j) (by omega)) ?_
  rw [co, h]
  by_cases hj : m ≤ j
  · have := antitone_binomial_extension G (fun x y hxy => b.anti (Int.cast_le.2 hxy)) low R (j - m) (R - m)
      ⟨fun _ => v, hb, rfl⟩
    rw [show (R - m : ℤ) - ((j - m : ℕ) : ℤ) = R - j by omega] at this
    simp only [hj]
    exact this
  · simp only [hj, if_false, linear_map_zero_frobenius_manin_step_functions_3 G]
    exact zero_mem _
theorem eval_scaling_identity_frobenius_manin_step_functions_3 (boolean_component_weight : (G.probability_x (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    base_tag_true M.W (row_vector_from_pair (t, 1) _) (submodule_map_by_matrix G R m v) () =
      ((t - 1) ^ m * t ^ R) • (G.of_Over_pair fun H => t⁻¹ ^ H).1 v := by
  have h := linear_map_coeff_sum_identity G v (taylor t) 0 (R := R) (m := m)
  simp only [taylor_coeff_zero, eval_pow, eval_X] at h
  simp only [mulVec_apply_x, row_vector_from_pair, one_pow, mul_one]
  rw [h, gaction_coeq_agree_on_support G boolean_component_weight (c' := ((t - 1) ^ m * t ^ R) • fun H : ℤ => t⁻¹ ^ H)
    fun H hH => poly_eval_formula hH ht, G.operator_smul_linear]
  rfl
theorem eigenvector_step_membership [Infinite K]
    (low : ∀ n, shifted_antitone_bound (fun l : ℤ => b.step l) n (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)))
    (boolean_component_weight : (G.probability_x (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ submodule_of_sub (b.step l))
    {t : K} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.of_Over_pair fun H => t⁻¹ ^ H).1 v ∈ submodule_of_sub (((approximation_step_frobenius_approximation_convergence G b R).choose_bounded_ideal_data.mk_step_function_data.support_pair (t, 1)).step l) := by
  have hp : (approximation_step_frobenius_approximation_convergence G b R).choose_bounded_ideal_data.twisted_all_steps_in_complement (t, 1) := ⟨by simp, fun v => by
    fin_cases v <;> simp [matrix_step_function_data_structure.integral_step_def, triple_complementary_flag.choose_bounded_ideal_data, triple_complementary_flag.threshold_Y_S, h₀, add_neg_eq_zero, h₁]⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have hidx : (approximation_step_frobenius_approximation_convergence G b R).choose_bounded_ideal_data.top_index ↑(R - m : ℤ) = 2 * R + m + 1 := by
    simp [matrix_step_function_data_structure.top_index, triple_complementary_flag.equals_three_R, approximation_step_frobenius_approximation_convergence]
    omega
  rw [matrix_step_function_data_structure.step_id_on_valid _ hp, matrix_step_function_data_structure.step_map_divisor_eval _ hp, hidx, ← Submodule.smul_mem_iff _
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 h₁)) (pow_ne_zero R h₀)), ← eval_scaling_identity_frobenius_manin_step_functions_3 G boolean_component_weight h₀]
  exact ⟨_, degree_bound_by_triple _ _ (vector_in_submodule_membership G low boolean_component_weight hb), rfl⟩
end entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
