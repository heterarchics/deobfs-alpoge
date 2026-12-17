module

public import Proofs.filtration_truncation_bounds
public import Proofs.shifted_antitone_bound
import Proofs.submodule_rank_invariance

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (G : orthogonal_decomposition_probabilistic_independence_bounds M)

theorem linear_map_sum {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.over_of_apply (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.over_of_apply (c j) := G.right_cancellation_2 fun i => by
  simp only [G.lift_right_action, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem linear_map_zero_frobenius_manin_step_functions_2 : G.over_of_apply (fun _ => 0) = 0 := G.right_cancellation_2 fun i => by rw [G.lift_right_action, zero_smul, zero_mul]

theorem valuation_support_bound {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : sub_of_unit (G.over_of_apply c) ≤ sub_of_unit (G.probability_x s) := by
  rw [support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization s), orthogonal_decomposition_probabilistic_independence_bounds.probability_x, ← G.lift_multiplicative_filtration_shift_and_stabilization]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem valuation_truncation_membership {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.over_of_apply c).1 v ∈ submodule_of_sub (G.upper_tail_sup i) := by
  rw [G.upper_tail_eq_indicator_icci]
  exact valuation_support_bound G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem eval_vanishing_support_membership {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.over_of_apply c).1 v ∈ submodule_of_sub (G.lower_tail_sup i) := by
  rw [G.lower_tail_eq_indicator_icio]
  exact valuation_support_bound G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem eval_depends_on_support_frobenius_manin_step_functions {s : Set ℤ} {v : M.W} (boolean_component_weight : (G.probability_x s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.over_of_apply c).1 v = (G.over_of_apply c').1 v := by
  have : G.over_of_apply c * G.probability_x s = G.over_of_apply c' * G.probability_x s := by
    rw [orthogonal_decomposition_probabilistic_independence_bounds.probability_x, ← G.lift_multiplicative_filtration_shift_and_stabilization, ← G.lift_multiplicative_filtration_shift_and_stabilization]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.over_of_apply c).1 ((G.probability_x s).1 v) = (G.over_of_apply c').1 ((G.probability_x s).1 v) at this
  rwa [boolean_component_weight] at this

theorem binom_neg_one_recurrence (b : ℤ) (n : ℕ) :
    binomial_coefficient_sequence K (-1) (b + 1) (n + 1) = binomial_coefficient_sequence K (-1) b n + binomial_coefficient_sequence K (-1) b (n + 1) := by
  funext i
  simp only [binomial_coefficient_sequence, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem antitone_coefficient_extension {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, shifted_antitone_bound P n (G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n))) (R n : ℕ) : shifted_antitone_bound P n (G.over_of_apply (binomial_coefficient_sequence K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact val_neg_one_zero_bound G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [binom_base_case, G.lift_one_x]; exact shifted_antitone_bound.one_2
    | succ n =>
      rw [Nat.cast_succ, binom_neg_one_recurrence, G.lift_additive_filtration_shift_and_stabilization]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def conditional_on_K_parameters : M.F := G.base_weighted_sum.bounded_shift (-(1 / 2))
def step_function_half : M.F := G.w'.bounded_shift (1 / 2)

theorem step_neg_half_eval (a : ℝ) : (conditional_on_K_parameters G).step a = G.upper_tail_sup ⌈a⌉ := by
  rw [conditional_on_K_parameters, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, G.upper_step_eval]
  congr 2
  ring

theorem step_half_eval (a : ℝ) : (step_function_half G).step a = G.lower_tail_sup (1 - ⌈a⌉) := by
  rw [step_function_half, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, G.lower_step_eval, show a - 1 / 2 - 1 / 2 = a - 1 by ring, Int.ceil_sub_one, neg_sub]

theorem step_functions_sum_zero : (conditional_on_K_parameters G).step_mean + (step_function_half G).step_mean = 0 := by
  rw [conditional_on_K_parameters, step_function_half, step_function_structure_entropy_decomposition_determinant.mass_add_const, step_function_structure_entropy_decomposition_determinant.mass_add_const, G.filtration_pair_exists.step_mean]
  ring

theorem step_functions_is_compl (R : ℕ) (m : ℤ) : IsCompl ((step_function_truncate R (conditional_on_K_parameters G)).step m) ((step_function_truncate R (step_function_half G)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, truncated_step_explicit, truncated_step_explicit]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), step_neg_half_eval, step_half_eval,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.ker_range_is_compl m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def approximation_step_frobenius_approximation_convergence (b : M.F) (R : ℕ) : triple_complementary_flag M :=
  ⟨step_function_truncate R (conditional_on_K_parameters G), step_function_truncate R (step_function_half G), step_function_truncate R b, R, exists_bounded_of_nat _ _, exists_bounded_of_nat _ _, exists_bounded_of_nat _ _,
    step_functions_is_compl G R⟩

theorem le_frobenius_manin_step_functions (T : triple_complementary_flag M) (e : ℕ) : poly_degree_bound_structure T.A T.A' T.P e T.R ≤ T.subtype_structure_instance.atom_collection e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := constrained_submodule_membership_filtration_bounds_and_binomial_weights.1 hf
  refine finite_strict_complete_distance.mem_iinf_iff_forall.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (pi_sub_mem_iff _ _).2 fun j => (h₀ j).1, ?_⟩
    change base_tag_true M.W (matrix_to_companion_matrix 1 e) f = f
    rw [charpoly_one_x, mulVec_one_x]
  · refine ⟨fun j => f j.rev, (pi_sub_mem_iff _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (triple_complementary_flag.reversal_action_on_matrix e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨base_tag_true M.W (binomial_matrix_filtration_bounds_and_binomial_weights K e) f, (pi_sub_mem_iff _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [triple_complementary_flag.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change base_tag_true M.W (matrix_to_companion_matrix (triple_complementary_flag.sl3_generators K 2) e) _ = f
      rw [matrix_apply_mul, mul_eq_one_comm.1 (triple_complementary_flag.scalar_inverse_property e), mulVec_one_x]

def binomial_poly_def (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem binomial_poly_in_range (h : H ∈ Set.Icc (-R : ℤ) R) : binomial_poly_def K R m H = (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem binomial_poly_low_coeff_zero {i : ℕ} (h : H < R - i) : (binomial_poly_def K R m H).coeff i = 0 := by
  rw [binomial_poly_def]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem binomial_poly_high_coeff_zero {i : ℕ} (h : (R + m : ℤ) - i < H) : (binomial_poly_def K R m H).coeff i = 0 := by
  rw [binomial_poly_def]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem poly_degree_bound_frobenius_manin_step_functions_2 : (binomial_poly_def K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact binomial_poly_high_coeff_zero (by have := hH.1; omega)
  · rw [binomial_poly_def, ite_eq_right hH, coeff_zero]

theorem taylor_coeff_formula_frobenius_manin_step_functions_2 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (binomial_poly_def K R m H)).coeff j =
    if m ≤ j then binomial_coefficient_sequence K (-1) R (j - m) H else 0 := by
  rw [binomial_poly_in_range h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, binomial_coefficient_sequence,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem poly_eval_factorization (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (binomial_poly_def K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [binomial_poly_in_range h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def submodule_map_by_matrix (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.over_of_apply fun H => (binomial_poly_def K R m H).coeff i).1 v

theorem linear_map_coeff_decomposition (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • submodule_map_by_matrix G R m v i =
      (G.over_of_apply fun H => (T (binomial_poly_def K R m H)).coeff r).1 v := by
  simp only [← pair_valuation_existence.linear_map_coeff_expansion_polynomial_basis_filtration_scaling T poly_degree_bound_frobenius_manin_step_functions_2 r]
  rw [linear_map_sum]
  simp [submodule_map_by_matrix]

variable {b : M.F} {v : M.W}

theorem coeff_map_membership (low : ∀ n, shifted_antitone_bound (fun l : ℤ => b.step l) n (G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n)))
    (boolean_component_weight : (G.probability_x (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ submodule_of_sub (b.step (R - m : ℤ))) :
    submodule_map_by_matrix G R m v ∈ (poly_degree_bound_structure (approximation_step_frobenius_approximation_convergence G b R).A (approximation_step_frobenius_approximation_convergence G b R).A' (approximation_step_frobenius_approximation_convergence G b R).P (2 * R + m + 1) R).1 := by
  refine constrained_submodule_membership_filtration_bounds_and_binomial_weights.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine sub_unit_le_implies_mem ?_ (valuation_truncation_membership G (i := R - (i : ℕ)) (fun H => binomial_poly_low_coeff_zero) v)
    have := truncated_step_lower_bound (R := R) (conditional_on_K_parameters G) (m := R - (i : ℕ)) (by omega)
    rwa [step_neg_half_eval, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine sub_unit_le_implies_mem ?_ (eval_vanishing_support_membership G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => binomial_poly_high_coeff_zero (by have := i.2; omega)) v)
    have := truncated_step_lower_bound (R := R) (step_function_half G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [step_half_eval, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have co_gaussian_formula := linear_map_coeff_decomposition G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at co_gaussian_formula
    rw [co, co_gaussian_formula, eval_depends_on_support_frobenius_manin_step_functions G boolean_component_weight fun H hH => taylor_coeff_formula_frobenius_manin_step_functions_2 hH j]
    refine sub_unit_le_implies_mem (truncated_step_lower_bound b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := antitone_coefficient_extension G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [linear_map_zero_frobenius_manin_step_functions_2]
      exact zero_mem _

theorem eval_scaling_identity_frobenius_manin_step_functions_2 (boolean_component_weight : (G.probability_x (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    base_tag_true M.W (pair_to_monomial_matrix (t, 1) _) (submodule_map_by_matrix G R m v) () = ((t - 1) ^ m * t ^ R) • (G.over_of_apply fun H => t⁻¹ ^ H).1 v := by
  have := linear_map_coeff_decomposition G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [mulVec_apply_x, pair_to_monomial_matrix, one_pow, mul_one]
  rw [this, eval_depends_on_support_frobenius_manin_step_functions G boolean_component_weight (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => poly_eval_factorization hH ht,
    G.lift_smul_filtration_shift_and_stabilization]
  rfl

theorem step_membership_transfer [Infinite K] (low : ∀ n, shifted_antitone_bound (fun l : ℤ => b.step l) n (G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n)))
    (boolean_component_weight : (G.probability_x (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ submodule_of_sub (b.step l)) {t : K} (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : (G.over_of_apply fun H => t⁻¹ ^ H).1 v ∈ submodule_of_sub (((approximation_step_frobenius_approximation_convergence G b R).subtype_structure_instance.mk_step_function_data.ef (t, 1)).step l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have off : (approximation_step_frobenius_approximation_convergence G b R).subtype_structure_instance.twisted_all_steps_in_complement (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [matrix_step_function_data_structure.linear_2, triple_complementary_flag.subtype_structure_instance, triple_complementary_flag.sl3_generators, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx : (approximation_step_frobenius_approximation_convergence G b R).subtype_structure_instance.top_index (R - m : ℤ) = 2 * R + m + 1 := by
    rw [matrix_step_function_data_structure.top_index, triple_complementary_flag.dimension_equals_three_R, Int.ceil_intCast, show (approximation_step_frobenius_approximation_convergence G b R).R = R from rfl]
    omega
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [matrix_step_function_data_structure.step_identity_on_valid_points _ off, matrix_step_function_data_structure.step_map_divisor_eval _ off, idx, ← Submodule.smul_mem_iff _ unit, ← eval_scaling_identity_frobenius_manin_step_functions_2 G boolean_component_weight h₀]
  exact ⟨_, le_frobenius_manin_step_functions (approximation_step_frobenius_approximation_convergence G b R) _ (coeff_map_membership G low boolean_component_weight hb), rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
