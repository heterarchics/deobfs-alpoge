module

public import Proofs.zeta_approximation_sieve
import Proofs.pair_density_independence
import Proofs.entropy_log_ratio_bound
import Proofs.modular_arithmetic_division

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.root_continuity_and_factorization

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

section perm_preserves_agreement_sets

variable {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem digit_is_zero_or_one {v : ℤ} (boolean_component_weight : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    e.eval_sum_x v X π = 0 ∨ e.eval_sum_x v X π = 1 := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) := le_trans (mul_le_mul_of_nonneg_left h2.le boolean_component_weight) h
  have quadratic_form_real_part_nonnegativity : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) :=
    add_nonneg (by positivity) (mul_nonneg boolean_component_weight (by positivity))
  have moller_character_formula := Int.ediv_nonneg quadratic_form_real_part_nonnegativity hU.le
  have modular_difference_expression_derivative : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ) < 2 :=
    Int.ediv_lt_of_lt_mul hU (by linarith)
  unfold eval_sum_x
  omega

theorem nat_cast_digit_equals_int_digit {v : ℤ} (boolean_component_weight : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    ((e.box_sign_indicator v X π : ℕ) : ℤ) = e.eval_sum_x v X π := by
  rcases e.digit_is_zero_or_one boolean_component_weight X π h with h' | h' <;> simp [box_sign_indicator, h']

theorem ex_bijective {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ) :
    Function.Bijective (e.ex (q := q) a wi) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨modular_arithmetic_extractions.extraction_injective e ha wi, modular_arithmetic_extractions.card_box_eq_card_box_of_equiv e ha⟩

private theorem at_up_equals_a_times_q (a : ℕ) (π : Pl) : e.rescale_modulus a q (e.up π) = a * q (e.up π) := by
  simp [rescale_modulus, root_continuity_and_factorization.up]

private theorem scaled_modulus_lower (a : ℕ) (π : Pl) : e.rescale_modulus a q (e.lo π) = q (e.lo π) / a := by
  simp [rescale_modulus, root_continuity_and_factorization.lo]

private theorem ex_upper_equals_lift (a : ℕ) (wi : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.ex a wi X' (e.up π) = ((e.lifted_offset a wi X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [ex, root_continuity_and_factorization.up]

private theorem ex_lower_equals_lift (a : ℕ) (wi : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.ex a wi X' (e.lo π) = ((e.lifted_coordinate a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [ex, root_continuity_and_factorization.lo]

private theorem lt_modulus {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.lifted_coordinate a X' π < q (e.lo π) := by
  have h_coeff_eq_5 : (X' (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.scaled_modulus_lower a π)
  unfold lifted_coordinate
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by have := ha.1; omega)
  have h3 : a * ((X' (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h_coeff_eq_5
  have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
  rw [Nat.mul_add, mul_one] at h3
  omega

private theorem lt_upper_modulus {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] {wi : ℤ} (hw : 0 ≤ wi) (X' : Box (e.rescale_modulus a q))
    (π : Pl) : e.lifted_offset a wi X' π < q (e.up π) := by
  have hL : (X' (e.up π)).val < a * q (e.up π) := lt_of_lt_of_eq (ZMod.val_lt _) (e.at_up_equals_a_times_q a π)
  have h_analytic_on_ball : (X' (e.up π)).val / a < q (e.up π) := Nat.div_lt_of_lt_mul hL
  have val_div_lt_q : (((X' (e.up π)).val / a : ℕ) : ℤ) < q (e.up π) := by exact_mod_cast h_analytic_on_ball
  have h0 : (0 : ℤ) ≤ wi * (e.lifted_coordinate a X' π : ℤ) := mul_nonneg hw (by positivity)
  unfold lifted_offset
  have : (0 : ℤ) ≤ ((X' (e.lo π)).val : ℤ) := by positivity
  linarith

private theorem eq_neg_div {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ) (X' : Box (e.rescale_modulus a q))
    (π : Pl) : e.inverse_linear_comb a wi X' π = -(e.lifted_offset a wi X' π / q (e.up π)) := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have imaginary_part_inequality : (0 : ℤ) < a := by exact_mod_cast ha.1
  have hlo : ((e.ex a wi X' (e.lo π)).val : ℤ) = e.lifted_coordinate a X' π := by
    rw [e.ex_lower_equals_lift, ZMod.val_natCast_of_lt (e.lt_modulus ha X' π)]
  have bound_monotone_exponent : ((e.ex a wi X' (e.up π)).val : ℤ) = e.lifted_offset a wi X' π % q (e.up π) := by
    rw [e.ex_upper_equals_lift, ZMod.val_intCast]
  have hL : ((X' (e.up π)).val : ℤ) =
      a * (((X' (e.up π)).val / a : ℕ) : ℤ) + (((X' (e.up π)).val % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold inverse_linear_comb
  rw [hlo, bound_monotone_exponent]
  have hnum : (a : ℤ) * (e.lifted_offset a wi X' π % q (e.up π) + wi * e.lifted_coordinate a X' π) + e.lifted_coordinate a X' π -
      ((X' (e.up π)).val : ℤ) = ((a : ℤ) * q (e.up π)) * (-(e.lifted_offset a wi X' π / q (e.up π))) := by
    rw [Int.emod_def, hL]
    simp only [lifted_offset, lifted_coordinate]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (mul_pos imaginary_part_inequality hU).ne']

theorem range_zero_to_two {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.rescale_modulus a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    0 ≤ e.inverse_linear_comb a wi X' π ∧ e.inverse_linear_comb a wi X' π ≤ 2 := by
  rw [e.eq_neg_div ha wi X' π]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hy1 := e.lt_upper_modulus hw X' π
  have hx : (X' (e.lo π)).val < q (e.lo π) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (ZMod.val_lt _) (e.scaled_modulus_lower a π)) (Nat.div_le_self _ _)
  have ideal_restriction_norm_bound := e.lt_modulus ha X' π
  have hx' : ((X' (e.lo π)).val : ℤ) < q (e.up π) := by
    have h0 := lt_of_lt_of_le hx hq
    exact_mod_cast h0
  have hwl : wi * (e.lifted_coordinate a X' π : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ideal_restriction_norm_bound.le) hw) hwq
  have hy2 : -(2 * (q (e.up π) : ℤ)) < e.lifted_offset a wi X' π := by
    unfold lifted_offset
    have : (0 : ℤ) ≤ (((X' (e.up π)).val / a : ℕ) : ℤ) := by positivity
    linarith
  set y := e.lifted_offset a wi X' π
  have hr0 : 0 ≤ y % (q (e.up π) : ℤ) := Int.emod_nonneg _ hU.ne'
  have hr1 : y % (q (e.up π) : ℤ) < q (e.up π) := Int.emod_lt_of_pos _ hU
  rw [Int.emod_def] at hr0 hr1
  set d := y / (q (e.up π) : ℤ)
  constructor
  · by_contra h
    have h1 : 1 ≤ d := by omega
    nlinarith
  · by_contra h
    have h1 : d ≤ -3 := by omega
    nlinarith

theorem cast_eq_x {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.rescale_modulus a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    ((e.inverse_sign_indicator a wi X' π : ℕ) : ℤ) = e.inverse_linear_comb a wi X' π := by
  have h := e.range_zero_to_two ha hw X' π hwq hq
  have : e.inverse_linear_comb a wi X' π = 0 ∨ e.inverse_linear_comb a wi X' π = 1 ∨ e.inverse_linear_comb a wi X' π = 2 := by omega
  rcases this with h' | h' | h' <;> simp [inverse_sign_indicator, h']

private theorem probability_congr {A B : product_finite_type → Prop} (h : ∀ o, A o ↔ B o) : probability_x A = probability_x B := by
  rw [show A = B from funext fun o => propext (h o)]

theorem nonvanishing_measure_bound_box_lifting_fundamentals_2 {v : ℤ} {Hn J : ℝ} (boolean_component_weight : 0 ≤ v) (h_bounded_growth : (v : ℝ) ≤ Hn) (left_kernel_of_one_minus_eps : 1 ≤ J) (X : product_finite_type → Box q)
    (hX : uniform_random_variable X) (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    probability_x (fun o => e.eval_sum_x v (X o) π ≠ 0) ≤ 2 / J := by
  have kernel_nonzero_2 : e.up π ≠ e.lo π := by simp [root_continuity_and_factorization.up, root_continuity_and_factorization.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have v_none_eq_x : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg boolean_component_weight
  have hiff : ∀ o, e.eval_sum_x v (X o) π ≠ 0 ↔ q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val := by
    intro o
    have hnum : ((X o (e.up π)).val : ℤ) + v * ((X o (e.lo π)).val : ℤ) =
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) := by push_cast; rw [v_none_eq_x]
    unfold eval_sum_x
    rw [hnum]
    constructor
    · intro h_measure_bound
      by_contra hlt
      rw [not_le] at hlt
      exact h_measure_bound (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt))
    · intro independent_on_Z h0
      have h1 := Int.ediv_le_ediv hU (show ((q (e.up π) : ℕ) : ℤ) ≤
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) by exact_mod_cast independent_on_Z)
      rw [Int.ediv_self hU.ne', h0] at h1
      omega
  have hcg : (fun o => e.eval_sum_x v (X o) π ≠ 0) =
      (fun o => q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val) :=
    funext fun o => propext (hiff o)
  rw [hcg]
  refine (density_and_independence_bounds.wrap_probability_bound (fun o => X o (e.up π)) (fun o => X o (e.lo π))
    (density_and_independence_bounds.box_independent_coordinates X hX kernel_nonzero_2) (fun b => v.toNat * b.val) (G := v.toNat * q (e.lo π))
    (fun b => Nat.mul_le_mul_left _ (ZMod.val_lt b).le)).trans ?_
  have coord_i_le_k_sq : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast v_none_eq_x
  have j_squared_eq_neg_one : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  rw [div_le_div_iff₀ hU' j_squared_eq_neg_one]
  push_cast
  rw [coord_i_le_k_sq]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h_bounded_growth (mul_nonneg hlo j_squared_eq_neg_one.le)]

theorem nonvanishing_measure_bound_box_lifting_fundamentals_3 {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (one_le_h : 1 ≤ Hn) (left_kernel_of_one_minus_eps : 1 ≤ J) (X' : product_finite_type → Box (e.rescale_modulus a q))
    (hX : uniform_random_variable X') (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    probability_x (fun o => e.inverse_linear_comb a wi (X' o) π ≠ 0) ≤ 2 / J := by
  have kernel_nonzero_2 : e.up π ≠ e.lo π := by simp [root_continuity_and_factorization.up, root_continuity_and_factorization.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  have hwn : ((wi.toNat : ℕ) : ℤ) = wi := Int.toNat_of_nonneg hw
  set w' := wi.toNat
  have hP : ∀ o, e.inverse_linear_comb a wi (X' o) π ≠ 0 →
      (X' o (e.up π)).val < ((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a)) * a := by
    intro o h
    rw [e.eq_neg_div ha wi (X' o) π] at h
    have hy1 := e.lt_upper_modulus hw (X' o) π
    have hneg : e.lifted_offset a wi (X' o) π < 0 := by
      by_contra independent_on_Z
      rw [not_lt] at independent_on_Z
      exact h (by rw [Int.ediv_eq_zero_of_lt independent_on_Z hy1, neg_zero])
    have ideal_restriction_norm_bound : e.lifted_coordinate a (X' o) π ≤ a * (X' o (e.lo π)).val + a := by
      unfold lifted_coordinate
      have := Nat.mod_lt (X' o (e.up π)).val ha0
      omega
    have low_bound_apply : wi * (e.lifted_coordinate a (X' o) π : ℤ) ≤ wi * ((a * (X' o (e.lo π)).val + a : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ideal_restriction_norm_bound) hw
    unfold lifted_offset at hneg
    have log_height_division_bound : (X' o (e.up π)).val / a < (X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) := by
      have : ((((X' o (e.up π)).val / a : ℕ) : ℤ)) <
          (((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) : ℕ) : ℤ) := by
        push_cast
        rw [hwn]
        push_cast at low_bound_apply hneg ⊢
        linarith
      exact_mod_cast this
    exact (Nat.div_lt_iff_lt_mul ha0).1 log_height_division_bound
  have hg : ∀ x : ZMod (e.rescale_modulus a q (e.lo π)),
      (x.val + w' * (a * x.val + a)) * a ≤ (q (e.lo π) + w' * q (e.lo π)) * a := by
    intro x
    have h1 : x.val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.scaled_modulus_lower a π)
    have h2 : a * (x.val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1
    have h3 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    have h4 : x.val ≤ q (e.lo π) := le_trans h1.le (Nat.div_le_self _ _)
    rw [Nat.mul_add, mul_one] at h2
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add h4 (Nat.mul_le_mul_left _ (by omega))
  refine (density_and_independence_bounds.conditional_event_density_bound (fun o => X' o (e.up π)) (fun o => X' o (e.lo π))
    (density_and_independence_bounds.box_independent_coordinates X' hX kernel_nonzero_2) _ hg hP).trans ?_
  rw [e.at_up_equals_a_times_q a π]
  have hwr : ((w' : ℕ) : ℝ) = (wi : ℝ) := by exact_mod_cast hwn
  have j_squared_eq_neg_one : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haU : (0 : ℝ) < ((a * q (e.up π) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (a : ℝ) * q (e.up π) := mul_pos (by linarith) hU'
    exact_mod_cast h0
  rw [div_le_div_iff₀ haU j_squared_eq_neg_one]
  push_cast
  rw [hwr]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  have h1 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * Hn * ((q (e.lo π) : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlo j_squared_eq_neg_one.le)
  have h2 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * (q (e.up π) : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)]

theorem entropy_bound_box_lifting_fundamentals_2 {v : ℤ} {Hn J : ℝ} (boolean_component_weight : 0 ≤ v) (h_bounded_growth : (v : ℝ) ≤ Hn) (left_kernel_of_one_minus_eps : 4 ≤ J) (X : product_finite_type → Box q)
    (hX : uniform_random_variable X) (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.box_sign_indicator v (X o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine entropy_bound.entropy_bound_log_ratio_entropy_bound (c := 1) (by norm_num) (fun o => e.box_sign_indicator v (X o)) (hX.1.comp (e.box_sign_indicator v)) left_kernel_of_one_minus_eps
    fun π => ?_
  rw [probability_congr (fun o => show e.box_sign_indicator v (X o) π ≠ 0 ↔ e.eval_sum_x v (X o) π ≠ 0 by
    unfold box_sign_indicator; split_ifs with h <;> simp [h])]
  exact e.nonvanishing_measure_bound_box_lifting_fundamentals_2 boolean_component_weight h_bounded_growth hJ1 X hX π (hq π)

theorem entropy_bound_box_lifting_fundamentals_3 {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (one_le_h : 1 ≤ Hn) (left_kernel_of_one_minus_eps : 4 ≤ J) (X' : product_finite_type → Box (e.rescale_modulus a q))
    (hX : uniform_random_variable X') (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.inverse_sign_indicator a wi (X' o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine entropy_bound.entropy_bound_log_ratio_entropy_bound (c := 2) le_rfl (fun o => e.inverse_sign_indicator a wi (X' o)) (hX.1.comp (e.inverse_sign_indicator a wi)) left_kernel_of_one_minus_eps
    fun π => ?_
  rw [probability_congr (fun o => show e.inverse_sign_indicator a wi (X' o) π ≠ 0 ↔ e.inverse_linear_comb a wi (X' o) π ≠ 0 by
    unfold inverse_sign_indicator; split_ifs <;> simp_all)]
  exact e.nonvanishing_measure_bound_box_lifting_fundamentals_3 ha main_implication_one_holds_number_theoretic_transfer hw hwH one_le_h hJ1 X' hX π (hq π)

end perm_preserves_agreement_sets

section Action

variable {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem distributes_over_pair (v : ℤ) (B : Box Q) (D : Box q) (α : σ) (hα : ¬ e.is_up α) :
    e.rel_update v (zmod_shift_add B D) α = zmod_shift_add (e.rel_update v B) (e.rel_update v D) α := by
  simp only [e.box_translation_fixes_unconstrained v _ α hα, zmod_shift_add]

theorem pair_upper_formula (v : ℤ) (B : Box Q) (D : Box q) (π : Pl)
    (hlo : (B (e.lo π)).val + (D (e.lo π)).val < Q (e.lo π)) :
    e.rel_update v (zmod_shift_add B D) (e.up π) =
      e.rel_update v B (e.up π) + (((e.rel_update v D (e.up π)).val : ℕ) : ZMod (Q (e.up π))) +
        ((((q (e.up π) : ℤ) * e.eval_sum_x v D π : ℤ)) : ZMod (Q (e.up π))) := by
  rw [e.box_translation_upper_bound_shift, e.box_translation_upper_bound_shift, e.box_translation_upper_bound_shift]
  simp only [zmod_shift_add]
  have h_delta_bound_10 : (D (e.lo π)).val < Q (e.lo π) := by omega
  have complex_sign_to_zmod2 : (B (e.lo π) + (((D (e.lo π)).val : ℕ) : ZMod (Q (e.lo π)))).val =
      (B (e.lo π)).val + (D (e.lo π)).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt h_delta_bound_10]
    omega
  rw [complex_sign_to_zmod2]
  set z : ℤ := ((D (e.up π)).val : ℤ) + v * ((D (e.lo π)).val : ℤ) with hz
  have h_approx_cond_14 : D (e.up π) + (((v * ((D (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) = ((z : ℤ) : ZMod (q (e.up π))) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
  have h_unit_modulation : e.eval_sum_x v D π = z / (q (e.up π) : ℤ) := rfl
  rw [h_approx_cond_14, h_unit_modulation]
  have hv' : (((((z : ℤ) : ZMod (q (e.up π))).val : ℕ)) : ZMod (Q (e.up π))) = ((z % (q (e.up π) : ℤ) : ℤ) : ZMod (Q (e.up π))) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  rw [hv']
  have key : ((z % (q (e.up π) : ℤ) + (q (e.up π) : ℤ) * (z / (q (e.up π) : ℤ)) : ℤ) : ZMod (Q (e.up π))) = ((z : ℤ) : ZMod (Q (e.up π))) := by
    rw [Int.emod_def]; ring_nf
  rw [hz] at key
  push_cast at key ⊢
  linear_combination -key

def carry_contribution (a : ℕ) (X' : Box (e.rescale_modulus a Q)) (D : Box (e.rescale_modulus a q)) (π : Pl) : ℤ :=
  ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)

theorem ex_lo_pair_formula {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] [∀ α, NeZero (e.rescale_modulus a q α)] (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q)
    (haq : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ) (X' : Box (e.rescale_modulus a Q)) (D : Box (e.rescale_modulus a q)) (π : Pl)
    (bound_monotone_exponent : (X' (e.up π)).val + (D (e.up π)).val < e.rescale_modulus a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.rescale_modulus a Q (e.lo π)) :
    e.ex a wi (zmod_shift_add X' D) (e.lo π) =
      e.ex a wi X' (e.lo π) + ((((e.lifted_coordinate a D π : ℕ) : ℤ) - a * e.carry_contribution a X' D π : ℤ) : ZMod (Q (e.lo π))) := by
  rw [modular_arithmetic_extractions.ex_lower_equals_lift, modular_arithmetic_extractions.ex_lower_equals_lift, ← Int.cast_natCast (e.lifted_coordinate a (zmod_shift_add X' D) π),
    modular_arithmetic_extractions.extraction_lower_additivity e X' D π bound_monotone_exponent hlo]
  unfold carry_contribution
  push_cast
  ring

theorem ex_up_pair_formula {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] [∀ α, NeZero (e.rescale_modulus a q α)] (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q)
    (haq : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ) (X' : Box (e.rescale_modulus a Q)) (D : Box (e.rescale_modulus a q)) (π : Pl)
    (bound_monotone_exponent : (X' (e.up π)).val + (D (e.up π)).val < e.rescale_modulus a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.rescale_modulus a Q (e.lo π)) :
    e.ex a wi (zmod_shift_add X' D) (e.up π) =
      e.ex a wi X' (e.up π) + ((e.lifted_offset a wi D π + e.carry_contribution a X' D π * (1 + wi * a) : ℤ) : ZMod (Q (e.up π))) := by
  have ha0 : 0 < a := h_log_deriv.1
  have hd := congrArg (Nat.cast : ℕ → ℤ) (modular_arithmetic_extractions.nat_div_add_quotient (X' (e.up π)).val (D (e.up π)).val a ha0)
  push_cast at hd
  rw [modular_arithmetic_extractions.ex_upper_equals_lift, modular_arithmetic_extractions.ex_upper_equals_lift]
  have hU : e.lifted_offset a wi (zmod_shift_add X' D) π =
      e.lifted_offset a wi X' π + (e.lifted_offset a wi D π + e.carry_contribution a X' D π * (1 + wi * a)) := by
    simp only [lifted_offset, modular_arithmetic_extractions.extraction_lower_additivity e X' D π bound_monotone_exponent hlo, modular_arithmetic_extractions.box_addition_val_eq X' D _ bound_monotone_exponent,
      modular_arithmetic_extractions.box_addition_val_eq X' D _ hlo]
    unfold carry_contribution
    push_cast at hd ⊢
    linear_combination hd
  rw [hU]
  push_cast
  ring

theorem ex_add_zmod_val {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] [∀ α, NeZero (e.rescale_modulus a q α)] (wi : ℤ)
    (X' : Box (e.rescale_modulus a Q)) (D : Box (e.rescale_modulus a q)) (i : h_pl_type)
    (h : (X' (e (Sum.inr i))).val + (D (e (Sum.inr i))).val < e.rescale_modulus a Q (e (Sum.inr i))) :
    e.ex a wi (zmod_shift_add X' D) (e (Sum.inr i)) =
      e.ex a wi X' (e (Sum.inr i)) + (((D (e (Sum.inr i))).val : ℕ) : ZMod (Q (e (Sum.inr i)))) := by
  have hD : (D (e (Sum.inr i))).val < e.rescale_modulus a Q (e (Sum.inr i)) := by omega
  simp only [ex, Equiv.symm_apply_apply, zmod_shift_add]
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hD]
  · push_cast; rfl
  · exact h

end Action

theorem measure_sum_vals_bound {Q q : ℕ} [NeZero Q] [NeZero q] (B : product_finite_type → ZMod Q) (D : product_finite_type → ZMod q)
    (h : uniform_random_variable fun o => (B o, D o)) : probability_x (fun o => Q ≤ (B o).val + (D o).val) ≤ (q : ℝ) / Q := by
  exact density_and_independence_bounds.wrap_probability_bound B D h (fun d => d.val) (G := q) (fun d => (ZMod.val_lt d).le)

end spectral_character_approximation.canonical_submodule_pair.root_continuity_and_factorization
