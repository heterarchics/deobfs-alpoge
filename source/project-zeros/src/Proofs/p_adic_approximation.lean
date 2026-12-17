module

public import Proofs.binomial_cone_transform
public import Proofs.periodic_norm_bounds
public import Proofs.torsion_torque_bound
public import Proofs.ternary_op_onepoint
public import Proofs.gaction_filtration_linear_map
public import Proofs.one_point_height_construction
public import Proofs.unit_subobject_action

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.p_adic_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M}

theorem p_adic_approximation_bound (zeta_vanishes_on_singleton : ∀ a, N.up.pushforward_measure {a} = 0) {y : M.F}
    (h : ∀ j i : ℕ, rmk_exp_scaling (N.of_Over_pair fun a => binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (ht : (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D ≠ 1) :
    entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure (twist_map_composition N y ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (units_to_order_iso_sub (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Λ : ℝ≥0 := (p : ℝ≥0) ^ D with hΛ
  have h_norm_nonzero : Λ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have lambda_eq_p_pow : (Λ : ℝ) = (p : ℝ) ^ D := by rw [hΛ]; push_cast; rfl
  have h_lambda_pos : (0 : ℝ) < Λ := by rw [lambda_eq_p_pow]; exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) D
  obtain ⟨G, -, bilinear_form_neg_left, independent_on_Z, hlt⟩ := N.existence_of_graded_object hp D
  set b : M.F := height_function_weighted_sum_integrability.shifted_step 0 (Λ • y) with b_def_3
  have hb : ∀ a, b.step a = (Λ • y).step (⌈a⌉ : ℤ) := fun a => by
    rw [b_def_3, height_function_weighted_sum_integrability.shifted_step_eval, sub_zero]
  have hint : ∀ a, b.step a = b.step (⌈a⌉ : ℤ) := fun a => by rw [hb, hb, Int.ceil_intCast]
  have hsy : ∀ a, (Λ • y).step a = y.step (a / Λ) := fun a => step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_norm_nonzero y a
  have low : ∀ n, filtration_bounds_and_binomial_weights.shifted_antitone_bound (fun l : ℤ => b.step l) n (G.of_Over_pair (binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) n)) := by
    intro n l
    show (b.step (l : ℝ)).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) n)) ≤ b.step ((l - n : ℤ) : ℝ)
    rw [bilinear_form_neg_left, hb, hb, Int.ceil_intCast, Int.ceil_intCast, hsy, hsy]
    have e : (((l - n : ℤ) : ℝ) / Λ) = (l : ℝ) / Λ - n / (p : ℝ) ^ D := by
      rw [← lambda_eq_p_pow]; push_cast; field_simp
    rw [e]
    exact h D n ((l : ℝ) / Λ)
  have height_of_finite_family_nonneg : (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 0 := t.ne_zero
  have height_eq_one_when_in_ring : (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 := fun h1 => ht (by rw [h1, one_pow])
  have hu : ((N.tor p D t)⁻¹).1 = G.of_Over_pair fun H => (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)⁻¹ ^ H := by
    rw [bilinear_form_neg_left, ← map_inv, filtration_pair.tor_coe]
    simp only [Units.val_inv_eq_inv_val]
  have last_component_7 := frobenius_manin_step_functions.eval_triv_three_eq_torsion G hint low height_of_finite_family_nonneg height_eq_one_when_in_ring hu
  have aeval_homogeneous_scaling_span_integrality_transcendence := frobenius_manin_step_functions.eval_triv_three_frobenius N.up y N.eval_composed_with_w_nonzero D (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)
  have exponential_decay_bound_on_set : ∀ r, (Λ • N.up).step r ≤ (frobenius_manin_step_functions.step_function_neg_half G).step (r - 1) := fun r => by
    rw [frobenius_manin_step_functions.forward_step_eq_ceil, independent_on_Z, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_norm_nonzero, ← lambda_eq_p_pow]
    refine N.up.anti (div_le_div_of_nonneg_right ?_ h_lambda_pos.le)
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have T_lower_bound_via_x : ∀ r, (frobenius_manin_step_functions.step_function_neg_half G).step r ≤ (Λ • N.up).step (r - 0) := fun r => by
    rw [frobenius_manin_step_functions.forward_step_eq_ceil, independent_on_Z, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_norm_nonzero, ← lambda_eq_p_pow, sub_zero]
    exact N.up.anti (div_le_div_of_nonneg_right (Int.le_ceil r) h_lambda_pos.le)
  have matrix_equality_on_adic_open : ∀ r, (Λ • N.eval_composed_with_w_nonzero).step r ≤ (frobenius_manin_step_functions.step_function_half G).step (r - 0) := fun r => by
    rw [frobenius_manin_step_functions.backward_step_eq_one_minus_ceil, hlt, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_norm_nonzero, sub_zero]
    refine le_iSup₂_of_le (f := fun b (_ : b > -((((1 - ⌈r⌉ : ℤ)) : ℝ) / (p : ℝ) ^ D)) => N.eval_composed_with_w_nonzero.step b) (r / Λ) ?_ le_rfl
    rw [← lambda_eq_p_pow, gt_iff_lt, ← neg_div, div_lt_div_iff_of_pos_right h_lambda_pos]
    have := Int.ceil_lt_add_one r
    push_cast
    linarith
  have inverse_shift_cancels : ∀ r, (frobenius_manin_step_functions.step_function_half G).step r ≤ (Λ • N.eval_composed_with_w_nonzero).step (r - 1) := fun r => by
    rw [frobenius_manin_step_functions.backward_step_eq_one_minus_ceil, hlt, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_norm_nonzero]
    refine iSup₂_le fun c hc => N.eval_composed_with_w_nonzero.anti ?_
    rw [← lambda_eq_p_pow, gt_iff_lt, ← neg_div] at hc
    have h2 : (r - 1) / Λ ≤ -(((1 - ⌈r⌉ : ℤ)) : ℝ) / Λ := by
      refine div_le_div_of_nonneg_right ?_ h_lambda_pos.le
      have := Int.le_ceil r
      push_cast
      linarith
    linarith
  have one_le_y_x : ∀ r, (Λ • y).step r ≤ b.step (r - 1) := fun r => by
    rw [hb]
    refine (Λ • y).anti ?_
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have residual_vector : ∀ r, b.step r ≤ (Λ • y).step (r - 0) := fun r => by
    rw [hb, sub_zero]
    exact (Λ • y).anti (Int.le_ceil r)
  have product_term_definition := frobenius_manin_step_functions.eval_triv_three_step_shift exponential_decay_bound_on_set one_le_y_x matrix_equality_on_adic_open ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
  have zmod_two := frobenius_manin_step_functions.eval_triv_three_step_shift T_lower_bound_via_x residual_vector inverse_shift_cancels ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, last_component_7] at product_term_definition zmod_two
  have hW : ∀ a, (twist_map_composition N y ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).step a =
      ((Λ : ℝ≥0) • limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function N.up y N.eval_composed_with_w_nonzero) ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).step (Λ * a) := by
    intro a
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_norm_nonzero, mul_div_cancel_left₀ _ h_lambda_pos.ne']
    rfl
  have hV : ∀ a, (units_to_order_iso_sub (N.tor p D t)⁻¹ • y).step a = ((Λ • y).step (Λ * a)).sub_map_by_endomorphism ((N.tor p D t)⁻¹).1 := by
    intro a
    rw [units_action_step_commutes, hsy, mul_div_cancel_left₀ _ h_lambda_pos.ne']
  have h3 : (3 : ℝ) / (p : ℝ) ^ D = 3 / Λ := by rw [lambda_eq_p_pow]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hW, hV, h3]
    refine (product_term_definition (Λ * a)).trans ?_
    rw [equiv_step_commutes]
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (residual_vector _)).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ ((Λ • y).anti ?_))
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
  · rw [hW, hV, h3]
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (one_le_y_x _)).trans ?_
    rw [← equiv_step_commutes]
    refine (zmod_two (Λ * a - 1)).trans (step_function_structure_entropy_decomposition_determinant.anti _ ?_)
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith

