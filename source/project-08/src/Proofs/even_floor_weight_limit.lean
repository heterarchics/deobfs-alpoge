module

public import Proofs.limit_stabilization_convergence
public import Proofs.frobenius_wronskian_height
public import Proofs.gl2_matrix_fixed_points

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

def tag_of (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem wt_const_eq_even_floor (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => tag_of p ω e := rfl

theorem even_floor_is_even (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (tag_of p ω e) := even_two_mul _

theorem even_floor_le_weight (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (tag_of p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [tag_of]
  push_cast at h ⊢
  linarith

theorem even_floor_lt_weight_plus_two (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < tag_of p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [tag_of]
  push_cast at h ⊢
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem p_pow_e_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem qparam_series_vanishing_coefficients_limit (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem even_floor_div_p_pow_tendsto_omega (ω : ℝ≥0) : Tendsto (fun e => (tag_of p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have ideal_restriction_norm_bound : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (qparam_series_vanishing_coefficients_limit (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ideal_restriction_norm_bound tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (p_pow_e_pos e)]
    linarith [even_floor_lt_weight_plus_two p ω e]
  · rw [div_le_iff₀ (p_pow_e_pos e)]
    linarith [even_floor_le_weight p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem exists_coprime_poly_pair : ∃ f g : ℕ → (ZMod p)[X], ∀ e, optimal_coprime_pair (fun _ => tag_of p ω e) N (f e) (g e) := by
  choose f g h using fun e => nonneg_invariant_for_even_multiplicity (fun _ => tag_of p ω e) (fun _ => even_floor_is_even p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

theorem bound_implies_upper_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (global_weighted_sum (fun _ => tag_of p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (limit_delta_constant_weight N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_coprime_poly_pair N ω
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (qparam_series_vanishing_coefficients_limit (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (tendsto_weighted_ratio_and_equality N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (p_pow_e_pos e), add_mul, div_mul_cancel₀ _ (p_pow_e_pos e).ne']
  exact h e _ _ (hfg e).1

theorem exact_value_when_positive (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (limit_delta_constant_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ jac_times_prod N ω = id := by
  have complex_sign_to_zmod2 : reduce_modulo_place (1 : (ZMod p)[X]) X = id := by simpa using frobenius_pow_is_identity (p := p) 0
  rw [← complex_sign_to_zmod2]
  refine limit_determines_weight N (fun _ => ω) isCoprime_one_left h ?_
  have hl := even_floor_div_p_pow_tendsto_omega (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := p_pow_e_pos (p := p) e
  rw [wt_const_eq_even_floor, map_one, expand_X, height_of_one_and_power_of_X]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

theorem continuous_frobenius_polynomial_weights : Continuous fun ω : ℝ≥0 => (limit_delta_constant_weight N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using limit_lipschitz_bound_probabilistic_independence_bounds N (fun _ => x) fun _ => y

theorem exact_value_on_interval {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (limit_delta_constant_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {x : ℝ≥0 | (limit_delta_constant_weight N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (continuous_frobenius_polynomial_weights N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_subset_iff.2 (fun x hx => (exact_value_when_positive N x (h x hx)).1) hω

theorem card_two_implies_zero (h2 : N.card = 2) : (limit_delta_constant_weight N ω : ℝ) = 0 := by
  refine le_antisymm (bound_implies_upper_bound N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := global_sum_two_points_nonpositive (tag_of p ω e) h2 h
  simpa using this

theorem weight_formula_large_card (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (limit_delta_constant_weight N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [card_two_implies_zero N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have transition_matrix_existence : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one transition_matrix_existence]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' transition_matrix_existence]
  rw [exact_value_on_interval N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' transition_matrix_existence] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

theorem weight_formula_card3 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (limit_delta_constant_weight N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have boolean_component_weight : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [exact_value_on_interval N ω huv (fun x hx => ?_) ⟨h₁, boolean_component_weight⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

theorem ratio_bound_under_gap_condition (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * tag_of p ω e) : 4 * (p : ℝ) ^ j - 3 * tag_of p ω e ≤ 6 := by
  have hq := p_pow_e_pos (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * tag_of p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [even_floor_le_weight p ω e])
  linarith [even_floor_lt_weight_plus_two p ω e]

theorem weight_upper_bound_card3 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (limit_delta_constant_weight N ω : ℝ) ≤ 3 * ω / 5 := by
  refine bound_implies_upper_bound N ω (c := 6) fun e f g hfg => ?_
  have hle := even_floor_le_weight p ω e
  rcases height_dichotomy_coprime_polynomials (tag_of p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (global_weighted_sum (fun _ => tag_of p ω e) N f g : ℝ) ≤ 3 * tag_of p ω e := by exact_mod_cast hb
    linarith
  · have hb := (height_bound_for_coprime_pair_with_power (tag_of p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (global_weighted_sum (fun _ => tag_of p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * tag_of p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [ratio_bound_under_gap_condition ω h hj]

theorem existence_coprime_polys_weight (h : 0 < limit_delta_constant_weight N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < global_weighted_sum (fun _ => a) N f g ∧ reduce_modulo_place f g = jac_times_prod N ω := by
  obtain ⟨f, g, hfg⟩ := exists_coprime_poly_pair N ω
  obtain ⟨hlim, complex_sign_to_zmod2⟩ := tendsto_weighted_ratio_and_equality N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < limit_delta_constant_weight N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (complex_sign_to_zmod2 h)).exists
  refine ⟨tag_of p ω e, f e, g e, even_floor_is_even p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (p_pow_e_pos e)).1 he₁

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
