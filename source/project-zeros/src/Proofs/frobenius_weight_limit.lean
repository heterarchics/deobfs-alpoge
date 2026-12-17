module
public import Proofs.limiting_density_stabilization
public import Proofs.frobenius_wronskian
public import Proofs.gl2_fixed_points

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

def tag_of (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem wt_const_eq_even_floor (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => tag_of p ω e := rfl

theorem even_floor_is_even (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (tag_of p ω e) := even_two_mul _

theorem upper_bound_frobenius_polynomial_weights (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (tag_of p ω e : ℝ) ≤ p ^ e * ω := by
  have h := NNReal.coe_le_coe.2 (Nat.floor_le (a := (p : ℝ≥0) ^ e * ω / 2) (by positivity))
  push_cast at h
  unfold tag_of
  push_cast
  linarith

theorem lower_bound_frobenius_polynomial_weights (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < tag_of p ω e + 2 := by
  have h := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω / 2))
  push_cast at h
  unfold tag_of
  push_cast
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem p_pow_e_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem geometric_decay_to_zero (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem normalized_limit_frobenius_polynomial_weights (ω : ℝ≥0) : Tendsto (fun e => (tag_of p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hl : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_const_nhds (x := (ω : ℝ))).sub (geometric_decay_to_zero (p := p) 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have hp := p_pow_e_pos (p := p) e
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [lower_bound_frobenius_polynomial_weights p ω e]
  · rw [div_le_iff₀ (p_pow_e_pos e)]
    linarith [upper_bound_frobenius_polynomial_weights p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem exists_coprime_poly_pair : ∃ f g : ℕ → (ZMod p)[X], ∀ e, optimal_coprime_pair (fun _ => tag_of p ω e) N (f e) (g e) := by
  choose f g h using fun e => exists_coprime_pair_nonneg (fun _ => tag_of p ω e) (fun _ => even_floor_is_even p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

private theorem asymptotic_counting_with_coprime_bound {f g : ℕ → (ZMod p)[X]} (h : ∀ e, optimal_coprime_pair (fun _ => tag_of p ω e) N (f e) (g e)) :
    Tendsto (fun e => (global_weighted_sum (fun _ => tag_of p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limit_delta_constant_weight N ω)) ∧
      (0 < limit_delta_constant_weight N ω → ∀ᶠ e in atTop, reduce_modulo_place (f e) (g e) = transform_state N ω) := by
  simpa only [wt_const_eq_even_floor] using tendsto_weighted_ratio_and_equality N (fun _ => ω) f g fun e => by
    rw [wt_const_eq_even_floor]
    exact h e

theorem limit_bounded_by_uniform_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (global_weighted_sum (fun _ => tag_of p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (limit_delta_constant_weight N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_coprime_poly_pair N ω
  have hu : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (geometric_decay_to_zero (p := p) c)
  refine le_of_tendsto_of_tendsto' (asymptotic_counting_with_coprime_bound N ω hfg).1 hu fun e => ?_
  have hp := p_pow_e_pos (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [h e (f e) (g e) (hfg e).1]

theorem exact_formula_when_positive (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (limit_delta_constant_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ transform_state N ω = id := by
  have key : ∀ e : ℕ,
      (global_weighted_sum (wt p (fun _ => ω) e) N (expand _ (p ^ e) (1 : (ZMod p)[X]))
          (expand _ (p ^ e) X) : ℝ) / p ^ e =
        N.card * min ((tag_of p ω e : ℝ) / p ^ e) (2 - (tag_of p ω e : ℝ) / p ^ e) - 2 := fun e => by
    have hp := p_pow_e_pos (p := p) e
    have h2 : (2 : ℝ) - tag_of p ω e / p ^ e = (2 * p ^ e - tag_of p ω e) / p ^ e := by field_simp
    rw [wt_const_eq_even_floor, map_one, expand_X, invariant_one_xpow_frobenius, h2, min_div_div_right hp.le]
    push_cast
    field_simp
  have hl := ((((normalized_limit_frobenius_polynomial_weights (p := p) ω).min (tendsto_const_nhds.sub (normalized_limit_frobenius_polynomial_weights ω))).const_mul
    (N.card : ℝ)).sub_const 2).congr fun e => (key e).symm
  have := coprime_density_and_stabilization N (fun _ => ω) (f := 1) (g := X) isCoprime_one_left h hl
  exact ⟨this.1, this.2.trans (by simpa using frobenius_map_is_identity (p := p) 0)⟩

theorem continuity_of : Continuous fun ω : ℝ≥0 => (limit_delta_constant_weight N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq]
  simpa [Finset.sum_const, nsmul_eq_mul] using density_lipschitz N (fun _ => x) (fun _ => y)

theorem exact_formula_on_interval {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (limit_delta_constant_weight N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      Set.EqOn (fun x : ℝ≥0 => (limit_delta_constant_weight N x : ℝ)) (fun x => N.card * min (x : ℝ) (2 - x) - 2)
          (Set.Ioo u v) :=
    fun x hx => (exact_formula_when_positive N x (h x hx)).1
  have hc := heq.closure (continuity_of N)
    ((continuous_const.mul
      (NNReal.continuous_coe.min (continuous_const.sub NNReal.continuous_coe))).sub continuous_const)
  rw [closure_Ioo huv.ne] at hc
  exact hc hω

theorem zero_when_card_two (h2 : N.card = 2) : (limit_delta_constant_weight N ω : ℝ) = 0 := by
  refine le_antisymm (limit_bounded_by_uniform_bound N ω (b := 0) (c := 0) fun e f g hfg => ?_)
      (NNReal.coe_nonneg _)
  simpa using (Int.cast_le (R := ℝ)).2 (sum_local_two_points_nonpositive (tag_of p ω e) h2 hfg)

theorem limit_delta_constant_weight_formula (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (limit_delta_constant_weight N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have h_orthogonal_nilpotent : (0 : ℝ) ≤ ω := ω.2
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have hc' : (N.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hc
    have : 2 ≤ N.card := by exact_mod_cast (show (2 : ℝ) ≤ N.card by nlinarith)
    have h2 : N.card = 2 := by omega
    rw [h2] at h₁ ⊢
    rw [zero_when_card_two N ω h2]
    push_cast at h₁ ⊢
    linarith
  · have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast hc
    have hu1 : (2 / N.card : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; push_cast; rw [div_lt_one (by linarith)]; linarith
    have hx : ∀ x ∈ Set.Ioo (2 / N.card : ℝ≥0) 1, 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
      rintro x ⟨hx1, hx2⟩
      rw [← NNReal.coe_lt_coe] at hx1 hx2
      push_cast at hx1 hx2
      rw [div_lt_iff₀ (by linarith)] at hx1
      rw [min_eq_left (by linarith)]; linarith
    have hω : ω ∈ Set.Icc (2 / N.card : ℝ≥0) 1 := by
      refine ⟨?_, h₂⟩
      rw [← NNReal.coe_le_coe]; push_cast; rw [div_le_iff₀ (by linarith)]; linarith
    rw [exact_formula_on_interval N ω hu1 hx hω, min_eq_left (by linarith)]

theorem card_eq_three_weighted_bound (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (limit_delta_constant_weight N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hx : ∀ x ∈ Set.Ioo (1 : ℝ≥0) (4 / 3), 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
    rintro x ⟨hx1, hx2⟩
    rw [← NNReal.coe_lt_coe] at hx1 hx2
    push_cast at hx1 hx2
    rw [h3, min_eq_right (by linarith)]; push_cast; linarith
  have hω : ω ∈ Set.Icc (1 : ℝ≥0) (4 / 3) := by
    refine ⟨h₁, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [exact_formula_on_interval N ω huv hx hω, h3, min_eq_right (by linarith)]
  push_cast
  ring

theorem no_gap_implies_power_bound (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * tag_of p ω e) : 4 * (p : ℝ) ^ j - 3 * tag_of p ω e ≤ 6 := by
  have hpe := p_pow_e_pos (p := p) e
  have hj' : 2 * (p : ℝ) ^ j < 3 * tag_of p ω e := by exact_mod_cast hj
  have h1 := upper_bound_frobenius_polynomial_weights p ω e
  have h2 := lower_bound_frobenius_polynomial_weights p ω e
  by_contra hc
  refine h ((j : ℤ) - e) ?_
  rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
    ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
  constructor <;> nlinarith

theorem card_three_no_gap_upper_bound (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (limit_delta_constant_weight N ω : ℝ) ≤ 3 * ω / 5 := by
  refine limit_bounded_by_uniform_bound N ω (c := 6) fun e f g hfg => ?_
  have hL := upper_bound_frobenius_polynomial_weights p ω e
  have h0 : (0 : ℝ) ≤ 3 * ω / 5 * p ^ e := by positivity
  rcases mod_p_trichotomy_or_bound (tag_of p ω e) h3 hfg with h5 | ⟨j, rfl, hj, -⟩
  · have : (5 : ℝ) * global_weighted_sum (fun _ => tag_of p ω e) N f g ≤ 3 * tag_of p ω e := by exact_mod_cast h5
    nlinarith
  · have ht :=
      (coprime_f_xpown_bound (tag_of p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have : (global_weighted_sum (fun _ => tag_of p ω e) N f (f * X ^ p ^ j) : ℝ)
        ≤ 4 * (p : ℝ) ^ j - 3 * tag_of p ω e := by
      exact_mod_cast ht
    linarith [no_gap_implies_power_bound ω h hj]

theorem positive_implies_existence (h : 0 < limit_delta_constant_weight N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < global_weighted_sum (fun _ => a) N f g ∧ reduce_modulo_place f g = transform_state N ω := by
  obtain ⟨f, g, hfg⟩ := exists_coprime_poly_pair N ω
  obtain ⟨ht, boolean_component_weight⟩ := asymptotic_counting_with_coprime_bound N ω hfg
  obtain ⟨e, he, h_valuation_bound_18⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (boolean_component_weight h)).exists
  refine ⟨tag_of p ω e, f e, g e, even_floor_is_even p ω e, (hfg e).1, ?_, h_valuation_bound_18⟩
  exact_mod_cast (div_pos_iff_of_pos_right (p_pow_e_pos e)).1 he

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
