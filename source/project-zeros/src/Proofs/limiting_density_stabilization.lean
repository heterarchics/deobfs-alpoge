module

public import Proofs.coprime_pair_weighted_sum
import Proofs.partial_fraction_scaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
section Real
variable {p : ℕ} [Fact p.Prime]
theorem exists_limit_and_stabilization (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, optimal_coprime_pair (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (global_weighted_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, reduce_modulo_place (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := resultant_weighted_sum_bounds.scaled_approx_sequence_converges ω N
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint (ZMod p) → OnePoint (ZMod p), 0 < δ → ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, optimal_coprime_pair (wt p ω e) N (f e) (g e)) → ∀ᶠ e in atTop, reduce_modulo_place (f e) (g e) = φ := by
    by_cases h0 : 0 < δ
    · exact (resultant_weighted_sum_bounds.positive_limit_implies_eventual_resultant_const ω hδ (NNReal.coe_pos.2 h0)).imp fun _ h _ => h
    · exact ⟨id, fun h => absurd h h0⟩
  exact ⟨δ, φ, fun f g hb => ⟨hδ.congr fun e => by rw [resultant_weighted_sum_bounds.weight_equals_global_weight (hb e)], (hφ · f g hb)⟩⟩
def limiting_density (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (exists_limit_and_stabilization N ω).choose
def stabilization_map_probabilistic_independence_bounds_3 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exists_limit_and_stabilization N ω).choose_spec.choose
abbrev limit_delta_constant_weight (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := limiting_density N fun _ => ω
abbrev transform_state (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  stabilization_map_probabilistic_independence_bounds_3 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_weighted_ratio_and_equality (f g : ℕ → (ZMod p)[X]) (h : ∀ e, optimal_coprime_pair (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (global_weighted_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limiting_density N ω)) ∧
      (0 < limiting_density N ω → ∀ᶠ e in atTop, reduce_modulo_place (f e) (g e) = stabilization_map_probabilistic_independence_bounds_3 N ω) :=
  (exists_limit_and_stabilization N ω).choose_spec.choose_spec f g h
private theorem density_tendsto :
    Tendsto (fun e => (resultant_weighted_sum_bounds.sup_resultant_value (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (limiting_density N ω)) := by
  obtain ⟨F, G, hb⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  exact (tendsto_weighted_ratio_and_equality N ω F G hb).1.congr fun e => by rw [resultant_weighted_sum_bounds.weight_equals_global_weight (hb e)]
theorem coprime_density_and_stabilization {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (global_weighted_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (limiting_density N ω : ℝ) = δ ∧ stabilization_map_probabilistic_independence_bounds_3 N ω = reduce_modulo_place f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < global_weighted_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he => by
      exact_mod_cast (div_pos_iff_of_pos_right (resultant_weighted_sum_bounds.prime_pow_nonneg e)).1 he
  have hd : (limiting_density N ω : ℝ) = δ := by
    refine tendsto_nhds_unique (density_tendsto N ω) (hl.congr' (hpos.mono fun e he => ?_))
    dsimp only
    rw [resultant_weighted_sum_bounds.weight_equals_global_weight (resultant_weighted_sum_bounds.positive_implies_condition (resultant_weighted_sum_bounds.wt_is_even ω e) (hc e) he)]
  obtain ⟨F, G, hb⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  have hφ := (tendsto_weighted_ratio_and_equality N ω F G hb).2 (by rw [← NNReal.coe_pos, hd]; exact hδ)
  obtain ⟨e, he, hp⟩ := (hφ.and hpos).exists
  refine ⟨hd, ?_⟩
  rw [← he, resultant_weighted_sum_bounds.coprime_pair_height_equality_positive_weight (resultant_weighted_sum_bounds.wt_is_even ω e) (hb e) (hc e) hp,
    resultant_weighted_sum_bounds.expand_invariant]
private theorem sum_abs_diff_over_pow (a a' : OnePoint (ZMod p) → ℕ) (e : ℕ) :
    ∑ v ∈ N, |(a v : ℝ) / p ^ e - (a' v : ℝ) / p ^ e| =
      ((∑ v ∈ N, |(a v : ℤ) - a' v| : ℤ) : ℝ) / p ^ e := by
  push_cast
  simp_rw [Finset.sum_div, ← sub_div, abs_div, abs_of_pos (resultant_weighted_sum_bounds.prime_pow_nonneg e)]
theorem density_lipschitz : |(limiting_density N ω : ℝ) - limiting_density N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine le_of_tendsto_of_tendsto' ((density_tendsto N ω).sub (density_tendsto N ω')).abs
    (resultant_weighted_sum_bounds.wt_two_weight_sum_tendsto ω ω') fun e => ?_
  simpa only [add_zero] using
    resultant_weighted_sum_bounds.scaled_difference_bound_resultant_weighted_sum_bounds_2 (N := N) (resultant_weighted_sum_bounds.wt_is_even ω' e) (resultant_weighted_sum_bounds.wt_is_even ω e) e 0
theorem density_separation (h : stabilization_map_probabilistic_independence_bounds_3 N ω ≠ stabilization_map_probabilistic_independence_bounds_3 N ω') :
    min (limiting_density N ω) (limiting_density N ω') = 0 ∨
      (limiting_density N ω : ℝ) + limiting_density N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  obtain ⟨F', G', hb'⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω' N
  have ev := ((tendsto_weighted_ratio_and_equality N ω F G hb).2 h1).and ((tendsto_weighted_ratio_and_equality N ω' F' G' hb').2 h2)
  refine le_of_tendsto_of_tendsto ((density_tendsto N ω).add (density_tendsto N ω'))
    (resultant_weighted_sum_bounds.wt_two_weight_sum_tendsto ω ω') (ev.mono fun e ⟨e1, e2⟩ => ?_)
  have h3 := (resultant_weighted_sum_bounds.coprime_pair_height_or_weight_inequality (resultant_weighted_sum_bounds.wt_is_even ω' e) (hb' e) (hb e).1).resolve_left
    (by rw [e1, e2]; exact h.symm)
  have h4 := (abs_le.1 (lipschitz_in_exponent (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  dsimp only
  rw [sum_abs_diff_over_pow, resultant_weighted_sum_bounds.weight_equals_global_weight (hb e), resultant_weighted_sum_bounds.weight_equals_global_weight (hb' e), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (resultant_weighted_sum_bounds.prime_pow_nonneg e).le
  exact_mod_cast (by linarith : global_weighted_sum (wt p ω e) N (F e) (G e) +
    global_weighted_sum (wt p ω' e) N (F' e) (G' e) ≤ ∑ v ∈ N, |(wt p ω e v : ℤ) - wt p ω' e v|)
theorem density_upper_bound_probabilistic_independence_bounds : limiting_density N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (density_tendsto N ω)
    (tendsto_finsetSum N fun v _ => resultant_weighted_sum_bounds.wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω v) fun e => ?_
  rw [resultant_weighted_sum_bounds.weight_equals_global_weight (hb e), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (resultant_weighted_sum_bounds.prime_pow_nonneg e).le
  exact_mod_cast resultant_weighted_sum_bounds.pairwise_weight_upper_bound (wt p ω e) N (F e) (G e)
theorem density_scaling : limiting_density N (fun v => p * ω v) = p * limiting_density N ω ∧
    (0 < limiting_density N ω → stabilization_map_probabilistic_independence_bounds_3 N (fun v => p * ω v) = stabilization_map_probabilistic_independence_bounds_3 N ω) := by
  have h1 : (limiting_density N (fun v => p * ω v) : ℝ) = p * limiting_density N ω := by
    refine tendsto_nhds_unique (density_tendsto N _)
      ((((density_tendsto N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_)
    simp only [Function.comp_apply, resultant_weighted_sum_bounds.wt_scale_shift, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  refine ⟨by exact_mod_cast h1, fun h0 => ?_⟩
  obtain ⟨F, G, hb⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  have hb1 : ∀ e, optimal_coprime_pair (wt p (fun v => p * ω v) e) N (F (e + 1)) (G (e + 1)) := fun e => by
    rw [resultant_weighted_sum_bounds.wt_scale_shift]; exact hb (e + 1)
  have hpos : 0 < limiting_density N (fun v => p * ω v) := by
    rw [← NNReal.coe_pos, h1]
    exact mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (NNReal.coe_pos.2 h0)
  obtain ⟨e, he1, e2_intertwining⟩ := (((tendsto_weighted_ratio_and_equality N _ (F <| · + 1) (G <| · + 1) hb1).2 hpos).and
    ((tendsto_add_atTop_nat 1).eventually ((tendsto_weighted_ratio_and_equality N ω F G hb).2 h0))).exists
  exact he1.symm.trans e2_intertwining
end Real
end entropy_decomposition_determinant.probabilistic_independence_bounds
