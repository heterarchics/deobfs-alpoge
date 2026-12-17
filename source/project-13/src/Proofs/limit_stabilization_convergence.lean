module

public import Proofs.coprime_polynomial_invariants
import Proofs.weighted_sum_expansion

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section Real
variable {p : ℕ} [Fact p.Prime]
theorem existence_limit_and_stabilization (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, optimal_coprime_pair (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (global_weighted_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, reduce_modulo_place (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := resultant_weighted_sum_bounds.wt_normalized_has_limit ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, optimal_coprime_pair (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (global_weighted_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [resultant_weighted_sum_bounds.sup_resultant_attained (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := resultant_weighted_sum_bounds.wt_resultant_limit_exists ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def limit_delta (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (existence_limit_and_stabilization N ω).choose
def stabilization_map_probabilistic_independence_bounds_2 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (existence_limit_and_stabilization N ω).choose_spec.choose
abbrev limit_delta_constant_weight (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := limit_delta N fun _ => ω
abbrev swap_pair_weight (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := stabilization_map_probabilistic_independence_bounds_2 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_weighted_ratio_and_equality (f g : ℕ → (ZMod p)[X]) (h : ∀ e, optimal_coprime_pair (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (global_weighted_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limit_delta N ω)) ∧
      (0 < limit_delta N ω → ∀ᶠ e in atTop, reduce_modulo_place (f e) (g e) = stabilization_map_probabilistic_independence_bounds_2 N ω) :=
  (existence_limit_and_stabilization N ω).choose_spec.choose_spec f g h
private theorem private_tendsto_normalized_weight : Tendsto (fun e => (resultant_weighted_sum_bounds.sup_resultant_value (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (limit_delta N ω)) := by
  obtain ⟨F, G, h⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  exact (tendsto_weighted_ratio_and_equality N ω F G h).1.congr fun e => by rw [resultant_weighted_sum_bounds.sup_resultant_attained (h e)]
theorem limit_determines_weight {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (global_weighted_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (limit_delta N ω : ℝ) = δ ∧ stabilization_map_probabilistic_independence_bounds_2 N ω = reduce_modulo_place f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < global_weighted_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (resultant_weighted_sum_bounds.q_pow_pos e)).1 he
  have h_delta_prime_bound : (limit_delta N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (private_tendsto_normalized_weight N ω) hl ?_
    filter_upwards [hp] with e he
    rw [resultant_weighted_sum_bounds.sup_resultant_attained (resultant_weighted_sum_bounds.positive_resultant_implies_condition (resultant_weighted_sum_bounds.wt_is_even ω e) (hc e) he)]
  refine ⟨h_delta_prime_bound, ?_⟩
  obtain ⟨F, G, hFG⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  have h0 : 0 < limit_delta N ω := NNReal.coe_pos.1 (h_delta_prime_bound ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((tendsto_weighted_ratio_and_equality N ω F G hFG).2 h0).and hp).exists
  rw [← h1, resultant_weighted_sum_bounds.resultant_equality_under_positive_condition (resultant_weighted_sum_bounds.wt_is_even ω e) (hFG e) (hc e) h2, resultant_weighted_sum_bounds.reduce_modulo_place_expand_invariant]
theorem limit_lipschitz_bound_probabilistic_independence_bounds : |(limit_delta N ω : ℝ) - limit_delta N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((private_tendsto_normalized_weight N ω).sub (private_tendsto_normalized_weight N ω')).abs (resultant_weighted_sum_bounds.wt_two_weight_abs_sum_convergence ω ω')
    fun e => resultant_weighted_sum_bounds.approx_bound_resultant_weighted_sum_bounds (resultant_weighted_sum_bounds.wt_is_even ω' e) (resultant_weighted_sum_bounds.wt_is_even ω e) e 0
theorem distinct_weights_separation (h : stabilization_map_probabilistic_independence_bounds_2 N ω ≠ stabilization_map_probabilistic_independence_bounds_2 N ω') :
    min (limit_delta N ω) (limit_delta N ω') = 0 ∨ (limit_delta N ω : ℝ) + limit_delta N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  obtain ⟨F', G', fg_instance⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω' N
  obtain ⟨t, hφ⟩ := tendsto_weighted_ratio_and_equality N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_weighted_ratio_and_equality N ω' F' G' fg_instance
  refine le_of_tendsto_of_tendsto (t.add t') (resultant_weighted_sum_bounds.wt_two_weight_abs_sum_convergence ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he coroot_commutes_with_other_e
  have hle := (resultant_weighted_sum_bounds.resultant_equality_or_sign_bound (resultant_weighted_sum_bounds.wt_is_even ω' e) (fg_instance e) (hFG e).1).resolve_left
    fun boolean_component_weight => h (he.symm.trans (boolean_component_weight.symm.trans coroot_commutes_with_other_e))
  have hle' : (global_weighted_sum (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(global_weighted_sum (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (resultant_weighted_sum_bounds.q_pow_pos e).le
  have hlip := resultant_weighted_sum_bounds.expand_approx_bound (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem limit_sum_bound : limit_delta N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (tendsto_weighted_ratio_and_equality N ω F G hFG).1 fun e => ?_
  have h : (global_weighted_sum (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast resultant_weighted_sum_bounds.resultant_upper_bound_by_exponent_sum (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (resultant_weighted_sum_bounds.q_pow_pos e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => resultant_weighted_sum_bounds.wt_le_card_weight_encoding_bounds ω e v
theorem scaling_weight_by_p : limit_delta N (fun v => p * ω v) = p * limit_delta N ω ∧
    (0 < limit_delta N ω → stabilization_map_probabilistic_independence_bounds_2 N (fun v => p * ω v) = stabilization_map_probabilistic_independence_bounds_2 N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  obtain ⟨t, hφ⟩ := tendsto_weighted_ratio_and_equality N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_weighted_ratio_and_equality N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => resultant_weighted_sum_bounds.wt_scaled_weight_shift ω e ▸ hFG (e + 1)
  have hδ : limit_delta N (fun v => p * ω v) = p * limit_delta N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [resultant_weighted_sum_bounds.wt_scaled_weight_shift, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end entropy_decomposition_determinant.probabilistic_independence_bounds
