import Proofs.prime_interval_power_bound
import Proofs.weighted_comb_inequality

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_data_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

theorem main_result_31 : sieve_separation_bound := by
  intro n σ _ _ α γ kernel_nonzero a ha k p _ _ W η Λ 𝒥 l hK hη eta_bound hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, top_val_eq, parts⟩ := row_ops_weighted_comb.balanced_decomposition_existence kernel_nonzero ha
  have dep : ∀ (l : Λ) m, tag_of (fun j => row_ops_weighted_comb.lift_to_QD η Λ a (α, l, j)) (m + 1) ≤
      tag_of (fun j => row_ops_weighted_comb.lift_to_QD η Λ a (γ, l, j)) m := fun l m => by
    rw [row_ops_weighted_comb.weighted_eval_l2_norm_factorization, row_ops_weighted_comb.weighted_eval_l2_norm_factorization]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, pairing_map 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (row_ops_weighted_comb.span_single E α γ (reduce_mod_p_measure_minkowski_constructions (N v))) (row_ops_weighted_comb.lift_to_QD η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := row_ops_weighted_comb.decompose_mod_pn_via_val (N v)
    simpa only [one_mul, row_ops_weighted_comb.eq_comb_weighted_eval] using row_ops_weighted_comb.comb_invariant_row_op_equals_single_update hE kernel_nonzero 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := row_ops_weighted_comb.gen_sub_iterate hs
  simp only [label]
  rw [row_ops_weighted_comb.eq_comb_weighted_eval, row_ops_weighted_comb.eq_comb_weighted_eval, row_ops_weighted_comb.comb_invariant_row_op_equals_single_update hE kernel_nonzero 𝒥 hβ hχ dep,
      row_ops_weighted_comb.norm_squared_of_comb_equals_diagonal_bilinear 𝒥 hE, top_val_eq,
    row_ops_weighted_comb.weighted_mean_commutes_with_injective_reindexing hN fun t => 𝒥.comb (row_ops_weighted_comb.span_single E α γ t) (row_ops_weighted_comb.lift_to_QD η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := row_ops_weighted_comb.main_inequality_bound_row_ops_weighted_comb 𝒥 hE kernel_nonzero hK hη eta_bound hl (b := row_ops_weighted_comb.lift_to_QD η Λ b)
    (fun l m => by simp only [row_ops_weighted_comb.distance_p1X_2L, row_ops_weighted_comb.weighted_eval_l2_norm_factorization, hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (row_ops_weighted_comb.norm_of_weighted_mean_bounded_by_sum (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    row_ops_weighted_comb.comb_energy_bound 𝒥 (row_ops_weighted_comb.single_row_update_preserves_independence hE kernel_nonzero t) hη eta_bound hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (row_ops_weighted_comb.nonneg_on_zero_three hη eta_bound)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := row_ops_weighted_comb.rational_sqrt_t_bound (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (row_ops_weighted_comb.card_L_nonneg hη eta_bound hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end bounded_height_framework.E.sieve_data_bundle
