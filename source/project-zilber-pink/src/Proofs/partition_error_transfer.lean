import Proofs.cocycle_insert_decomposition

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E

theorem approximate_partition_error_bound (h_destructure : relation_under_swap_with_shift) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → integer_valued_function) (z : σ → ℝ) (π ε : ℝ) (hs : good_element_structure_valuation_integral_closure_convergence top bot) (one_point_weighted_sum_probabilistic_independence_bounds : realizes_L Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    realizes_L (primrec_fst_of_tuple (flow_update top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      realizes_L (primrec_fst_of_tuple (flow_update top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [trivial_cocycle_action_is_identity top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact one_point_weighted_sum_probabilistic_independence_bounds
    · intro b s hb ih
      rw [cocycle_insert_decomposition top bot hs c Z hb, Finset.sum_insert hb]
      have h := h_destructure _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [univ_indicator_equals_function, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem opaque_proposition_transfer : prop_a_implies_transfer_map_top_bot := by
  intro trivial_opaque_structure_instance A d n K hK σ _ _ B _ top bot c Z z hs hcard one_point_weighted_sum_probabilistic_independence_bounds h_j_bound_2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_destructure, h_eval_property⟩ := trivial_opaque_structure_instance.var
  have he : 0 < Real.exp (-K.growth_rate_param) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.growth_rate_param) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.growth_rate_param) * Real.exp (-K.growth_rate_param - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.growth_rate_param - z (top β)) = Real.exp (-K.growth_rate_param) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.growth_rate_param) * Real.exp (-K.growth_rate_param - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.growth_rate_param - z (top β))) := by gcongr; exact h_j_bound_2 β
      _ = 2 * Real.exp (-K.growth_rate_param) := by rw [e2]
  obtain ⟨g, hg⟩ := h_eval_property Z _ z 0 _ one_point_weighted_sum_probabilistic_independence_bounds (approximate_partition_error_bound h_destructure top bot c Z z 0 _ hs one_point_weighted_sum_probabilistic_independence_bounds hc)
  refine ⟨g, ?_⟩
  unfold bounded_prime_predicate at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have lam_ge_hundred : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.hundred_q_pow_i_le_q_pow_j (by norm_num)
  rw [pow_one] at lam_ge_hundred
  have hp := hK.normalized_squared_norm.2.1
  have hQ := hK.q_positive
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.growth_rate_param)) ≤ K.Q * (2 * Real.exp (-K.growth_rate_param)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right lam_ge_hundred he.le]

end bounded_height_framework.E.sieve_parameter_context
