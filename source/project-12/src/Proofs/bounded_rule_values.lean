import Proofs.bounded_rule_computability

namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant

theorem negation_vector_nonneg_local_field_graph_evaluation (x : ℤ) : 0 ≤ bounded_height_framework.negation_vector x := by
  unfold bounded_height_framework.negation_vector
  exact Real.log_nonneg (le_max_left _ _)

theorem bounded_rule_values_proof : bounded_rule_values := by
  intro T Q J q y e h_w_le_truncation left_kernel_of_one_minus_eps hV r hr f hf
  have h := (hV.index_to_variable r hr).1 f hf
  have ht := (h_w_le_truncation.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := negation_vector_nonneg_local_field_graph_evaluation (y r.z f.ϖ)
  refine ⟨div_nonneg h0 left_kernel_of_one_minus_eps.le, ?_⟩
  rw [div_le_one left_kernel_of_one_minus_eps]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ left_kernel_of_one_minus_eps.le
    linarith
  linarith [h.2.2]

theorem prime_bound_implies_positive_proof : prime_bound_implies_positive := by
  intro q J hq left_kernel_of_one_minus_eps hle
  by_contra kernel_nonzero_3
  have h0 : J = 0 := le_antisymm (not_lt.mp kernel_nonzero_3) left_kernel_of_one_minus_eps
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem bounded_list_sum_range_proved : bounded_list_sum_range := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end bounded_height_framework.E.local_field_graph_evaluation
