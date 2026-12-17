import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity
import Proofs.matroid_norm_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_at_least_one)

theorem list_length_le_mapped_sum {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := list_length_le_mapped_sum f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem condition_c_equivalence : simple_implication_a := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_m_ne_zero_2 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_int_approx_bound : T.k ≤ K.Q := h.k.trans h_m_ne_zero_2
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (bounded_height_framework.G.partition_block T.dep) ≤ Fintype.card T.ι * T.n :=
          local_field_graph_evaluation.card_dep_le_k_sq T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => expression_node_count (r.K T.o)).sum :=
          list_length_le_mapped_sum _ _ fun r _ => node_count_at_least_one _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := h_int_approx_bound
  · have h_sum_filter := h.wf.rule r hr
    have hK := h_sum_filter.2.1
    unfold bounded_height_framework.rule_2.K at hK
    rw [boolean_formula.list_operation_preserves_predicate] at hK
    have hc : (bounded_height_framework.move_type.c r.ω r.γ : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k := ((boolean_formula.holds_atom _ _).1 hK.1).1
    have hS : (bounded_height_framework.move_type.t r.z r.T r.θ : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k := by
      have h1 := h_sum_filter.1
      unfold bounded_height_framework.rule_2.S at h1
      exact (boolean_formula.holds_atom _ _).1 h1
    simp only [bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have pos_log_bound := h_sum_filter.2.2 f hf
    have ht : (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ) : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k :=
      (local_field_graph_evaluation.rule_rank_bound_instance T h.wf r hr).2 f hf |>.2
    simp only [bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol] at ht
    have hN : 0 < s.N := s.ratio_pos_x
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_int_approx_bound
      linarith [hS.2.1, ht.2.2]
    refine ⟨pos_log_bound.1, mul_nonneg pos_log_bound.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N pos_log_bound.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
