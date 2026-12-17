import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem list_sum_pointwise_bound {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem list_sum_scalar_factor {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem main_bound_chain_three : main_bound_chain_3 := by
  intro hPl h_kernel_bound_3 local_smoothness h_eval_property hWs hUp hML h_extra_8 implies_sum_bounds term_lksdla
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, h_field_le, -, -, hlen, -⟩ := implies_sum_bounds T hH.wf T.k le_rfl r hr
  have hN := s.ratio_pos_x
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.nilpotent_part_in_domain
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h_mul_le_mul_5 : 1 ≤ m := by exact_mod_cast hm1
  have final_assembly_result := hH.k
  have h_holds_free_lattice : (up T s true r.S).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T (some r.z) a) :=
    h_eval_property T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have h_holds_free_eval : (up T s false (r.K T.o)).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T none a) :=
    local_smoothness T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have h_node_count_bound_3 : expression_node_count (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [bounded_height_framework.rule_2.S, expression_node_count] using hWs T s m hH true r.S
  have h_node_count_bound : expression_node_count (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : expression_node_count (r.K T.o) ≤ m := h_field_le.trans final_assembly_result
    calc expression_node_count (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * expression_node_count (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h_pow_le_10 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h_mul_le_mul_5 (by norm_num)
  have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count (up T s true r.S) + expression_node_count (up T s false (r.K T.o)) ≤ w := by omega
  have h_k_g_snd : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.ultrafilter_limit_structure_reduction_valuation_roth.M T.dep s : boolean_formula (cone_small_valuation T)).eval L.val ⊓ L.val (G.ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ)) ⊔
        (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound T.dep s : boolean_formula (cone_small_valuation T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (term_lksdla T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.scaled_chain_ratio_function r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.conjugate_bound_inequality r hr _ _ (h_holds_free_lattice.mono fun _ h => h.1) (h_holds_free_eval.mono fun _ h => h.1) (h_holds_free_lattice.mono fun _ h => h.2)
      (h_holds_free_eval.mono fun _ h => h.2) log_height_upper_bound_height_bounds_and_monotonicity
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) h_k_g_snd
  have hTS : -((3 * (expression_node_count (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    h_kernel_bound_3 T s m dp w ε L (some r.z) _ h_holds_free_lattice (by omega)
  have hTK : -((3 * (expression_node_count (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    h_kernel_bound_3 T s m dp w ε L none _ h_holds_free_eval (by omega)
  have node_count_bound : (expression_node_count (up T s true r.S) : ℝ) + expression_node_count (up T s false (r.K T.o)) ≤ w := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity
  have eventually_near_zero_3 : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right node_count_bound hε
    nlinarith
  have h_chain_ratio_sum : (r.pl.map fun f => L.scaled_chain_ratio_function r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P) +
        valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := list_sum_pointwise_bound r.pl (fun f => L.scaled_chain_ratio_function r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P) +
        valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [list_sum_scalar_factor] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact list_sum_scalar_factor _ _ _
  rw [hC] at hl
  have path_length_bound : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans final_assembly_result
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h_length_bound : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right path_length_bound hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have log_height_division_bound : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, log_height_division_bound]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end bounded_height_framework.E.local_field_graph_evaluation
