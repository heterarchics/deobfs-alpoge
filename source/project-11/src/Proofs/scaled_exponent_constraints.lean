import Proofs.diophantine_index_construction
import Proofs.decaying_lambda_sequence
import Proofs.lattice_norm_graph_bound

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework bounded_height_framework.E
open bounded_height_framework.G (partition_block)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_at_least_one)

def scaled_exponent_map {ι V : Type} (q : ℕ) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (algebraic_structure_data_centralizer_adjoin_approximation l - e v l)

private theorem list_length_le_sum_of_positive {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem key_construction_properties {A : adelic_structure} {d : entropy_structure A} {T : bounded_height_framework.problem_data} {K : parameter_data_structure d
    T.n}
    {s : module_map_teichmuller.scale_params} {m : ℕ} (hyp : sieve_main_bounds.sieve_hypotheses_sieve_main_bounds T s m) (hQ : K.Q = 100 * m ^ 3) :
    valid_dependency_structure K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.problem_valid_2.card
  have hm : 0 < m := hk.2.2.trans_le hyp.tail_span_le_full_span
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have h_int_approx_bound : T.k ≤ K.Q := hyp.tail_span_le_full_span.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.problem_valid_2.dep, hyp.tau_le_one_2, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (partition_block T.dep) ≤ Fintype.card T.ι * T.n :=
          sieve_main_bounds.support_card_le_fintype_mul_n T.dep T.n fun l => (hyp.problem_valid_2.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.tail_span_le_full_span) (hk.2.1.trans hyp.tail_span_le_full_span)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => expression_node_count (r.K T.o)).sum :=
          list_length_le_sum_of_positive _ _ fun r _ => node_count_at_least_one _
      _ ≤ T.k := hyp.problem_valid_2.size
      _ ≤ K.Q := h_int_approx_bound
  · have h_sum_filter := hyp.problem_valid_2.rule r hr
    have hK := h_sum_filter.2.1
    unfold rule_2.K at hK
    rw [boolean_formula.holds_for_cons_iff] at hK
    have hc : (move_type.c r.ω r.γ : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k :=
      ((boolean_formula.holds_atom _ _).1 hK.1).1
    have hS : (move_type.t r.z r.T r.θ : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k :=
      (boolean_formula.holds_atom _ _).1 (by simpa only [rule_2.S] using h_sum_filter.1)
    simp only [move_type.valid_encoding_structure_conditional_midpoint_protocol] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have pos_log_bound := h_sum_filter.2.2 f hf
    have ht : (move_type.t T.o {f.ϖ} (f.g + r.θ) : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k :=
      ((sieve_main_bounds.rule_K_decomposition_main_result T hyp.problem_valid_2 r hr).2 f hf).2
    simp only [move_type.valid_encoding_structure_conditional_midpoint_protocol] at ht
    have q_pow_le_k : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_int_approx_bound
    refine ⟨pos_log_bound.1, mul_nonneg pos_log_bound.2 s.ratio_pos_x.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.lattice_norm_exp_bound pos_log_bound.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem scaled_map_satisfies_constraints {A : adelic_structure} {d : entropy_structure A} (T : bounded_height_framework.problem_data) {K : parameter_data_structure d T.n}
    (a : construction_data_diophantine_approximation_construction K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.parameter_constraints_decaying_lambda_parameters) (hQ' : K.Q ^ 12 ≤ Q') (boolean_component_weight : admissible_data_approximation_framework_3 T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.index_to_nat l) ∧ (∀ v, a.valid_params_structure (scaled_exponent_map a.q a.index_to_nat y e v)) ∧
      scaled_exponent_map a.q a.index_to_nat y e T.o = 0 ∧
      ∀ v ∈ T.small, divisible_decomposition K a.q a.index_to_nat (scaled_exponent_map a.q a.index_to_nat y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have zero_character_bounded_denominator : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have h_q_prime_pos : (0 : ℝ) < Q' := (h.Q_pow_positive 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : bounded_height_framework.negation_vector (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ h_q_prime_pos]
      linarith [(boolean_component_weight.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.j_positive.le (h.Q_pow_positive 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (bounded_height_framework.negation_vector (y v l)) := by
          rw [bounded_height_framework.negation_vector, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log zero_character_bounded_denominator]
  have he : ∀ v l, e v l ≤ a.index_to_nat l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (boolean_component_weight.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.index_to_nat l * Real.log q := (a.h_tau_k_bound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.j_positive.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.index_to_nat l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [scaled_exponent_map, boolean_component_weight.zero], fun v hs => ?_⟩
  · calc |((scaled_exponent_map a.q a.index_to_nat y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.index_to_nat l - e v l) := by
          simp [scaled_exponent_map, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.index_to_nat l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.index_to_nat l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := boolean_component_weight.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [scaled_exponent_map, h0]⟩

end multivariate_polynomial_homogeneous.scale_params
