import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_map_invariant)

theorem exp_bound_from {M : ℤ} {c : ℝ} (h : bounded_height_framework.iterate_F_R M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (bounded_height_framework.iterate_F_R M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h

theorem zmod_cong_pow_mul {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]

theorem opaque_condition_g_theorem : long_implication_condition := by
  intro trivial_opaque_structure_instance simple_implication simple_implication_b_2 implication_hyp_b h_implication_chain_3 implication_chain_f_main_implication_chain_2_2 implication_chain_n chain_implication congruence
    liouville reduction triple_impl_cond
  intro A d T K s m Q' hK hT hQ hQ'
  have hN : K.parameter_constraints_scaled_element_existence := hK.num
  obtain ⟨h_approx_cond_2, hlen, -⟩ := simple_implication T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.nilpotent_part_in_domain
      rw [h0] at h
      norm_num at h
    · exact h0
  have h_m_ne_zero_2 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM ring_equiv_mul_div_identity
  have norm_sum_eq_m : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (exp_bound_from ring_equiv_mul_div_identity).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_m_ne_zero_2) hN.j_positive.le))
  obtain ⟨a, haM, intro_4⟩ := h_implication_chain_3 K T.dep T.τ hK h_approx_cond_2 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM norm_sum_eq_m
  refine ⟨a.q, a.q.2, haM, (hN.shift_join a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := simple_implication_b_2 T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := implication_chain_f_main_implication_chain_2_2 a hK h_approx_cond_2
  have group_action_jet_smoothness : ∀ r ∈ T.rules, a.good_weight_condition r.ω := fun r hr =>
    intro_4 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := triple_impl_cond T a V s m Q' y e hN hT hQ hQ' hy group_action_jet_smoothness (implication_chain_n a hN h_approx_cond_2 V)
    (chain_implication a hN h_approx_cond_2 V) (congruence a hK h_approx_cond_2 V) (liouville a hN h_approx_cond_2 V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := trivial_opaque_structure_instance.feasible_set_def T s m hT
  let g : local_field_graph_evaluation.cone_small_valuation T → G.step_data_transference_main T.dep (T.ι → ℤ) :=
    G.step_data_transference_main.map fun v : local_field_graph_evaluation.valuation_ring_structure T => scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v.1
  have h_theta_param : ∀ x ∈ (local_field_graph_evaluation.feasible_set_def T s).map (fun x => x.map g), x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact boolean_formula.holds_free_lattice_evaluation.bind_2 (q := fun i => a.valid_encoding_structure_conditional_midpoint_protocol (g i)) (fun i hi => (boolean_formula.holds_atom _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_upper_bound_height_bounds_and_monotonicity : (((local_field_graph_evaluation.feasible_set_def T s).map fun x => x.map g).map expression_node_count).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (expression_node_count ∘ fun x : boolean_formula (local_field_graph_evaluation.cone_small_valuation T) => x.map g) = expression_node_count := funext fun x => node_count_map_invariant g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_meromorphic_entries, h_pow_bound_2, eq_inv_right, E', h_k_exists_2, h_main_bound⟩ :=
    reduction a hN h_approx_cond_2 V ((local_field_graph_evaluation.feasible_set_def T s).map fun x => x.map g) M h_theta_param log_height_upper_bound_height_bounds_and_monotonicity hM norm_sum_eq_m
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => h_pow_bound_2 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sig_bounded_by_lam_parameter_bound_inequalities
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E',
    ?_, ?_, (implication_hyp_b ((P : ℕ) ^ T.n) a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E' hunit).1 h_k_exists_2, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact h_pow_bound_2 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact eq_inv_right h
  · rw [hN.sig_squared_eq_kappa_prime]
    exact K.S.exact P h_meromorphic_entries
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_m_ne_zero_2
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.hundred_q_pow_i_le_q_pow_j (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.group_order_times_T_power_bound
    linarith [hσ.1, hN.Q_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.sieve_lambda_positive]) 3
      _ ≤ _ := (hN.shift_join P h_meromorphic_entries).1
  · intro y' hy'
    have hfr : ∀ v, G.derivation_wronskian_property_transfer T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E') =
        modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation (scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v) E' := fun v =>
      (implication_hyp_b ((P : ℕ) ^ T.n) a.q a.algebraic_structure_data_centralizer_adjoin_approximation (scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v) E' hunit).2 _ fun l =>
        zmod_cong_pow_mul (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_one_le_gr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_one_le_pow_6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.q_pow_pos 4) (by positivity), h_one_le_gr]
      have bounded_rational_projection_with_lifting_main_implication_chains : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [bounded_rational_projection_with_lifting_main_implication_chains]
      nlinarith [mul_le_mul_of_nonneg_left h_one_le_pow_6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := h_main_bound _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [node_count_map_invariant] at h1
    have h2 : (x.map g).eval (fun i => a.multidegree_induction i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.step_data_transference_main.map fun v : local_field_graph_evaluation.valuation_ring_structure T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.step_construction (K.S.ζ' P) (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E') K.sig) := by
      rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant]
      congr 1
      funext i
      show (K.S.ζ' P (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation (scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.derivation_wronskian_property_transfer T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
