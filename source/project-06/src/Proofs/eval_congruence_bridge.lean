import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.trivial_opaque_instance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_map_invariant)

namespace cubic_bound_implication

theorem eval_respects_pointwise_eq {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : boolean_formula α} (hx : x.holds_free_lattice_evaluation q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem prime_is_unit_in_witt_ring {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (kernel_nonzero : q ≠ p) :
    IsUnit ((q : ℕ) : witt_vector_over_Zp p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p q).1 h
  exact kernel_nonzero ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end cubic_bound_implication

open cubic_bound_implication in
theorem opaque_condition_g_theorem : long_implication_condition := by
  intro simple_implication simple_implication_b implication_hyp_b h_implication_chain_3 implication_chain_f_main_implication_chain_2 implication_chain_n chain_implication congruence
    liouville reduction triple_impl_cond A T K s m Q' hK hT h_identity_fixes_period hQ hQ' M hM ring_equiv_mul_div_identity
  have hN : K.parameter_constraints_scaled_element_existence := hK.num
  obtain ⟨h_approx_cond_2, hlen, hcard, -, decode_dyadic_level, rules_z, h_last_obtain, h_remaining_6⟩ := simple_implication T K s m hT hQ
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
  have m_q_transpose_inv : local_height_weight M ≤ K.Q * K.J :=
    ring_equiv_mul_div_identity.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_m_ne_zero_2) hN.j_positive.le)
  obtain ⟨a, haM, intro_2⟩ := h_implication_chain_3 K T.dep T.τ hK h_approx_cond_2 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM m_q_transpose_inv
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := simple_implication_b T a Q' M decode_dyadic_level y e hK hQ' rules_z hcard hy
  obtain ⟨V⟩ := implication_chain_f_main_implication_chain_2 a hK h_approx_cond_2
  have group_action_jet_smoothness : ∀ r ∈ T.rules, r.z ∈ decode_dyadic_level ∧ a.approximation_property_auxiliary_submodule_constructions r.ω := fun r hr =>
    ⟨h_last_obtain r hr, intro_2 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := triple_impl_cond T a V s m Q' M m₀ decode_dyadic_level y e c hN hT h_identity_fixes_period hQ hM haM hy group_action_jet_smoothness hc
    (implication_chain_n a hN h_approx_cond_2 V) (chain_implication a hN h_approx_cond_2 V) (congruence a hN h_approx_cond_2 V) (liouville a hN h_approx_cond_2 V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := bounded_height_framework.E.ultrafilter_data.trivial_opaque_structure_instance.feasible_set_def T s m hT
  let g : E.local_field_graph_evaluation.tale_point_data T → G.step_data_transference_main T.dep (T.ι → K.C → ℤ) :=
    G.step_data_transference_main.map fun v : E.local_field_graph_evaluation.tree_truncation_data T => c v.1
  have h_theta_param : ∀ x ∈ (E.local_field_graph_evaluation.feasible_set_def T s).map (fun x => x.map g), x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact boolean_formula.holds_free_lattice_evaluation.bind_2 (q := fun i => a.valid_encoding_structure_conditional_midpoint_protocol (g i)) (fun i hi => (boolean_formula.holds_atom _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_upper_bound_height_bounds_and_monotonicity : (((E.local_field_graph_evaluation.feasible_set_def T s).map fun x => x.map g).map expression_node_count).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (expression_node_count ∘ fun x : boolean_formula (E.local_field_graph_evaluation.tale_point_data T) => x.map g) = expression_node_count :=
      funext fun x => node_count_map_invariant g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_meromorphic_entries, h_pow_bound_3, eq_inv_right, p_eq_maximal_ideal, E', h_k_exists, h_main_bound_3⟩ :=
    reduction a hN h_approx_cond_2 V ((E.local_field_graph_evaluation.feasible_set_def T s).map fun x => x.map g) M h_theta_param log_height_upper_bound_height_bounds_and_monotonicity hM m_q_transpose_inv m₀ hc.ne.1
      hc.ne.2
  have q_le_u : IsUnit (((a.q : ℕ) : ℕ) : witt_vector_over_Zp P.1) :=
    prime_is_unit_in_witt_ring a.q.2 fun h => h_pow_bound_3 (Subtype.ext h.symm)
  obtain ⟨w, h_aeval_eq_map, complex_sign_to_zmod2⟩ :=
    implication_hyp_b K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : witt_vector_over_Zp P.1) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l) h_meromorphic_entries h_k_exists fun l =>
      p_eq_maximal_ideal.mul (q_le_u.pow _)
  have hσ := hN.sig_bounded_by_lam_parameter_bounds_inequalities
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.project_x P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, almost_commutes_with_matrix T.dep × K.C, inferInstance, inferInstance, E', w, fun h => h_pow_bound_3 (Subtype.ext h), eq_inv_right,
    ?_, h_k_exists, h_aeval_eq_map, ?_, ?_, ?_⟩
  · rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.sig_squared_equals_kappa]
    exact K.S.cont P h_meromorphic_entries
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_m_ne_zero_2
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.hundred_q_pow_i_le_q_pow_j (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.group_order_times_T_power_bound
    linarith [hσ.1, hN.q_positive]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.lam_pos_parameter_bounds_inequalities]) 3
      _ ≤ _ := (hN.shift_join P h_meromorphic_entries).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ decode_dyadic_level, ∀ l, P.2 m₀ * ((a.q : ℕ) : witt_vector_over_Zp P.1) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v boolean_component_weight l
      rw [hc.val v boolean_component_weight l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_one_le_gr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_one_le_pow_11 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.q_pow_pos 4) (by positivity), h_one_le_gr]
      have bounded_rational_projection_from_linear_map : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [bounded_rational_projection_from_linear_map]
      nlinarith [mul_le_mul_of_nonneg_left h_one_le_pow_11 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := h_main_bound_3 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [node_count_map_invariant] at h1
    have h2 : (x.map g).eval (fun i => construct_submodule_family K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.step_data_transference_main.map fun v : E.local_field_graph_evaluation.tree_truncation_data T => y' v.1)).eval
          (step_map_x (K.S.ξ P.1) E' w K.sig) := by
      rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant]
      exact eval_respects_pointwise_eq (h_remaining_6 x hx) fun i hi => (complex_sign_to_zmod2 (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
