import Proofs.double_exponential_tower_predicates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open bounded_height_framework.G (partition_block dimension_parameters)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_map_invariant)

open local_field_graph_evaluation in
def good_condition_def_power_of_two_bounds (T : problem_data) (s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth) (m Q : ℕ) (J : ℝ) (𝒲 : List (boolean_formula (cone_small_valuation T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → bounded_height_framework.iterate_F_R M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, bounded_height_framework.E.admissible_data_approximation_framework_2 T Q J q y e →
    ∃ L : local_field_structure T s m (fun v l => bounded_height_framework.iterate_F_R (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
          (E : G.dimension_parameters T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) ∧
          probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, bounded_height_framework.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.condition_modular_approximation T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : adelic_structure} {d : entropy_structure A} {T : problem_data} {s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth} {m Q' : ℕ} {𝒲 : List (boolean_formula (local_field_graph_evaluation.cone_small_valuation T))}

theorem good_condition_from_kernel (K : growth_data_sorting_network_permutation_bounds d T.n) (hK : K.Std) (hT : local_field_graph_evaluation.valid_induction_hypothesis T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.holds_free_lattice_evaluation (local_field_graph_evaluation.cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m)) (hsum : (𝒲.map expression_node_count).sum ≤ 35 * m ^ 3) :
    good_condition_def_power_of_two_bounds T s m Q' K.J 𝒲 := by
  have key_implies_structure_holds : key_implies_structure := seq_elem.key_implies_structure_holds trivial_opaque_structure_instance
  have prop_d_main_chain : extended_key_implies_structure := seq_elem.prop_d_main_chain trivial_opaque_structure_instance key_implies_structure_holds
  have prop_a_implies_approximation : existence_of_approximation_with_transfer := seq_elem.prop_a_implies_approximation trivial_opaque_structure_instance
  have prop_i_approx_dist : approximation_distance_bounds := seq_elem.prop_i_approx_dist trivial_opaque_structure_instance key_implies_structure_holds
  have prop_a_transfer_map : existence_of_transfer_map_for_top_bot := seq_elem.prop_a_transfer_map trivial_opaque_structure_instance
  have prop_a_implies_approximation_invariance_2 : approximation_invariance_under_transform := seq_elem.prop_a_implies_approximation_invariance_2 trivial_opaque_structure_instance
  have implies_approximation : approximation_invariance_under_family_transform := seq_elem.implies_approximation trivial_opaque_structure_instance prop_a_implies_approximation_invariance_2
  have prop_j_implies_local_approx : local_approximation_properties := seq_elem.prop_j_implies_local_approx trivial_opaque_structure_instance
  have prop_implies_approx_bound : standard_approximation_step_bound := seq_elem.prop_implies_approx_bound trivial_opaque_structure_instance prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have upperBound : tower_evaluation_approximation_condition := seq_elem.upperBound trivial_opaque_structure_instance
  have two_t_t2_pow_t : subvariety_intersection_bound := seq_elem.two_t_t2_pow_t trivial_opaque_structure_instance
  have filtration_from_base : dependency_implies_structure := seq_elem.filtration_from_base trivial_opaque_structure_instance
  have weight_compat_step : log_polynomial_estimate := seq_elem.weight_compat_step trivial_opaque_structure_instance filtration_from_base
  have weight_bound_from_filtration : implies_weight_bound_properties_main_implication_chain_2 := seq_elem.weight_bound_from_filtration trivial_opaque_structure_instance filtration_from_base
  have existence_from_bounds : main_existence_of_approximation_main_implication_chain_2 := seq_elem.existence_from_bounds trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration
  have nonempty_filtration : implies_nonempty_filtration_data_main_implication_chain_2 := seq_elem.nonempty_filtration trivial_opaque_structure_instance filtration_from_base prop_d_main_chain
  have opaque_main_result_4 : degree_approximation_bounds := seq_elem.opaque_main_result_4 trivial_opaque_structure_instance filtration_from_base key_implies_structure_holds prop_implies_approx_bound
  have local_bound_propagation : iterated_update_truncated_sums := seq_elem.local_bound_propagation trivial_opaque_structure_instance filtration_from_base prop_j_implies_local_approx
  have implication_g_prop_2 : lipschitz_group_action_bound := seq_elem.implication_g_prop_2 trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation
  have implication_h : prime_unit_zmod_and_sigma_equiv := seq_elem.implication_h trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_implies_approximation
  have j_prop : log_linear_quadratic_bound := seq_elem.j_prop trivial_opaque_structure_instance implication_g_prop_2
  have implication_k_prop_2 : sqrt_two_power_inequality := seq_elem.implication_k_prop_2 trivial_opaque_structure_instance key_implies_structure_holds implication_g_prop_2 implication_h j_prop
  have implication_l : filtration_composed_map_bound := seq_elem.implication_l trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration existence_from_bounds prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have h_implication_m : filtration_scaled_parameter_bound := seq_elem.h_implication_m trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_transfer_map implication_g_prop_2
  have implication_n_prop_2 : filtration_weighted_bound_main_implication_chain_2 := seq_elem.implication_n_prop_2 trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have chain_a_prop : filtration_distance_bound_main_implication_chain_2 := seq_elem.chain_a_prop trivial_opaque_structure_instance filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_a_implies_approximation_invariance_2
  have chain_two_2 : filtration_multiplicative_existence_main_implication_chain_2 := seq_elem.chain_two_2 trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_transfer_map
  have hypothesis_a : localization_shift_property := seq_elem.hypothesis_a trivial_opaque_structure_instance
  have implication_hyp_b : existence_of_Z := seq_elem.implication_hyp_b trivial_opaque_structure_instance
  have abc_implies_d : admissibility_closure_property := seq_elem.abc_implies_d trivial_opaque_structure_instance implication_hyp_b
  have implication_chain_d : scaled_bound_inequality_main_implication_chain_2 := seq_elem.implication_chain_d trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have chain_2_field : integer_step_existence_main_implication_chain_2 := seq_elem.chain_2_field trivial_opaque_structure_instance key_implies_structure_holds prop_d_main_chain
  have implication_chain_f_main_implication_chain_2_2 : standard_nonempty_property := seq_elem.implication_chain_f_main_implication_chain_2_2 trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist key_implies_structure_holds chain_2_field
  have implication_chain_g_main_implication_chain_2_2 : approximation_step_property_main_implication_chain_2 := seq_elem.implication_chain_g_main_implication_chain_2_2 trivial_opaque_structure_instance weight_bound_from_filtration key_implies_structure_holds implication_hyp_b
  have hypothesis_c : condition_approx_monotone_and_union := seq_elem.hypothesis_c trivial_opaque_structure_instance
  have chain_2 : polynomial_approximation_monotonicity := seq_elem.chain_2 trivial_opaque_structure_instance filtration_from_base prop_a_implies_approximation hypothesis_c
  have implication_chain_j : condition_step_and_val_approximation := seq_elem.implication_chain_j trivial_opaque_structure_instance prop_d_main_chain implies_approximation implication_chain_g_main_implication_chain_2_2 hypothesis_c
  have chain_k : fixed_point_invariance_and_decay_bound := seq_elem.chain_k trivial_opaque_structure_instance abc_implies_d chain_2 implication_chain_j
  have chain_two : condition_vanishing_derivative_bound := seq_elem.chain_two trivial_opaque_structure_instance key_implies_structure_holds prop_d_main_chain chain_k upperBound
  have corner : pair_withbot := seq_elem.corner trivial_opaque_structure_instance filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have implication_chain_n : lattice_width_height_bounds := seq_elem.implication_chain_n trivial_opaque_structure_instance key_implies_structure_holds hypothesis_a chain_k
  have chain_implication : condition_lower_bound_holds := seq_elem.chain_implication trivial_opaque_structure_instance chain_2 implication_chain_j
  have congruence : effective_torsion_bounds := seq_elem.congruence trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain implies_approximation implication_chain_d implication_chain_g_main_implication_chain_2_2 chain_2 implication_chain_j
  have liouville : Liouville := seq_elem.liouville trivial_opaque_structure_instance filtration_from_base prop_d_main_chain implies_approximation prop_a_implies_approximation prop_i_approx_dist two_t_t2_pow_t chain_k chain_two corner
  have reduction : reduction_map_structure := seq_elem.reduction trivial_opaque_structure_instance filtration_from_base prop_a_implies_approximation chain_2 implication_chain_j
  have simple_implication : kernel_bound_property := seq_elem.simple_implication trivial_opaque_structure_instance
  have simple_implication_b_2 : valuation_exp_bounds_2 := seq_elem.simple_implication_b_2 trivial_opaque_structure_instance
  have triple_impl_cond : division_bounds_and_coefficient_mapping := seq_elem.triple_impl_cond trivial_opaque_structure_instance simple_implication simple_implication_b_2
  have h_implication_chain_3 : filtration_lattice_element_existence_main_implication_chain_2 := filtration_step_properties_main filtration_from_base nonempty_filtration opaque_main_result_4 implication_g_prop_2 implication_k_prop_2 implication_l
    h_implication_m implication_n_prop_2 chain_a_prop chain_two_2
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
  let g : local_field_graph_evaluation.cone_small_valuation T → G.step_data_transference_main T.dep (T.ι → ℤ) :=
    G.step_data_transference_main.map fun v : local_field_graph_evaluation.valuation_ring_structure T => scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v.1
  have h_theta_param : ∀ x ∈ 𝒲.map (fun x => x.map g), x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact boolean_formula.holds_free_lattice_evaluation.bind_2 (q := fun i => a.valid_encoding_structure_conditional_midpoint_protocol (g i)) (fun i hi => (boolean_formula.holds_atom _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_upper_bound_height_bounds_and_monotonicity : ((𝒲.map fun x => x.map g).map expression_node_count).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (expression_node_count ∘ fun x : boolean_formula (local_field_graph_evaluation.cone_small_valuation T) => x.map g) = expression_node_count := funext fun x => node_count_map_invariant g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_meromorphic_entries, h_pow_bound_2, eq_inv_right, E', h_k_exists_2, h_main_bound⟩ :=
    reduction a hN h_approx_cond_2 V (𝒲.map fun x => x.map g) M h_theta_param log_height_upper_bound_height_bounds_and_monotonicity hM norm_sum_eq_m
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

theorem good_condition_from_precondition {S : chain_threshold_structure d T.n} {b C : ℕ} {J t : ℝ} (pre : extended_structure_with_deg_bound S b C J t (100 * m ^ 3))
    (hT : local_field_graph_evaluation.valid_induction_hypothesis T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.holds_free_lattice_evaluation (local_field_graph_evaluation.cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m))
    (hsum : (𝒲.map expression_node_count).sum ≤ 35 * m ^ 3) : good_condition_def_power_of_two_bounds T s m Q' J 𝒲 :=
  have lift_growth_bounds_height_bound_implication_chain : parameter_constraints_main_implication_chain_2 := seq_elem.prop_a_implies_b_chain trivial_opaque_structure_instance
  have tower_bound_ordering : conclusion_first_component := seq_elem.prop_a_implies_bc trivial_opaque_structure_instance lift_growth_bounds_height_bound_implication_chain
  good_condition_from_kernel (default_parameters S b J t (100 * m ^ 3)) ⟨tower_bound_ordering _ _ _ _ _ _ pre, seq_elem.h_impl_chain_2 trivial_opaque_structure_instance lift_growth_bounds_height_bound_implication_chain tower_bound_ordering _ _ _ _ _ _ pre,
    seq_elem.prop_a_implies_b_c_e_2 trivial_opaque_structure_instance lift_growth_bounds_height_bound_implication_chain tower_bound_ordering _ _ _ _ _ _ pre, seq_elem.prop_a_implies_b_c_f_chain_2_3 trivial_opaque_structure_instance lift_growth_bounds_height_bound_implication_chain tower_bound_ordering _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end bounded_height_framework.power_of_two_bounds_2
