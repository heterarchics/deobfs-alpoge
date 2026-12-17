import Proofs.double_exponential_tower_predicates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties bounded_height_framework.E.ultrafilter_data
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_map_invariant)

open local_field_graph_evaluation in
def good_condition_def_power_of_two_bounds (T : problem_data) (s : module_map_teichmuller.ultrafilter_data) (m Q : ℕ) (J : ℝ) (𝒲 : List (boolean_formula (tale_point_data T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → bounded_height_framework.negation_vector M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, bounded_height_framework.E.admissible_data_approximation_framework_2 T Q J q y e →
    ∃ L : local_field_structure T s m (fun v l => bounded_height_framework.negation_vector (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
          (E : G.almost_commutes_with_matrix T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) ∧
          probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, bounded_height_framework.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.simultaneous_approximation_property_sieve_bilinear_intersection_axioms T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : adelic_structure} {d : entropy_structure A} {T : problem_data} {s : module_map_teichmuller.ultrafilter_data} {m Q' : ℕ} {𝒲 : List (boolean_formula (local_field_graph_evaluation.tale_point_data T))}

theorem good_condition_from_kernel (K : growth_data_sorting_network_permutation_bounds d T.n) (hK : K.Std) (hT : local_field_graph_evaluation.wellformedness_conditions T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.holds_free_lattice_evaluation (local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m)) (hsum : (𝒲.map expression_node_count).sum ≤ 35 * m ^ 3) :
    good_condition_def_power_of_two_bounds T s m Q' K.J 𝒲 := by
  have key_implies_structure_holds : all_kernels_are_good := seq_elem.key_implies_structure_holds trivial_opaque_structure_instance
  have prop_d_main_chain : all_carry_structures_hold := seq_elem.prop_d_main_chain trivial_opaque_structure_instance key_implies_structure_holds
  have prop_a_implies_approximation : existence_of_approximation_with_transfer := seq_elem.prop_a_implies_approximation trivial_opaque_structure_instance
  have prop_i_approx_dist : approximation_distance_and_norm_bounds := seq_elem.prop_i_approx_dist trivial_opaque_structure_instance key_implies_structure_holds
  have prop_a_transfer_map : existence_of_transfer_map_for_top_bot := seq_elem.prop_a_transfer_map trivial_opaque_structure_instance
  have prop_a_implies_approximation_invariance_2 : approximation_invariance_under_transform := seq_elem.prop_a_implies_approximation_invariance_2 trivial_opaque_structure_instance
  have implies_approximation : weight_substitution_preserves_approximation_sieve_bilinear_intersection_axioms := seq_elem.implies_approximation trivial_opaque_structure_instance prop_a_implies_approximation_invariance_2
  have prop_j_implies_local_approx : approximation_relation_basic_properties := seq_elem.prop_j_implies_local_approx trivial_opaque_structure_instance
  have prop_implies_approx_bound : separation_implies_approximation_existence := seq_elem.prop_implies_approx_bound trivial_opaque_structure_instance prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have upperBound : height_bound_with_logarithmic_terms := seq_elem.upperBound trivial_opaque_structure_instance
  have two_t_t2_pow_t : bilinear_form_bound_with_group_action := seq_elem.two_t_t2_pow_t trivial_opaque_structure_instance
  have filtration_from_base : implies_filtration_step_properties := seq_elem.filtration_from_base trivial_opaque_structure_instance
  have weight_compat_step : implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms := seq_elem.weight_compat_step trivial_opaque_structure_instance filtration_from_base
  have weight_bound_from_filtration : implies_weight_bound_properties_sieve_bilinear_intersection_axioms := seq_elem.weight_bound_from_filtration trivial_opaque_structure_instance filtration_from_base
  have existence_from_bounds : main_existence_of_approximation_sieve_bilinear_intersection_axioms := seq_elem.existence_from_bounds trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration
  have nonempty_filtration : implies_nonempty_filtration_data_sieve_bilinear_intersection_axioms := seq_elem.nonempty_filtration trivial_opaque_structure_instance filtration_from_base prop_d_main_chain
  have opaque_main_result_2 : existence_of_good_prime := seq_elem.opaque_main_result_2 trivial_opaque_structure_instance filtration_from_base key_implies_structure_holds prop_implies_approx_bound
  have local_bound_propagation_2 : local_bound_propagation := seq_elem.local_bound_propagation_2 trivial_opaque_structure_instance filtration_from_base prop_j_implies_local_approx
  have implication_g_prop : group_action_distance_bound_sieve_bilinear_intersection_axioms_2 := seq_elem.implication_g_prop trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation_2
  have implication_h : near_identity_condition_sieve_bilinear_intersection_axioms := seq_elem.implication_h trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_implies_approximation
  have j_prop : main_filtration_bound_sieve_bilinear_intersection_axioms := seq_elem.j_prop trivial_opaque_structure_instance implication_g_prop
  have implication_k_prop : filtration_bound_F := seq_elem.implication_k_prop trivial_opaque_structure_instance key_implies_structure_holds implication_g_prop implication_h j_prop
  have implication_l : filtration_bound_composed := seq_elem.implication_l trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration existence_from_bounds prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have h_implication_m : filtration_scaled_bound := seq_elem.h_implication_m trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_transfer_map implication_g_prop
  have implication_n_prop : filtration_weighted_bound_sieve_bilinear_intersection_axioms := seq_elem.implication_n_prop trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have chain_a_prop : filtration_distance_bound_sieve_bilinear_intersection_axioms := seq_elem.chain_a_prop trivial_opaque_structure_instance filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_a_implies_approximation_invariance_2
  have chain_two_2 : filtration_multiplicative_existence_sieve_bilinear_intersection_axioms := seq_elem.chain_two_2 trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_transfer_map
  have hypothesis_a : localization_shift_property := seq_elem.hypothesis_a trivial_opaque_structure_instance
  have implication_hyp_b : matrix_unit_factorization := seq_elem.implication_hyp_b trivial_opaque_structure_instance
  have abc_implies_d : basic_evaluation_property := seq_elem.abc_implies_d trivial_opaque_structure_instance implication_hyp_b
  have implication_chain_d : main_inequality_bound_sieve_bilinear_intersection_axioms := seq_elem.implication_chain_d trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have chain_2_field : integer_step_existence_sieve_bilinear_intersection_axioms := seq_elem.chain_2_field trivial_opaque_structure_instance key_implies_structure_holds prop_d_main_chain
  have implication_chain_f_main_implication_chain_2 : nonempty_solution_set_sieve_bilinear_intersection_axioms := seq_elem.implication_chain_f_main_implication_chain_2 trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist key_implies_structure_holds chain_2_field
  have implication_chain_g_main_implication_chain_2 : approximation_step_property_sieve_bilinear_intersection_axioms := seq_elem.implication_chain_g_main_implication_chain_2 trivial_opaque_structure_instance weight_bound_from_filtration key_implies_structure_holds implication_hyp_b
  have hypothesis_c : lattice_operations_closure := seq_elem.hypothesis_c trivial_opaque_structure_instance
  have chain_2 : finite_evaluation_and_pair_bound := seq_elem.chain_2 trivial_opaque_structure_instance filtration_from_base prop_a_implies_approximation hypothesis_c
  have implication_chain_j : witness_construction_property_sieve_bilinear_intersection_axioms := seq_elem.implication_chain_j trivial_opaque_structure_instance prop_d_main_chain implies_approximation implication_chain_g_main_implication_chain_2 hypothesis_c
  have chain_k : evaluated_witness_bound := seq_elem.chain_k trivial_opaque_structure_instance abc_implies_d chain_2 implication_chain_j
  have chain_two : vanishing_coefficient_bound := seq_elem.chain_two trivial_opaque_structure_instance key_implies_structure_holds prop_d_main_chain chain_k upperBound
  have corner : step_approximation_property_sieve_bilinear_intersection_axioms := seq_elem.corner trivial_opaque_structure_instance filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have implication_chain_n : evaluation_bound_holds := seq_elem.implication_chain_n trivial_opaque_structure_instance key_implies_structure_holds hypothesis_a chain_k
  have chain_implication : evaluation_lower_bound_holds := seq_elem.chain_implication trivial_opaque_structure_instance chain_2 implication_chain_j
  have congruence : bilinear_bound_holds := seq_elem.congruence trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain implies_approximation implication_chain_d implication_chain_g_main_implication_chain_2 chain_2 implication_chain_j
  have liouville : Liouville := seq_elem.liouville trivial_opaque_structure_instance filtration_from_base prop_d_main_chain implies_approximation prop_a_implies_approximation prop_i_approx_dist two_t_t2_pow_t chain_k chain_two corner
  have reduction : reduction_map_structure := seq_elem.reduction trivial_opaque_structure_instance filtration_from_base prop_a_implies_approximation chain_2 implication_chain_j
  have simple_implication : bounded_coefficient_list_exists := seq_elem.simple_implication trivial_opaque_structure_instance
  have simple_implication_b : factorization_exists := seq_elem.simple_implication_b trivial_opaque_structure_instance
  have triple_impl_cond : evaluation_preservation := seq_elem.triple_impl_cond trivial_opaque_structure_instance simple_implication simple_implication_b
  have h_implication_chain_3 : filtration_lattice_element_existence_sieve_bilinear_intersection_axioms := filtration_step_properties_main filtration_from_base nonempty_filtration opaque_main_result_2 implication_g_prop implication_k_prop implication_l
    h_implication_m implication_n_prop chain_a_prop chain_two_2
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
  obtain ⟨a, haM, intro_2⟩ := h_implication_chain_3 K T.dep T.τ hK h_approx_cond_2 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM norm_sum_eq_m
  refine ⟨a.q, a.q.2, haM, (hN.shift_join a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := simple_implication_b T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := implication_chain_f_main_implication_chain_2 a hK h_approx_cond_2
  have group_action_jet_smoothness : ∀ r ∈ T.rules, a.approximation_property_auxiliary_submodule_constructions r.ω := fun r hr =>
    intro_2 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := triple_impl_cond T a V s m Q' y e hN hT hQ hQ' hy group_action_jet_smoothness (implication_chain_n a hN h_approx_cond_2 V)
    (chain_implication a hN h_approx_cond_2 V) (congruence a hK h_approx_cond_2 V) (liouville a hN h_approx_cond_2 V)
  refine ⟨L, ?_⟩
  let g : local_field_graph_evaluation.tale_point_data T → G.step_data_transference_main T.dep (T.ι → ℤ) :=
    G.step_data_transference_main.map fun v : local_field_graph_evaluation.tree_truncation_data T => index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v.1
  have h_theta_param : ∀ x ∈ 𝒲.map (fun x => x.map g), x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact boolean_formula.holds_free_lattice_evaluation.bind_2 (q := fun i => a.valid_encoding_structure_conditional_midpoint_protocol (g i)) (fun i hi => (boolean_formula.holds_atom _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_upper_bound_height_bounds_and_monotonicity : ((𝒲.map fun x => x.map g).map expression_node_count).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (expression_node_count ∘ fun x : boolean_formula (local_field_graph_evaluation.tale_point_data T) => x.map g) = expression_node_count := funext fun x => node_count_map_invariant g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_meromorphic_entries, h_pow_bound_3, eq_inv_right, E', h_k_exists, h_main_bound_3⟩ :=
    reduction a hN h_approx_cond_2 V (𝒲.map fun x => x.map g) M h_theta_param log_height_upper_bound_height_bounds_and_monotonicity hM norm_sum_eq_m
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => h_pow_bound_3 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sig_bounded_by_lam_parameter_bounds_inequalities
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E',
    ?_, ?_, (implication_hyp_b ((P : ℕ) ^ T.n) a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E' hunit).1 h_k_exists, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact h_pow_bound_3 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact eq_inv_right h
  · rw [hN.sig_squared_equals_kappa]
    exact K.S.exact P h_meromorphic_entries
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_m_ne_zero_2
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.hundred_q_pow_i_le_q_pow_j (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.group_order_times_T_power_bound
    linarith [hσ.1, hN.q_positive]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.lam_pos_parameter_bounds_inequalities]) 3
      _ ≤ _ := (hN.shift_join P h_meromorphic_entries).1
  · intro y' hy'
    have hfr : ∀ v, G.step_update T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E') =
        modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v) E' := fun v =>
      (implication_hyp_b ((P : ℕ) ^ T.n) a.q a.algebraic_structure_data_centralizer_adjoin_approximation (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v) E' hunit).2 _ fun l =>
        zmod_cong_pow_mul (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_one_le_gr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_one_le_pow_11 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.q_pow_pos 4) (by positivity), h_one_le_gr]
      have bounded_rational_projection_from_linear_map : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [bounded_rational_projection_from_linear_map]
      nlinarith [mul_le_mul_of_nonneg_left h_one_le_pow_11 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := h_main_bound_3 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [node_count_map_invariant] at h1
    have h2 : (x.map g).eval (fun i => a.construct_submodule_family i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.step_data_transference_main.map fun v : local_field_graph_evaluation.tree_truncation_data T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.step_construction (K.S.ζ' P) (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E') K.sig) := by
      rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant]
      congr 1
      funext i
      show (K.S.ζ' P (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.step_update T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem good_condition_from_precondition {S : chain_threshold_structure d T.n} {b C : ℕ} {J t : ℝ} (pre : sieve_data_structure_main_implication_chain_2 S b C J t (100 * m ^ 3))
    (hT : local_field_graph_evaluation.wellformedness_conditions T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.holds_free_lattice_evaluation (local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m))
    (hsum : (𝒲.map expression_node_count).sum ≤ 35 * m ^ 3) : good_condition_def_power_of_two_bounds T s m Q' J 𝒲 :=
  have main_bound_on_absolute_value : parameter_bounds_statement := seq_elem.prop_a_implies_b_chain trivial_opaque_structure_instance
  have structural_bounds_of_valid_instance : conclusion_first_component := seq_elem.prop_a_implies_bc trivial_opaque_structure_instance main_bound_on_absolute_value
  good_condition_from_kernel (extended_object S b J t (100 * m ^ 3)) ⟨structural_bounds_of_valid_instance _ _ _ _ _ _ pre, seq_elem.h_impl_chain_2 trivial_opaque_structure_instance main_bound_on_absolute_value structural_bounds_of_valid_instance _ _ _ _ _ _ pre,
    seq_elem.prop_a_implies_b_c_e_2 trivial_opaque_structure_instance main_bound_on_absolute_value structural_bounds_of_valid_instance _ _ _ _ _ _ pre, seq_elem.prop_a_implies_b_c_f_chain_2_3 trivial_opaque_structure_instance main_bound_on_absolute_value structural_bounds_of_valid_instance _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end bounded_height_framework.power_of_two_bounds_2
