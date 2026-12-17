module

public import Proofs.modular_pair_splitting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds probabilistic_independence_bounds.modular_pair_constructions
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l η' l' : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}
variable {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {S : Set ℝ}

theorem indicator_shift_identity_good_function_structure (hb : main_structural_condition p η' l' modular_pair_construction h_pair_function) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l')
    (hA : shift_join η' l' ⊆ S) (i : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    piecewise_weight_coefficient η l j (scaled_cardinality p l') (S.indicator modular_pair_construction) i μ - average_gap η' l' =
        piecewise_weight_coefficient η l j (upper_bound_nnreal η' l') (min_gap_nnreal η' l') i μ ∧
      piecewise_weight_coefficient η l j (scaled_cardinality p l') (S.indicator h_pair_function) i μ - average_gap η' l' =
        piecewise_weight_coefficient η l j (upper_bound_nnreal η' l') 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have hθ : S.indicator modular_pair_construction μ - average_gap η' l' = min_gap_nnreal η' l' μ := by
    by_cases hw : μ ∈ shift_join η' l'
    · rw [Set.indicator_of_mem (hA hw), hp]
    · have z : min_gap_nnreal η' l' μ = 0 := by simpa [hw] using (h'.bounds_and_positivity μ).2
      rw [z] at hp ⊢
      exact tsub_eq_zero_of_le ((Set.indicator_le_self S modular_pair_construction μ).trans (tsub_eq_zero_iff_le.1 hp))
  have h_theta_2 : S.indicator h_pair_function μ - average_gap η' l' = 0 :=
    tsub_eq_zero_of_le ((Set.indicator_le_self S h_pair_function μ).trans hm)
  rw [scaled_card_decomposition h']
  by_cases hw : μ ∈ shift_join η l <;> rcases lt_or_ge i j with lt | lt <;> by_cases nat_log_eval : i = j <;>
    by_cases i0 : i = 0 <;> simp_all [piecewise_weight_coefficient, interval_indicator_probabilistic_independence_bounds_3, ite_apply, lt.not_gt]
variable [W.IsDense]
variable (D) in
theorem scaled_convolution_decomposition_good_function_structure (hb : main_structural_condition p η' l' modular_pair_construction h_pair_function) (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair X Y)) :
    c • lifted_quadratic_form_pairing D η l j X Y ⊞₂
        weighted_convolution_mf D η l j (S.indicator fun _ => l'.toNNReal) (small_primes_finset p) X Y (6 : ZMod p) =
      sup_value D η l j c (S.indicator modular_pair_construction) (linear_combination_zmod 1 6 X Y) ⊞₂ sup_value D η l j c (S.indicator h_pair_function) (linear_combination_zmod 1 2 X Y) := by
  have hw : MeasurableSet (shift_join η l) := measurableSet_Ioo
  have h_inv_pow6_lower := linear_comb_independence one_ne_zero 6 hE
  have linear_combination_eq : linear_combination_zmod (-4) 1 Y (linear_combination_zmod 1 6 X Y) = linear_combination_zmod 1 2 X Y := funext fun ω => by
    simp only [linear_combination_zmod, Equiv.apply_symm_apply]
    congr 1
    module
  have h_proper_analytic_54 : uniform_random_variable (shifted_pair (linear_combination_zmod 1 6 X Y) (linear_combination_zmod 1 2 X Y)) :=
    pairwise_indep_symm (linear_combination_eq ▸ linear_comb_independence (neg_ne_zero.2 (four_ne_zero_mod_p h)) 1 (pairwise_indep_symm h_inv_pow6_lower))
  obtain ⟨pi_pow_mem_A, h_prob_indep_20, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_54
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0
  have hω : ∀ i, measurable_bdd_above_on_Ico p (ω i) := fun i => by
    show measurable_bdd_above_on_Ico p (ite _ _ _)
    split_ifs
    exacts [indicator_measure_property η l, measurable_bdd_above_on_Ico.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, measurable_bdd_above_on_Ico p a → ∀ i, measurable_bdd_above_on_Ico p (if i = m then a else 0) :=
    fun ha i => by split_ifs; exacts [ha, measurable_bdd_above_on_Ico.const 0]
  have V : lifted_quadratic_form_pairing D η l j X Y =
      digit_weighted_sum D (j + 1) ω (linear_combination_zmod 1 6 X Y) ⊞₂ digit_weighted_sum D (j + 1) ω (linear_combination_zmod 1 2 X Y) := by
    obtain ⟨prob_indep_bound_2, h_indep_19, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
    rw [lifted_quadratic_form_pairing, constant_gamma_eta, distribution_up_truncation j.le_succ (fun _ => indicator_measure_property η l) prob_indep_bound_2,
      distribution_up_truncation j.le_succ (fun _ => indicator_measure_property η l) h_indep_19]
    refine (product_distribution_invariance_linear_combination D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [op_commutativity, ← product_distribution_invariance_linear_combination D hω hω (fun _ _ _ => le_rfl) (pairwise_indep_symm h_inv_pow6_lower)
      (neg_ne_zero.2 (four_ne_zero_mod_p h)) 1, linear_combination_eq, op_commutativity]
  have weighted_step_function : ∀ γ : ℝ → ℝ≥0, piecewise_weight_coefficient η l j c (S.indicator γ) = c • ω +
      ((fun i => if i = 0 then (S \ shift_join η l).indicator γ else 0) +
        fun i => if i = j then (S ∩ shift_join η l).indicator γ else 0) := fun γ => by
    funext i
    rw [piecewise_weight_coefficient, add_assoc, (indicator_decomposition_by_set S γ).1, (indicator_decomposition_by_set S γ).2]
    simp [ω]
  have q₁ := hb.hp.pred_dom_indicator (hS.diff hw)
  have q₂ := hb.hm.pred_dom_indicator (hS.diff hw)
  have q₃ := hb.hp.pred_dom_indicator (hS.inter hw)
  have nonvanishing_coeff := hb.hm.pred_dom_indicator (hS.inter hw)
  have hc : ∀ i, measurable_bdd_above_on_Ico p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_on_Ico p (γ i)) → (∀ i, measurable_bdd_above_on_Ico p (δ i)) →
      ∀ i, measurable_bdd_above_on_Ico p ((γ + δ) i) := fun hγ hδ i => (hγ i).add (hδ i)
  rw [sup_value, sup_value, weighted_step_function, weighted_step_function,
    (product_distribution_additive_split D hc hc (add (one q₁) (one q₃)) (add (one q₂) (one nonvanishing_coeff)) h_proper_analytic_54).1,
    (product_distribution_additive_split D (one q₁) (one q₂) (one q₃) (one nonvanishing_coeff) h_proper_analytic_54).1, (weight_family_linearity hω hω c pi_pow_mem_A).2.1,
    (weight_family_linearity hω hω c h_prob_indep_20).2.1, ← smul_dist_add, ← V, product_distribution_single_index D j.succ_pos _ pi_pow_mem_A,
    product_distribution_single_index D j.succ_pos _ h_prob_indep_20, product_distribution_single_index D j.lt_succ_self _ pi_pow_mem_A,
    product_distribution_single_index D j.lt_succ_self _ h_prob_indep_20, weighted_convolution_mf, (indicator_decomposition_by_set _ _).1,
    (indicator_decomposition_by_set _ _).2, hb.filter_set_def D (hS.diff hw) (digit_map_measurable hE j.succ_pos),
    hb.filter_set_def D (hS.inter hw) (digit_map_measurable hE j.lt_succ_self), digit_of_linear_combination _ _ _ _ j.succ_pos,
    digit_of_linear_combination _ _ _ _ j.succ_pos, digit_of_linear_combination _ _ _ _ j.lt_succ_self, digit_of_linear_combination _ _ _ _ j.lt_succ_self]
  rfl
variable {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem to_multilinear_map (hb : main_structural_condition p η' l' modular_pair_construction h_pair_function) (hS : MeasurableSet S) {x : modular_function_space W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : transfer_structure_congruence p j} (hg : Base g) :
    step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l') (S.indicator modular_pair_construction) (S.indicator h_pair_function) (fibonacci_map_zmod_p p (small_primes_finset p)
      (approximation_step_frobenius_approximation_convergence x (fun E => l'.toNNReal • G.up (j + 1) E) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)))
        (6 : ZMod p)) := by
  have hE := partition_preserves_property g zero_ne_one
  have ny := scalar_mult_preserves_equidistribution (O.lift_one_zero_up_succ h hG).output_satisfies l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), stabilizer_of_coloring (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)))
      (approximation_step_frobenius_approximation_convergence x (fun E => l'.toNNReal • G.up (j + 1) E) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) v) := fun v =>
    (binary_op_additivity hx.output_satisfies.eqv ny.eqv (single_update_comb_eq hE v).1).mono (single_update_comb_eq hE v).2.1
  refine ⟨((fiber_nonempty_probabilistic_independence_bounds _).fib _ _ _ fun v _ => fix v).mono hg.pair_relation_base, relation_transfer_across_spans h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert eventually_approximation_probabilistic_independence_bounds.support_pair h hG (small_primes_finset p) (fun v _ => (hx.lift_pair_decomposition h hG g v).1) (6 : ZMod p) using 1
    rw [finset_pair_indicator_decomposition zero_ne_one, scaled_cardinality, Finset.sum_const, smul_add, Finsupp.smul_single,
      Finsupp.smul_single]
    simp
  · rw [hx.lift_finset_sum_decomposition h hG, hb.to_multilinear_map _ _ _ _ (independence_of_family_from_finset g zero_ne_one) S hS, hg.at_six, hg.at_two_modular_base_evaluations,
      growth_of_distinct_indices O h hG g zero_ne_one, span_equality_implies_invariant_equality h hG g 1 _ _ hg.sp, ← growth_of_distinct_indices O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.lift_cardinality_bound h hG hE (small_primes_finset p) (card_of_eq_three h).ge (six_not_in_special_set_modular_pair_constructions_3 h)).1
    have n₂ := unit_matrix_convolution_bound D (by linarith [h.prime_bound_2]) hE (unit_under_hypothesis h)
      (weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := scaled_cardinality p l') (hb.hp.pred_dom_indicator hS))
      (weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := scaled_cardinality p l') (hb.hm.pred_dom_indicator hS))
    have e := (invertible_matrix_invariance (W := W) (pairwise_distinct_preserved_under_swap hE) _ (unit_under_hypothesis h)).1
    rw [multilinear_form_from_evaluations, multilinear_form_from_evaluations, finset_sum_split_two, finset_sum_split_two, hg.base_zero_as, hg.base_one_as] at e
    rw [scaled_convolution_decomposition_good_function_structure D hb h hS _ hE, multilinear_form_from_evaluations, finset_sum_split_two] at n₁
    rw [hg.base_zero_as, hg.base_one_as] at n₂
    simp only [transition_matrix_p_j, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, teichmuller_lift_one_modular_pair_constructions_3, teichmuller_lift_coeq] at n₂
    rw [binary_split_indicator, e]
    exact distance_triangle n₁ (approximation_symmetry n₂)
  · obtain ⟨-, pi_pow_mem_A, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (triple_independence (p := p) (j := j))
    have i := iA.mono hg.pair_relation_base fun _ _ e => e
    obtain ⟨prob_indep_bound_2, -, iX⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 ((indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, pi_pow_mem_A, i⟩).comp
      (equiv_is_valid (Equiv.prodAssoc _ _ _)) :
        uniform_random_variable (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) (modular_function_lifted_from_index p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_adjusted_element prob_indep_bound_2 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0) (τ.1.symm ω) = lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0) ω + modular_function_lifted_from_index p j 2 ω := congrFun t₁
    have norm_via_algebra_map : ∀ ω, lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1) (τ.1.symm ω) = lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have exponential_map_definition : loc_action τ (modular_function_lifted_from_index p j 2) = modular_function_lifted_from_index p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, exponential_map_definition, ?_⟩
    · rw [hg.base_eval_zero_modular_base_evaluations_3]; funext ω; simp only [Function.comp_apply, tX, norm_via_algebra_map]; ring
    · rw [hg.base_eval_one_modular_base_evaluations_3]; funext ω; simp only [Function.comp_apply, tX, norm_via_algebra_map]; ring
    rw [op_commutativity, scaled_cardinality, ← sum_map_translation_with_independent pi_pow_mem_A i.symm _ _ fun v _ => fix v]
    refine (fixed_point_set_nonempty_probabilistic_independence_bounds_3 {τ}).fib _ _ _ (fun v boolean_component_weight _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    obtain ⟨h_basis_ext_2, fL, -⟩ := single_update_comb_eq hE (s : OnePoint (ZMod p))
    obtain ⟨h_indep_pair_3, h_indep_pair_13, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_basis_ext_2
    have h_convex_comb_2 : loc_action τ (one_point_linear_combo (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) (s : OnePoint (ZMod p))) =
        fun ω => one_point_linear_combo (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) (s : OnePoint (ZMod p)) ω + modular_function_lifted_from_index p j 2 ω := by
      funext ω; simp only [one_point_linear_combo, Function.comp_apply, tX, norm_via_algebra_map]; ring
    rw [e, Function.Embedding.coeFn_mk, approximation_step_frobenius_approximation_convergence, smul_add_distributive, smul_add_distributive, hx.output_satisfies.eqv τ _ h_indep_pair_3, ny.eqv τ _ h_indep_pair_13,
      smul_comm, W_equivariance τ pi_pow_mem_A.1, exponential_map_definition, h_convex_comb_2,
      show loc_action τ (one_point_swap_combo (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) (s : OnePoint (ZMod p))) = _ from funext norm_via_algebra_map,
      op_commutativity (x _), op_commutativity (x _)]
    exact convolution_shift_lemma hx.output_satisfies.eqv hx.le (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_basis_ext_2, pi_pow_mem_A, i.mono fL fun _ _ e => e⟩)
      (ny.apply_satisfies _ h_indep_pair_13) (ny.eqv.span_implies h_indep_pair_13)
end entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
