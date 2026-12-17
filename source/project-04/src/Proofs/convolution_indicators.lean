module

public import Proofs.modular_pair_filter_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds probabilistic_independence_bounds.modular_pair_constructions
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l η' l' : ℝ} {D : dense_data_structure W} {G : reduction_structure_residue_map_module_structure W j}
variable {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {S : Set ℝ}

theorem indicator_shift_decomposition (hb : pair_function_structure p η' l' modular_pair_construction h_pair_function) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (hA : shift_join η' l' ⊆ S) (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    piecewise_gamma_weight η l j (main_comparison p l') (S.indicator modular_pair_construction) i μ - root_element η' l' = piecewise_gamma_weight η l j (residue_field_of_W η' l') (teichmuller_product η' l') i μ ∧
      piecewise_gamma_weight η l j (main_comparison p l') (S.indicator h_pair_function) i μ - root_element η' l' = piecewise_gamma_weight η l j (residue_field_of_W η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : S.indicator modular_pair_construction μ - root_element η' l' = teichmuller_product η' l' μ := by
    by_cases hS : μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z : teichmuller_product η' l' μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.bounds_and_support μ).2.1 e)))
      simp [hS, z]
  have minus : S.indicator h_pair_function μ - root_element η' l' = 0 := by
    by_cases hS : μ ∈ S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [decomposition_modular_pair_constructions_2 h']
  by_cases hw : μ ∈ shift_join η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, lt, lt.ne]
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, plus, minus]
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, i₀, plus, minus]

variable [W.IsDense]
variable (D) in
theorem convolution_splitting_via_indicators (hb : pair_function_structure p η' l' modular_pair_construction h_pair_function) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair X Y)) :
    c • lifted_convolution_mf D η l j X Y ⊞₂ weighted_convolution_mf D η l j (S.indicator fun _ => l'.toNNReal) (small_primes_finset p) X Y (6 : ZMod p) =
      sup_value D η l j c (S.indicator modular_pair_construction) (comap_valuation 1 6 X Y) ⊞₂ sup_value D η l j c (S.indicator h_pair_function) (comap_valuation 1 2 X Y) := by
  have hw : MeasurableSet (shift_join η l) := measurableSet_Ioo
  have pi_pow_mem_A := linear_comb_preserves_independence_modular_pair_constructions one_ne_zero 6 hE
  have e : comap_valuation (-4) 1 Y (comap_valuation 1 6 X Y) = comap_valuation 1 2 X Y := funext fun ω => by
    simp only [comap_valuation, Equiv.apply_symm_apply]
    congr 1
    module
  have prob_indep := linear_comb_preserves_independence_modular_pair_constructions (neg_ne_zero.2 (four_neq_zero_mod_p h)) 1 (measurable_swap_pair pi_pow_mem_A)
  rw [e] at prob_indep
  have h_prob_indep_3 := measurable_swap_pair prob_indep
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_prob_indep_3
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then interval_indicator_probabilistic_independence_bounds_2 η l else 0
  have hω : ∀ i, measurable_bdd_above_condition p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [satisfies_probabilistic_independence_bounds_3 η l, measurable_bdd_above_condition.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, measurable_bdd_above_condition p a → ∀ i, measurable_bdd_above_condition p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, measurable_bdd_above_condition.const 0]
  have invariant_extends_to_all_levels : ∀ a : ℝ → ℝ≥0, piecewise_gamma_weight η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - interval_indicator_probabilistic_independence_bounds_2 η l) else 0) + fun i => if i = j then a * interval_indicator_probabilistic_independence_bounds_2 η l else 0) := fun a => by
    funext i
    rw [piecewise_gamma_weight, add_assoc]
    simp [ω]
  have V : lifted_convolution_mf D η l j X Y = digit_weighted_sum D (j + 1) ω (comap_valuation 1 6 X Y) ⊞₂ digit_weighted_sum D (j + 1) ω (comap_valuation 1 2 X Y) := by
    rw [lifted_convolution_mf, constant_gamma_eta, weighted_measure_up_compatibility j.le_succ (fun _ => satisfies_probabilistic_independence_bounds_3 η l) (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1,
      weighted_measure_up_compatibility j.le_succ (fun _ => satisfies_probabilistic_independence_bounds_3 η l) (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1,
      ← multi_convolution_linear_combination_invariance D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, add2_comm, add2_comm (digit_weighted_sum D _ ω (comap_valuation 1 6 X Y)),
      ← e, multi_convolution_linear_combination_invariance D hω hω (fun _ _ _ => le_rfl) (measurable_swap_pair pi_pow_mem_A) (neg_ne_zero.2 (four_neq_zero_mod_p h)) 1]
  have p₁ := hb.hp.admissible_indicator (hS.diff hw)
  have p₂ := hb.hm.admissible_indicator (hS.diff hw)
  have p₃ := hb.hp.admissible_indicator (hS.inter hw)
  have p₄ := hb.hm.admissible_indicator (hS.inter hw)
  have hc : ∀ i, measurable_bdd_above_condition p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_condition p (γ i)) → (∀ i, measurable_bdd_above_condition p (δ i)) → ∀ i, measurable_bdd_above_condition p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [sup_value, sup_value, invariant_extends_to_all_levels, invariant_extends_to_all_levels]
  simp only [indicator_split_by_set]
  rw [(multi_convolution_additive_decomposition D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) h_prob_indep_3).1,
    (multi_convolution_additive_decomposition D (one p₁) (one p₂) (one p₃) (one p₄) h_prob_indep_3).1,
    (weighted_measure_linearity hω hω c u).2.1, (weighted_measure_linearity hω hω c u').2.1, ← smul_sup_x, ← V,
    dft_single_index_factorization D j.succ_pos _ u, dft_single_index_factorization D j.succ_pos _ u', dft_single_index_factorization D j.lt_succ_self _ u,
    dft_single_index_factorization D j.lt_succ_self _ u', weighted_convolution_mf, (indicator_split_by_set _ _).1, (indicator_split_by_set _ _).2,
    hb.convolution_identity_D D (hS.diff hw) (independence_coeff_preserved hE j.succ_pos), hb.convolution_identity_D D (hS.inter hw) (independence_coeff_preserved hE j.lt_succ_self),
    linear_comb_coeff_linearity _ _ _ _ j.succ_pos, linear_comb_coeff_linearity _ _ _ _ j.succ_pos, linear_comb_coeff_linearity _ _ _ _ j.lt_succ_self, linear_comb_coeff_linearity _ _ _ _ j.lt_succ_self]
  rfl

variable {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem to_multilinear_map (hb : pair_function_structure p η' l' modular_pair_construction h_pair_function) (hS : MeasurableSet S) {x : reduction_structure_residue_map_module_structure W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : transfer_structure_congruence p j} (hg : Base g) :
    step_function_structure_matrix_step_filtration_foundations O (main_comparison p l') (S.indicator modular_pair_construction) (S.indicator h_pair_function) (map_fiber_function p (small_primes_finset p)
      (approximation_step_frobenius_approximation_convergence x (fun E => l'.toNNReal • G.up (j + 1) E) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1))) (6 : ZMod p)) := by
  have hE := lattice_condition_holds g zero_ne_one
  have ny := equiv_smul_nonneg (O.lift_one_zero_succ h hG).Z_equiv l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), stabilizer_of_fixed_point (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)))
      (approximation_step_frobenius_approximation_convergence x (fun E => l'.toNNReal • G.up (j + 1) E) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) v) := fun v =>
    (pair_map_preserves_equivalence hx.Z_equiv.eqv ny.eqv (single_row_update_preserves_independence hE v).1).mono (single_row_update_preserves_independence hE v).2.1
  refine ⟨((independent_set_nonempty_probabilistic_independence_bounds _).fib _ _ _ fun v _ => fix v).mono hg.pair_is_dependent, predicate_invariant_under_equiv_modular_pair_constructions h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := eventually_approximation_probabilistic_independence_bounds.ef h hG (small_primes_finset p) (fun v _ => (hx.lift_two_element_decomposition h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [finsupp_sum_pair_split zero_ne_one, main_comparison, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.lift_finset_card_scaling h hG, hb.to_multilinear_map _ _ _ _ (finite_product_ghost_components g zero_ne_one) S hS, hg.dft_at_six_is_single_zero, hg.dft_at_two_is_single_one,
      gprime_join_of_distinct O h hG g zero_ne_one, span_equality_implies_G_equality h hG g 1 _ _ hg.sp, ← gprime_join_of_distinct O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.lift_card_bound_and_extension h hG hE (small_primes_finset p) (p_card_eq_three h).ge (six_not_in_special_set_modular_pair_constructions_2 h)).1
    have n₂ := transformed_relation_mod_prime_power D (by linarith [h.prime_bound]) hE (transition_matrix_is_unit_modular_pair_constructions h)
      (trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := main_comparison p l') (hb.hp.admissible_indicator hS))
      (trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := main_comparison p l') (hb.hm.admissible_indicator hS))
    have e := (invariance_under_unit_matrix_transform (W := W) (independence_pair_to_vector hE) _ (transition_matrix_is_unit_modular_pair_constructions h)).1
    rw [m_f_from_family, m_f_from_family, finsum_fin_two, finsum_fin_two, hg.integral_step_zero_fn, hg.matrix_row_one_eq_component] at e
    rw [convolution_splitting_via_indicators D hb h hS _ hE, m_f_from_family, finsum_fin_two] at n₁
    rw [hg.integral_step_zero_fn, hg.matrix_row_one_eq_component] at n₂
    simp only [transition_matrix_p_j, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, teichmuller_lift_one_modular_pair_constructions_2, cast_zmod_val_lift_eq] at n₂
    rw [binary_split_indicator, e]
    exact relation_transitive_modular_pair_constructions n₁ (relation_symmetric_modular_pair_constructions n₂)
  · obtain ⟨-, pi_pow_mem_A, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (ternary_relation_holds (p := p) (j := j))
    have i := iA.mono hg.pair_is_dependent fun _ _ e => e
    have u₃ := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, pi_pow_mem_A, i⟩
    obtain ⟨prob_indep_bound, -, iX⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (u₃.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodAssoc _ _ _)) :
      uniform_random_variable (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (modular_function_lifted_from_index p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := fiberwise_renaming prob_indep_bound iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0) (τ.1.symm ω) = lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0) ω + modular_function_lifted_from_index p j 2 ω := congrFun t₁
    have norm_via_algebra_map : ∀ ω, lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1) (τ.1.symm ω) = lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have exponential_map_definition : loc_rename τ (modular_function_lifted_from_index p j 2) = modular_function_lifted_from_index p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, exponential_map_definition, ?_⟩
    · rw [hg.base_eval_zero_modular_base_evaluations_2]; funext ω; simp only [Function.comp_apply, tX, norm_via_algebra_map]; ring
    · rw [hg.base_eval_one_modular_base_evaluations_2]; funext ω; simp only [Function.comp_apply, tX, norm_via_algebra_map]; ring
    rw [add2_comm, main_comparison, ← one_point_dense_shift pi_pow_mem_A i.symm _ _ fun v _ => fix v]
    refine (fixed_point_set_nonempty_probabilistic_independence_bounds_2 {τ}).fib _ _ _ (fun v fatou_component _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 fatou_component
    obtain ⟨h_basis_ext_3, fL, -⟩ := single_row_update_preserves_independence hE (s : OnePoint (ZMod p))
    obtain ⟨h_indep_pair, h_indep_pair_3, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_basis_ext_3
    have h_convex_comb_3 : loc_rename τ (one_point_linear_combination (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (s : OnePoint (ZMod p))) =
        fun ω => one_point_linear_combination (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (s : OnePoint (ZMod p)) ω + modular_function_lifted_from_index p j 2 ω := by
      funext ω; simp only [one_point_linear_combination, Function.comp_apply, tX, norm_via_algebra_map]; ring
    rw [e, Function.Embedding.coeFn_mk, approximation_step_frobenius_approximation_convergence, smul_add_2, smul_add_2, hx.Z_equiv.eqv τ _ h_indep_pair, ny.eqv τ _ h_indep_pair_3, smul_comm, group_action_on τ pi_pow_mem_A.1,
      exponential_map_definition, h_convex_comb_3, show loc_rename τ (one_point_swap_projection (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (s : OnePoint (ZMod p))) = _ from funext norm_via_algebra_map,
      add2_comm (x _), add2_comm (x _)]
    exact boxproduct_shift_lemma hx.Z_equiv.eqv hx.le (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h_basis_ext_3, pi_pow_mem_A, i.mono fL fun _ _ e => e⟩) (ny.phi_satisfies_property _ h_indep_pair_3)
      (ny.eqv.holds_operator_norm_indicator_properties h_indep_pair_3)

end entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
