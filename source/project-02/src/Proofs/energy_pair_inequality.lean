import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem h_product_mmf.pair_satisfies {L : Type} [Field L] {S : galois_frame_structure L} (E : ∀ i, divisor_data L (S.K i)) (δ γ : S.dependent_pair_type) (h : γ.1 = δ.1)
    (kernel_nonzero : γ ≠ δ) (h0 : (E δ.1).degree_2 = 0) (hp : ∀ ε : S.dependent_pair_type, ε.1 = δ.1 → ε ≠ δ → ε ≠ γ → 0 ≤ E ε.1 ε.2) :
    E δ.1 δ.2 + E γ.1 γ.2 ≤ 0 := by
  obtain ⟨i, P⟩ := δ
  obtain ⟨j, Q⟩ := γ
  obtain rfl : j = i := h
  rw [← h0, divisor_data.degree_2, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {P, Q})) _ (by simp),
    ← Finset.sum_pair (f := E j) fun e : P = Q => kernel_nonzero (by rw [e])]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun R _ c => hp ⟨j, R⟩ rfl ?_ ?_ <;>
    exact fun e => c (by cases e; simp)

theorem prop_d_implication_holds_lattice_reduction_dimension_formula : bracketing_condition_from_setup_and_skeleton := by
  intro grothendieck_group K full_step_window_sub cn L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β he
  have cl := grothendieck_group.def_X
  have hβ : β ∈ S.count_in_N := (Finset.mem_filter.1 he).1
  obtain ⟨-, curry_pair, sg, fr, bp, -⟩ := K.skel L S
  obtain ⟨f1, f2, -, pair_four_eq_and⟩ := fr β hβ ((bp hB β hβ).2 he).1
  have ln := fun γ => (K.coord L Ω F t ht X b S M hM.pre γ).2.2.2
  refine ⟨add_pos (ln β hβ).1 (ln _ f1).1, fun n hn => ?_⟩
  have key : ∀ q ∈ X.R n 0, ∀ γ : S.dependent_pair_type, M.minimal_bound_implies_main X n γ.1 q = 1 → (∀ x, M.Over x γ → x.upper_tail_sup 0 (q * M.gen X γ ^ n)) ∧
      M.v γ.1 (q * M.gen X γ ^ n) = 1 ∧ M.v (S.H_dominates_image γ).1 (q * M.gen X γ ^ n) = M.minimal_bound_implies_main X n (S.H_dominates_image γ).1 q ∧
      γ.2.to_fin_conversion (M.red γ.1 (q * M.gen X γ ^ n)) = γ.2.to_fin_conversion (M.scaled_reduction X n q γ.1 * S.gen γ ^ n) ∧
      γ.2.to_fin_conversion (M.scaled_reduction X n q γ.1 * S.gen γ ^ n) = (property_closed_under_division L (M.scaled_reduction X n q γ.1) + n • ((S.X γ.1).K + S.indicator_divisor γ.1)) γ.2 := by
    intro q hq γ h
    obtain ⟨a1, a2, a3, u, u0, u1, -, witt_vector_generator_root_height_bounds_3_2⟩ := full_step_window_sub L Ω F t ht X b S M hM.pre γ n q
    have q0 : q ≠ 0 := fun e => by simp [e, reduction_problem_data.minimal_bound_implies_main] at h
    have poly_f : M.scaled_reduction X n q γ.1 ≠ 0 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one h.le).1 h
    refine ⟨fun x hx => Or.inr ?_, a1.trans h, a2, ?_, ?_⟩
    · rw [a3 q0 x hx]
      simpa [neg_le_iff_add_nonneg] using (x.iff_le_valuation q0).1 ((frame_R_characterization cl).1 hq x)
    · rw [witt_vector_generator_root_height_bounds_3_2 h.le, cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (mul_ne_zero poly_f (zpow_ne_zero n (sg γ).1)) u0, u1, add_zero]
    · rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ poly_f (zpow_ne_zero n (sg γ).1), γ.2.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio (sg γ).1, (sg γ).2,
        Finsupp.add_apply, valuation_agrees_with cl.valuation_finite_support_3 poly_f]
      rfl
  have subst_preserves_property : ∀ q ∈ X.R n 0, ∀ γ ∉ S.count_in_N, M.minimal_bound_implies_main X n γ.1 q = 1 →
      0 ≤ (property_closed_under_division L (M.scaled_reduction X n q γ.1) + n • ((S.X γ.1).K + S.indicator_divisor γ.1)) γ.2 := fun q hq γ hγ h => by
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, -, pair_four_eq_neg_2, pair_five_eq_inv⟩ := key q hq γ h
    rw [← pair_five_eq_inv, ← pair_four_eq_neg_2, ← γ.2.iff_le_valuation ((hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one degree_formula_local_embedding_approximation.le).1 degree_formula_local_embedding_approximation)]
    exact (hM.value γ _ ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation.le, by rw [S.not_mem_ramification_iff_fixed.1 hγ]; exact degree_formula_local_embedding_approximation.le⟩).1
  have cc : ∀ q ∈ X.R n 0, ∀ γ ∈ S.count_in_N, M.minimal_bound_implies_main X n γ.1 q = 1 →
      neg_log (M.minimal_bound_implies_main X n (S.H_dominates_image γ).1 q) ≤ γ.2.to_fin_conversion (M.scaled_reduction X n q γ.1 * S.gen γ ^ n) * M.edge_length γ := fun q hq γ hγ h => by
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, -⟩ := key q hq γ h
    rw [← unit_shift_lemma, ← pair_four_eq_neg_2]
    exact (K.slope_bound_cond L Ω F t ht X b S M hM.pre γ hγ _ ceiling_quotient_formula degree_formula_local_embedding_approximation).1
  intro q hq h
  have q0 : q ≠ 0 := fun e => by simp [e, reduction_problem_data.minimal_bound_implies_main] at h
  have zeta_first_n_coords := fun i => div_ne_zero q0 (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre i).2.2)
  have v0 : ∀ i, M.minimal_bound_implies_main X n i q ≠ 0 := fun i => (map_ne_zero _).2 (zeta_first_n_coords i)
  have main : neg_log (M.minimal_bound_implies_main X n (S.tail_span β).1 q) ≤ β.2.to_fin_conversion (M.scaled_reduction X n q β.1 * S.gen β ^ n) * M.chain_property β := by
    obtain ⟨c, c0, hc⟩ := hM.exists_scaling_unit_val (S.H_dominates_image β).1 (zeta_first_n_coords _)
    replace hc : M.minimal_bound_implies_main X n (S.H_dominates_image β).1 (c • q) = 1 := by rwa [reduction_problem_data.minimal_bound_implies_main, smul_div_assoc]
    have hq' := Submodule.smul_mem _ c hq
    have g1 := S.action_membership_equiv.2 f1
    have g2 := (pair_four_eq_and _ g1).2 (Or.inr rfl)
    have hc' : M.minimal_bound_implies_main X n (S.H_dominates_image (S.tail_span β)).1 (c • q) = 1 := by rwa [g2]
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, -, pair_four_eq_neg_2, -⟩ := key q hq β h
    obtain ⟨-, q_times_H1_times_exp_le_H1_pi, -, cp_log_q_times_H1_pi_le_q_times, counting_function_upper_bound_choice_cardinality_bounds⟩ := key _ hq' _ hc
    have e : c • q * M.gen X (S.H_dominates_image β) ^ n = (c * (-1) ^ n) • (q * M.gen X β ^ n) := by
      rw [(K.cond_reduced_basis_2 L Ω F t ht X b S M hM.pre β hβ).1, neg_eq_neg_one_mul, mul_zpow]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    have s1 := hM.slope β _ 1 _ (by rwa [one_smul]) (e ▸ q_times_H1_times_exp_le_H1_pi)
    have s2 := M.multiplicity_nonneg cl (fun z => by simp [z] at degree_formula_local_embedding_approximation) ceiling_quotient_formula
    rw [reduction_problem_data.haar_measure_def, s1, if_pos hβ, one_smul, ← e, pair_four_eq_neg_2, cp_log_q_times_H1_pi_le_q_times, counting_function_upper_bound_choice_cardinality_bounds] at s2
    have main_theorem_chain_2_main_implication_chains := h_product_mmf.pair_satisfies (fun i => property_closed_under_division L (M.scaled_reduction X n (c • q) i) + n • ((S.X i).K + S.indicator_divisor i)) _ _ g2
      (fun z => f2 (S.conjugation_injective z)) (by
        rw [divisor_data.add_is_additive, cl.valuation_sep _ _ (M.scaled_reduction X n _ _) ((hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one hc.le).1 hc),
          divisor_data.divisor_smul_coeff, ← galois_frame_structure.d,
          (hB.2 _ (S.action_membership_equiv.2 hβ)).2 (by rw [S.involution_is_identity]; exact (Finset.mem_filter.1 he).2)]
        simp) fun ε e1 e2 eval_one_neg_three_sum_twelve => by
        simpa only [] using subst_preserves_property _ hq' ε (fun z => ((pair_four_eq_and ε z).1 e1).elim e2 eval_one_neg_three_sum_twelve) (by rwa [e1])
    have c1 := cc q hq β hβ h
    have c2 := (cc _ hq' _ g1 hc').trans (mul_le_mul_of_nonneg_right (Int.cast_le.2
      (show _ ≤ β.2.to_fin_conversion (M.scaled_reduction X n q β.1 * S.gen β ^ n) by rw [(key _ hq' _ hc').2.2.2.2]; linarith)) (ln _ g1).1.le)
    have matrix_divisibility_implies_subspace_preservation := congrArg neg_log hc
    rw [S.involution_is_identity, (ln _ f1).2] at c2
    rw [norm_smul_eq_mul hM, log_mul_nonneg (by simpa using c0) (v0 _)] at c2 matrix_divisibility_implies_subspace_preservation
    rw [reduction_problem_data.chain_property]
    linarith [valuation_one_eq_zero_reduced_basis_valuation]
  refine ⟨fun P hP => Or.inr ?_, main, le_trans ?_ main⟩
  · have := subst_preserves_property q hq _ hP h
    rw [Finsupp.add_apply, valuation_agrees_with (f := M.scaled_reduction X n q _) cl.valuation_finite_support_3 ((hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one h.le).1 h)] at this
    simpa [curry_pair, hP, neg_le_iff_add_nonneg] using this
  · have := (Finset.le_sup (f := fun i => M.minimal_bound_implies_main X n i q) (Finset.mem_univ (S.tail_span β).1)).trans
      (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2.ge
    exact (valuation_antitone_reduced_basis_valuation_3 ((pos_iff_ne_zero.2 (v0 _)).trans_le this).ne' (v0 _)).2 this

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
