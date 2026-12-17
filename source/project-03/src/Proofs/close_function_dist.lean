import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace distance_bound_close_functions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem dist_bound_for_close_functions {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : product_finite_type → ZMod Q} (hA : uniform_random_variable A) (hB : uniform_random_variable B)
    (hAB : probability_x (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • kernel_quotient_path_construction W A) (l • kernel_quotient_path_construction W B) ≤ 1 := by
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith [hN.entropy_of_map.2.1, hN.entropy_of_map.2.2]
  have modular_estimates : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have g_nonzero_tau : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := equiv_dist_upper_bound (x := fun E : product_finite_type → ZMod Q => l • kernel_quotient_path_construction W E) (equivalence_preserved_under_scaling gaussian_measure_finite_type_equivalence l) (instance_size_le_iff.1 (le_const_map.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.mutual_info_fano_bound_fintype, mul_le_mul_of_nonneg_left hs hl]

end distance_bound_close_functions

open distance_bound_close_functions in
theorem opaque_theorem_6 (h_indep_transform_2 : indep_loc_exists_transform) : distance_bound_close_functions := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V W_to_V_ring_hom hV E sub_zero_one hat
  obtain ⟨g, g_in_v, t_injective⟩ := h_indep_transform_2 W_to_V_ring_hom sub_zero_one.1
  have h_indep_surj : uniform_random_variable (loc_rename g E) := sub_zero_one.loc_rename g
  have h_prob_bound : probability_x (fun ω => loc_rename g E ω ≠ int_to_zmod_reduction _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ int_to_zmod_reduction (p ^ j) V ω := (sub_zero_one.1.computable_pair_computable_function_closure_5_2 W_to_V_ring_hom.1).pair_is_dependent (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
    rw [← g_in_v]
    exact (measure_invariant_under_reindexing g loc).trans_le hat
  have red : dist (construct_equivariant_map Z x a l V) (Y E) = dist (construct_equivariant_map Z x a l V) (Y (loc_rename g E)) := by
    have quadratic_form_expr : g • construct_equivariant_map Z x a l V = construct_equivariant_map Z x a l V := projection_is_fixed_point V _ g g_in_v
    rw [← hY.1 g E sub_zero_one, ← _root_.dist_smul g, quadratic_form_expr]
  rw [red, hY.2 _ h_indep_surj (sieve_projection_bounds.indep_trans_left t_injective (sieve_projection_bounds.relation_left_projection _ _))]
  clear red hat
  generalize loc_rename g E = E' at h_indep_surj h_prob_bound t_injective
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = int_to_zmod_reduction _ V ω → S (computable_pair_computable_function_closure_5_2 E' V ω) = V ω - zmod_to_int_lift E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_approx_cond_2⟩, ha⟩ := hP (computable_pair_computable_function_closure_5_2 E' V) S t_injective fun ω => by
    have hm := hS.size.1
    have boolean_component_weight := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = int_to_zmod_reduction _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [zmod_to_int_lift]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - zmod_to_int_lift E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, sieve_projection_bounds.int_lift_rounds_back_mod_q, e, int_to_zmod_reduction, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (computable_pair_computable_function_closure_5_2 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h_k_exists_2 : loc_rename h E' = E' := stabilizer_preserves_dependent hT (sieve_projection_bounds.relation_left_projection _ _)
  have iX : Indep (x ∘ Z) (computable_pair_computable_function_closure_5_2 E' V) := sieve_projection_bounds.indep_trans_left t_injective.symm fun _ _ e => congrArg x e
  obtain ⟨pi_pow_mem_A, -⟩ := sieve_projection_bounds.mod_shift_preserves_independence (V := zmod_to_int_lift E') hS.pair_AD_satisfies iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨h_prob_indep_4, -⟩ := sieve_projection_bounds.mod_shift_preserves_independence (V := V) hS.pair_AD_satisfies iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have homogeneous_component_preserved_under_move : loc_rename h (shift_label (x ∘ Z) (zmod_to_int_lift E')) = shift_label (loc_rename h (x ∘ Z)) (zmod_to_int_lift E') := by
    conv_rhs => rw [← h_k_exists_2]
    rfl
  have tail_span : probability_x (fun ω => shift_label (loc_rename h (x ∘ Z)) (zmod_to_int_lift E') ω ≠ shift_label (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have left_kernel_of_one_minus_eps : 1 ≤ J := by nlinarith [hN.entropy_of_map.2.1, hN.entropy_of_map.2.2]
    have h_t_pow : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps) (by norm_num)
    refine (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 h_approx_cond_2 h_prob_bound fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [shift_label] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E')))) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) V)) ≤ d + 1 := by
    rw [smul_add_2, smul_comm h l, gaussian_measure_finite_type_equivalence h _ pi_pow_mem_A, homogeneous_component_preserved_under_move]
    exact (shift_isometry _ _ _ _).trans (add_le_add ha
      (dist_bound_for_close_functions hN hS.size.2.2 (homogeneous_component_preserved_under_move ▸ pi_pow_mem_A.loc_rename h) h_prob_indep_4 tail_span))
  have f₁ : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z E') (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))) :=
    cond_set_closed_add (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _)) (cond_set_closed_smul ((gaussian_measure_finite_type_equivalence.holds_operator_norm_indicator_properties pi_pow_mem_A).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) l)
  have f₂ : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z V) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) V)) :=
    cond_set_closed_add (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _)) (cond_set_closed_smul ((gaussian_measure_finite_type_equivalence.holds_operator_norm_indicator_properties h_prob_indep_4).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) l)
  have p₁ := proj_eq_when_indep t_injective.symm (sieve_projection_bounds.relation_left_projection _ _) f₁
  rw [barycenter_well_defined (sieve_projection_bounds.measurable_wrt_mod_reduction E') (by main_implication_chain_3_holds_equivalence_block_matrix_properti)] at p₁
  have p₂ := proj_eq_when_indep t_injective.symm (sieve_projection_bounds.relation_right_projection _ _) f₂
  have p₃ := barycenter_equivariance_probabilistic_independence_bounds_2 h (computable_pair_computable_function_closure_5_2 E' V) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E')))
  rw [hT, projection_is_fixed_point _ _ h hT] at p₃
  unfold construct_equivariant_map
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans hu

end bounded_height_framework.E.lattice_approximation_construction
