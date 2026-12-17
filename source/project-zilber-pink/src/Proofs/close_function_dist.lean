import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace distance_bound_close_functions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem dist_bound_for_close_functions {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : good_parameters_structure_diophantine_approximation_parameters p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : saturation_set → ZMod Q} (hA : proper_analytic_action_data A) (hB : proper_analytic_action_data B)
    (hAB : probability_x (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • gamma_condition W A) (l • gamma_condition W B) ≤ 1 := by
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith [hN.matrix_eq_entrywise.2.1, hN.matrix_eq_entrywise.2.2]
  have modular_estimates_2 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have g_nonzero_tau : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := equiv_distance_entropy_bound (x := fun E : saturation_set → ZMod Q => l • gamma_condition W E) (equivariant_smul_preserves_equivariance W_is_equiv l) (iff_not_succ.1 (le_constant_map.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.mutual_info_fano_fintype, mul_le_mul_of_nonneg_left hs hl]

end distance_bound_close_functions

open distance_bound_close_functions in
theorem opaque_theorem_4 (h_indep_transform_2 : indep_loc_exists_transform) : distance_bound_close_functions := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V W_to_V_ring_hom hV E sub_zero_one hat
  obtain ⟨g, g_in_v, t_injective⟩ := h_indep_transform_2 W_to_V_ring_hom sub_zero_one.1
  have h_indep_surj : proper_analytic_action_data (loc_action g E) := sub_zero_one.loc_action g
  have h_prob_bound_11 : probability_x (fun ω => loc_action g E ω ≠ real_span_lie _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ real_span_lie (p ^ j) V ω := (sub_zero_one.1.pair_height_add W_to_V_ring_hom.1).pair_relation_base (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
    rw [← g_in_v]
    exact (prob_action_invariant g loc).trans_le hat
  have red : dist (construct_equivariant_map Z x a l V) (Y E) = dist (construct_equivariant_map Z x a l V) (Y (loc_action g E)) := by
    have quadratic_form_expr : g • construct_equivariant_map Z x a l V = construct_equivariant_map Z x a l V := holds_for_shifted V _ g g_in_v
    rw [← hY.1 g E sub_zero_one, ← _root_.dist_smul g, quadratic_form_expr]
  rw [red, hY.2 _ h_indep_surj (sieve_projection_bounds.indep_of_measurable_right t_injective (sieve_projection_bounds.array_satisfies_property_with_shift _ _))]
  clear red hat
  generalize loc_action g E = E' at h_indep_surj h_prob_bound_11 t_injective
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = real_span_lie _ V ω → S (pair_height_add E' V ω) = V ω - inv_apply_2 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_approx_cond_3⟩, ha⟩ := hP (pair_height_add E' V) S t_injective fun ω => by
    have hm := hS.size.1
    have boolean_component_weight := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = real_span_lie _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [inv_apply_2]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - inv_apply_2 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, sieve_projection_bounds.zmod_lift_roundtrip_sieve_projection_bounds, e, real_span_lie, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (pair_height_add E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h_k_exists_3 : loc_action h E' = E' := stabilizer_preserves_compatible hT (sieve_projection_bounds.array_satisfies_property_with_shift _ _)
  have iX : Indep (x ∘ Z) (pair_height_add E' V) := sieve_projection_bounds.indep_of_measurable_right t_injective.symm fun _ _ e => congrArg x e
  obtain ⟨pi_pow_mem_A, -⟩ := sieve_projection_bounds.zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 E') hS.equiv_extension_preserves_injectivity iX (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  obtain ⟨h_prob_indep_16, -⟩ := sieve_projection_bounds.zmod_scaled_shift_preserves_uniform_and_independence (V := V) hS.equiv_extension_preserves_injectivity iX (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have homogeneous_component_preserved_under_move : loc_action h (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E')) = coprimality_of_Z_up (loc_action h (x ∘ Z)) (inv_apply_2 E') := by
    conv_rhs => rw [← h_k_exists_3]
    rfl
  have tail_span : probability_x (fun ω => coprimality_of_Z_up (loc_action h (x ∘ Z)) (inv_apply_2 E') ω ≠ coprimality_of_Z_up (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have left_kernel_of_one_minus_eps : 1 ≤ J := by nlinarith [hN.matrix_eq_entrywise.2.1, hN.matrix_eq_entrywise.2.2]
    have h_t_pow : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps) (by norm_num)
    refine (sieve_projection_bounds.measure_subadditivity_union h_approx_cond_3 h_prob_bound_11 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [coprimality_of_Z_up] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E')))) (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) V)) ≤ d + 1 := by
    rw [smul_add_distributive, smul_comm h l, W_is_equiv h _ pi_pow_mem_A, homogeneous_component_preserved_under_move]
    exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add ha
      (dist_bound_for_close_functions hN hS.size.2.2 (homogeneous_component_preserved_under_move ▸ pi_pow_mem_A.loc_action h) h_prob_indep_16 tail_span))
  have f₁ : stabilizer_of_coloring (pair_height_add Z E') (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E'))) :=
    predicate_closed_under_addition_sieve_projection_bounds (hS.fix.mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _)) (measurable_smul_closed ((W_is_equiv.span_implies pi_pow_mem_A).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) l)
  have f₂ : stabilizer_of_coloring (pair_height_add Z V) (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) V)) :=
    predicate_closed_under_addition_sieve_projection_bounds (hS.fix.mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _)) (measurable_smul_closed ((W_is_equiv.span_implies h_prob_indep_16).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) l)
  have p₁ := projection_coincidence_under_independence t_injective.symm (sieve_projection_bounds.array_satisfies_property_with_shift _ _) f₁
  rw [barycenter_eq_of_equivalent (sieve_projection_bounds.zmod_lift_measurable E') (by main_implication_chain_3_holds_equivalence_block_matrix_properties)] at p₁
  have p₂ := projection_coincidence_under_independence t_injective.symm (sieve_projection_bounds.Z_satisfies_property_with_shift _ _) f₂
  have p₃ := barycenter_equivariance_probabilistic_independence_bounds_3 h (pair_height_add E' V) (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E')))
  rw [hT, holds_for_shifted _ _ h hT] at p₃
  unfold construct_equivariant_map
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (conditional_expectation_is_contraction _ _ _).trans hu

end bounded_height_framework.E.lattice_approximation_construction
