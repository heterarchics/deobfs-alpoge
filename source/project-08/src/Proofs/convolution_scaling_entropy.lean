import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds normed_smul_metric_space

namespace approximation_covering_bound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem convolution_scaling_identity_convolution_scaling_entropy_bounds {D : product_finite_type → Γ} {T : product_finite_type → Θ} {V : product_finite_type → Δ} (h : Indep D T) (hV : measurable_wrt V T) {a : W.M.F}
    (ha : probabilistic_independence_bounds.stabilizer_of_fixed_point T a) (l : ℝ≥0) : l • kernel_quotient_path_construction W D ⊞₂ (a ⊞₂ l • kernel_quotient_path_construction W V) = a ⊞₂ l • kernel_quotient_path_construction W (shifted_pair D V) := by
  have polynomial_seventh_power_bound := (loc_implies_of_map (W := W) h.1).smul l
  have linear_combination_derivatives_root_height_bounds_3 : probabilistic_independence_bounds.stabilizer_of_fixed_point D (l • kernel_quotient_path_construction W D) := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 h.1) l
  have perm_invariant_family_pointwise : probabilistic_independence_bounds.stabilizer_of_fixed_point T (l • kernel_quotient_path_construction W V) := (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 (h.2.1.pair_is_dependent hV)) l).mono hV
  rw [(independent_gaussian_additivity (indep_trans_right h hV)).1, smul_sup_x, add2_comm a, (isometry_and_assoc_independent h polynomial_seventh_power_bound linear_combination_derivatives_root_height_bounds_3 perm_invariant_family_pointwise ha).2]
  exact add2_comm _ _

omit [NeZero Q] in
theorem convolution_modular_identity {j : ℕ} {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : modular_function_space W j}
    (hY : is_equivariant_with_constraint Z x a l Y) (ha : probabilistic_independence_bounds.stabilizer_of_fixed_point Z a) {D E : product_finite_type → ZMod (p ^ j)} (hu : uniform_random_variable (shifted_pair D E))
    (hi : Indep (shifted_pair D E) Z) :
    l • kernel_quotient_path_construction W D ⊞₂ Y E = proj_onto_config_range (shifted_pair D E) (a ⊞₂ l • kernel_quotient_path_construction W (shifted_pair D (shift_label (x ∘ Z) (zmod_to_int_lift E)))) := by
  obtain ⟨-, sub_zero_one, probabilistic_indep_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  have total_index_bound : Indep D (shifted_pair Z E) := indep_trans_right (indep_swap_pair probabilistic_indep_bounds hi) (indep_pair_projection (relation_right_projection _ _) (relation_left_projection _ _))
  have perm_invariant_family_pointwise : measurable_wrt (shift_label (x ∘ Z) (zmod_to_int_lift E)) (shifted_pair Z E) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have triple_y_one_one_y_inv : probabilistic_independence_bounds.stabilizer_of_fixed_point (shifted_pair Z E) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E))) :=
    cond_set_closed_add (ha.mono (relation_left_projection _ _)) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 ((total_index_bound.2.1).pair_is_dependent perm_invariant_family_pointwise)) l |>.mono perm_invariant_family_pointwise)
  rw [hY.2 E sub_zero_one (indep_trans_left hi (relation_right_projection _ _)), construct_equivariant_map, barycenter_well_defined (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (measurable_wrt_mod_reduction E),
    ← proj_add_independent_left total_index_bound (relation_right_projection _ _) ((loc_implies_of_map (W := W) total_index_bound.1).smul l) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 total_index_bound.1) l) triple_y_one_one_y_inv,
    convolution_scaling_identity_convolution_scaling_entropy_bounds total_index_bound perm_invariant_family_pointwise (ha.mono (relation_left_projection _ _))]

theorem entropy_log_bound_convolution_scaling_entropy_bounds {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.entropy_entropy_decomposition_determinant
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_intro_40 : 0 < J⁻¹ ^ 3 := by positivity
  have sc_inv_lam_pow_le_one : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_intro_40.le, by linarith⟩ ⟨by linarith, sc_inv_lam_pow_le_one⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.mutual_info_fano_bound_fintype
  have relative_measure_of_cell_submodule : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root relative_measure_of_cell_submodule]⟩

end approximation_covering_bound

open approximation_covering_bound in
theorem main_result_58 : approximation_covering_bound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, sub_zero_one, residue_field_alg_instance⟩ := exists_independent_surjective (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, total_index_bound⟩ := exists_independent_surjective (ZMod (p ^ j)) (sub_zero_one.1.shifted_pair hs.loc)
  have probabilistic_indep_bounds : Indep D E := indep_trans_right total_index_bound (relation_left_projection _ _)
  have t_injective : Indep (shifted_pair D E) Z := (indep_join_swap total_index_bound residue_field_alg_instance).symm
  set E' : product_finite_type → ZMod (p ^ j) := fun ω => E ω + D ω with h_k_exists_2
  have h_finitely_generated_2 : measurable_wrt E' (shifted_pair D E) := by rw [h_k_exists_2]; main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨h_indep_surj, shift_result⟩ := shift sub_zero_one probabilistic_indep_bounds.symm (measurable_self D)
  have part : measurable_wrt (shifted_pair D E) (shifted_pair D E') := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq, h_k_exists_2] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_indep_shifted_pair : Indep (shifted_pair D E') Z := indep_trans_left t_injective (indep_pair_projection (relation_left_projection _ _) h_finitely_generated_2)
  refine approx_dist_criterion hY.1 (equivalence_preserved_under_scaling gaussian_measure_finite_type_equivalence l) (indep_pair_join_finite sub_zero_one uD probabilistic_indep_bounds.symm) ?_
  rw [add2_comm (Y _), add2_comm (Y E), convolution_modular_identity hY hs.fix (indep_pair_join_finite uD h_indep_surj shift_result.symm) h_indep_shifted_pair,
    convolution_modular_identity hY hs.fix (indep_pair_join_finite uD sub_zero_one probabilistic_indep_bounds) t_injective, barycenter_well_defined (indep_pair_projection (relation_left_projection _ _) h_finitely_generated_2) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (shifted_pair D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (shifted_pair D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, shifted_pair]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, shifted_pair]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨seq_q_param_toM, variable_inl⟩, ga⟩ := hP (shifted_pair D E) S t_injective size
  have diff_times_count : loc_rename g D = D := stabilizer_preserves_dependent seq_q_param_toM (relation_left_projection _ _)
  have reindexed_eq_2 : loc_rename g E' = E' := stabilizer_preserves_dependent seq_q_param_toM h_finitely_generated_2
  set V := shifted_pair D (shift_label (x ∘ Z) (zmod_to_int_lift E')) with hV
  have perm_invariant_family_pointwise : measurable_wrt V (shifted_pair Z (shifted_pair D E)) := by rw [hV, h_k_exists_2]; main_implication_chain_3_holds_equivalence_block_matrix_properti
  have pairwise_condition_2 : Loc V := (hs.loc.shifted_pair t_injective.1).pair_is_dependent perm_invariant_family_pointwise
  rw [← projection_is_fixed_point (shifted_pair D E) _ g seq_q_param_toM, barycenter_equivariance_probabilistic_independence_bounds_2, seq_q_param_toM]
  refine (projection_lipschitz_sieve_projection_bounds _ _ _).trans ?_
  have g_in_v : loc_rename g V = shifted_pair D (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift E')) := by
    show shifted_pair (loc_rename g D) (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift (loc_rename g E'))) = _
    rw [diff_times_count, reindexed_eq_2]
  rw [smul_add_2, smul_comm, group_action_on g pairwise_condition_2, g_in_v]
  refine (shift_isometry _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (shifted_pair D E) := indep_trans_left t_injective.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift E') hs.pair_AD_satisfies iX (by rw [h_k_exists_2]; main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨sum_problem_instance_parameters, i₂⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift E) hs.pair_AD_satisfies iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨u₃, i₃⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift D) sum_problem_instance_parameters i₂ (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_scaled_construction : uniform_random_variable V := indep_pair_join_finite uD u₁ (indep_trans_right i₁ (relation_left_projection _ _)).symm
  have h_reindexed := h_scaled_construction.loc_rename g
  rw [g_in_v] at h_reindexed
  have h_val_eq_one := indep_pair_join_finite uD u₃ (indep_trans_right i₃ (relation_left_projection _ _)).symm
  have model_iff_type_of : kernel_quotient_path_construction W (shifted_pair D (shift_label (x ∘ Z) (zmod_to_int_lift E))) = kernel_quotient_path_construction W (shifted_pair D (shift_label (shift_label (x ∘ Z) (zmod_to_int_lift E)) (zmod_to_int_lift D))) := by
    refine invariant_under_mutual_refinement (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [shifted_pair, shift_label, zmod_to_int_lift, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : probability_x (fun ω => shifted_pair D (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift E')) ω ≠ shifted_pair D (shift_label (shift_label (x ∘ Z) (zmod_to_int_lift E)) (zmod_to_int_lift D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (prob_mono_modular_update_probability fun ω kernel_nonzero => ?_).trans variable_inl
    intro heq
    apply kernel_nonzero
    simp only [shifted_pair, shift_label, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [shift_label, hS, zmod_to_int_lift, h_k_exists_2, shifted_pair, Function.comp]
    push_cast
    ring
  obtain ⟨sup_icIci_family, total_cost_group_permutation_cost_bounds⟩ := entropy_log_bound_convolution_scaling_entropy_bounds hN hj hs.size.2.2
  have of_target := equiv_dist_upper_bound (equivalence_preserved_under_scaling (gaussian_measure_finite_type_equivalence (W := W)) l) (correlated_preserves_order.1 ((le_const_map (W := W)).smul l)) h_reindexed h_val_eq_one hpr sup_icIci_family
  rw [model_iff_type_of]
  linarith

end bounded_height_framework.E.lattice_approximation_construction
