import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds normed_smul_metric_space

namespace approximation_covering_bound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem add_linear_combination {D : saturation_set → Γ} {T : saturation_set → Θ} {V : saturation_set → Δ} (h : Indep D T) (hV : measurable_wrt V T) {a : W.M.F}
    (ha : probabilistic_independence_bounds.stabilizer_of_coloring T a) (l : ℝ≥0) : l • gamma_condition W D ⊞₂ (a ⊞₂ l • gamma_condition W V) = a ⊞₂ l • gamma_condition W (pair_height_add D V) := by
  have bound_on_exponential_expression := (loc_implies_of_construction (W := W) h.1).smul l
  have weighted_derivative_combination : probabilistic_independence_bounds.stabilizer_of_coloring D (l • gamma_condition W D) := measurable_smul_closed (W_Z_satisfies_predicate h.1) l
  have perm_invariant_family_pointwise : probabilistic_independence_bounds.stabilizer_of_coloring T (l • gamma_condition W V) := (measurable_smul_closed (W_Z_satisfies_predicate (h.2.1.pair_relation_base hV)) l).mono hV
  rw [(indep_pair_map_add_and_orthogonal (indep_of_measurable_left h hV)).1, box_equivariant, op_commutativity a, (dist_add_indep_eq h bound_on_exponential_expression weighted_derivative_combination perm_invariant_family_pointwise ha).2]
  exact op_commutativity _ _

omit [NeZero Q] in
theorem convolution_modular_identity {j : ℕ} {Z : saturation_set → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : divisibility_structure W j}
    (hY : is_equivariant_with_constraint Z x a l Y) (ha : probabilistic_independence_bounds.stabilizer_of_coloring Z a) {D E : saturation_set → ZMod (p ^ j)} (hu : proper_analytic_action_data (pair_height_add D E))
    (hi : Indep (pair_height_add D E) Z) :
    l • gamma_condition W D ⊞₂ Y E = preserves_truncation (pair_height_add D E) (a ⊞₂ l • gamma_condition W (pair_height_add D (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E)))) := by
  obtain ⟨-, sub_zero_one, probabilistic_indep_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have total_index_bound : Indep D (pair_height_add Z E) := indep_of_measurable_left (indep_of_finite_family probabilistic_indep_bounds hi) (indep_pair_transitivity (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _))
  have perm_invariant_family_pointwise : measurable_wrt (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E)) (pair_height_add Z E) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have triple_y_one_one_y_inv : probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add Z E) (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E))) :=
    predicate_closed_under_addition_sieve_projection_bounds (ha.mono (array_satisfies_property_with_shift _ _)) (measurable_smul_closed (W_Z_satisfies_predicate ((total_index_bound.2.1).pair_relation_base perm_invariant_family_pointwise)) l |>.mono perm_invariant_family_pointwise)
  rw [hY.2 E sub_zero_one (indep_of_measurable_right hi (Z_satisfies_property_with_shift _ _)), construct_equivariant_map, barycenter_eq_of_equivalent (by main_implication_chain_3_holds_equivalence_block_matrix_properties) (zmod_lift_measurable E),
    ← projection_commutes_with_addition total_index_bound (Z_satisfies_property_with_shift _ _) ((loc_implies_of_construction (W := W) total_index_bound.1).smul l) (measurable_smul_closed (W_Z_satisfies_predicate total_index_bound.1) l) triple_y_one_one_y_inv,
    add_linear_combination total_index_bound perm_invariant_family_pointwise (ha.mono (array_satisfies_property_with_shift _ _))]

theorem bin_entropy_linear_bound_equidistribution_zeta_properties_3 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : good_parameters_structure_diophantine_approximation_parameters p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.matrix_eq_entrywise
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_intro_56 : 0 < J⁻¹ ^ 3 := by positivity
  have sc_inv_lam_pow_le_one : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_intro_56.le, by linarith⟩ ⟨by linarith, sc_inv_lam_pow_le_one⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.mutual_info_fano_fintype
  have p_adic_prime_nonzero : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root p_adic_prime_nonzero]⟩

end approximation_covering_bound

open approximation_covering_bound in
theorem main_result_93 : approximation_covering_bound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, sub_zero_one, residue_field_alg_instance⟩ := integer_module_rank_bound (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, total_index_bound⟩ := integer_module_rank_bound (ZMod (p ^ j)) (sub_zero_one.1.pair_height_add hs.loc)
  have probabilistic_indep_bounds : Indep D E := indep_of_measurable_left total_index_bound (array_satisfies_property_with_shift _ _)
  have t_injective : Indep (pair_height_add D E) Z := (indep_pair_swap_sieve_projection_bounds total_index_bound residue_field_alg_instance).symm
  set E' : saturation_set → ZMod (p ^ j) := fun ω => E ω + D ω with h_k_exists_3
  have h_finitely_generated_2 : measurable_wrt E' (pair_height_add D E) := by rw [h_k_exists_3]; main_implication_chain_3_holds_equivalence_block_matrix_properties
  obtain ⟨h_indep_surj, shift_result_2⟩ := shift sub_zero_one probabilistic_indep_bounds.symm (Z_independent_of_itself D)
  have part : measurable_wrt (pair_height_add D E) (pair_height_add D E') := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq, h_k_exists_3] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_indep_shifted_pair_3 : Indep (pair_height_add D E') Z := indep_of_measurable_right t_injective (indep_pair_transitivity (array_satisfies_property_with_shift _ _) h_finitely_generated_2)
  refine equiv_dist_bound_under_addition hY.1 (equivariant_smul_preserves_equivariance W_is_equiv l) (lin_indep_pair_nonzero sub_zero_one uD probabilistic_indep_bounds.symm) ?_
  rw [op_commutativity (Y _), op_commutativity (Y E), convolution_modular_identity hY hs.fix (lin_indep_pair_nonzero uD h_indep_surj shift_result_2.symm) h_indep_shifted_pair_3,
    convolution_modular_identity hY hs.fix (lin_indep_pair_nonzero uD sub_zero_one probabilistic_indep_bounds) t_injective, barycenter_eq_of_equivalent (indep_pair_transitivity (array_satisfies_property_with_shift _ _) h_finitely_generated_2) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (pair_height_add D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (pair_height_add D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, pair_height_add]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, pair_height_add]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨seq_q_param_toM, variable_inl⟩, ga⟩ := hP (pair_height_add D E) S t_injective size
  have diff_times_count : loc_action g D = D := stabilizer_preserves_compatible seq_q_param_toM (array_satisfies_property_with_shift _ _)
  have reindexed_eq_2 : loc_action g E' = E' := stabilizer_preserves_compatible seq_q_param_toM h_finitely_generated_2
  set V := pair_height_add D (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E')) with hV
  have perm_invariant_family_pointwise : measurable_wrt V (pair_height_add Z (pair_height_add D E)) := by rw [hV, h_k_exists_3]; main_implication_chain_3_holds_equivalence_block_matrix_properties
  have pairwise_condition : Loc V := (hs.loc.pair_height_add t_injective.1).pair_relation_base perm_invariant_family_pointwise
  rw [← holds_for_shifted (pair_height_add D E) _ g seq_q_param_toM, barycenter_equivariance_probabilistic_independence_bounds_3, seq_q_param_toM]
  refine (conditional_expectation_is_contraction _ _ _).trans ?_
  have g_in_v : loc_action g V = pair_height_add D (coprimality_of_Z_up (loc_action g (x ∘ Z)) (inv_apply_2 E')) := by
    show pair_height_add (loc_action g D) (coprimality_of_Z_up (loc_action g (x ∘ Z)) (inv_apply_2 (loc_action g E'))) = _
    rw [diff_times_count, reindexed_eq_2]
  rw [smul_add_distributive, smul_comm, W_equivariance g pairwise_condition, g_in_v]
  refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (pair_height_add D E) := indep_of_measurable_right t_injective.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 E') hs.equiv_extension_preserves_injectivity iX (by rw [h_k_exists_3]; main_implication_chain_3_holds_equivalence_block_matrix_properties)
  obtain ⟨sum_problem_instance_parameters, i₂⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 E) hs.equiv_extension_preserves_injectivity iX (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  obtain ⟨u₃, i₃⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 D) sum_problem_instance_parameters i₂ (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_scaled_construction : proper_analytic_action_data V := lin_indep_pair_nonzero uD u₁ (indep_of_measurable_left i₁ (array_satisfies_property_with_shift _ _)).symm
  have h_reindexed := h_scaled_construction.loc_action g
  rw [g_in_v] at h_reindexed
  have h_val_eq_one := lin_indep_pair_nonzero uD u₃ (indep_of_measurable_left i₃ (array_satisfies_property_with_shift _ _)).symm
  have joint_condition_transfer : gamma_condition W (pair_height_add D (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E))) = gamma_condition W (pair_height_add D (coprimality_of_Z_up (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E)) (inv_apply_2 D))) := by
    refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [pair_height_add, coprimality_of_Z_up, inv_apply_2, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : probability_x (fun ω => pair_height_add D (coprimality_of_Z_up (loc_action g (x ∘ Z)) (inv_apply_2 E')) ω ≠ pair_height_add D (coprimality_of_Z_up (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E)) (inv_apply_2 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero => ?_).trans variable_inl
    intro heq
    apply kernel_nonzero
    simp only [pair_height_add, coprimality_of_Z_up, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [coprimality_of_Z_up, hS, inv_apply_2, h_k_exists_3, pair_height_add, Function.comp]
    push_cast
    ring
  obtain ⟨unit_factor_two, score_function⟩ := bin_entropy_linear_bound_equidistribution_zeta_properties_3 hN hj hs.size.2.2
  have Z_satisfies_relation := equiv_distance_entropy_bound (equivariant_smul_preserves_equivariance (W_is_equiv (W := W)) l) (iff_not_succ.1 ((le_constant_map (W := W)).smul l)) h_reindexed h_val_eq_one hpr unit_factor_two
  rw [joint_condition_transfer]
  linarith

end bounded_height_framework.E.lattice_approximation_construction
