import Proofs.lattice_approximation_construction_2
import Proofs.projection_lipschitz_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

private theorem bound_on_under_hE {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J) (hj : j ≤ n)
    {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : norm_from_origin (kernel_quotient_path_construction W E) ≤ t := by
  refine (equiv_map_norm_bound equiv_const_map le_const_map hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.entropy_of_map.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.entropy_of_map.1)

private theorem distance_bound_between_values {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : product_finite_type → ZMod (p ^ j) × ZMod Q} (hU : uniform_random_variable U) (hU' : uniform_random_variable U')
    (hpr : probability_x (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (kernel_quotient_path_construction W U) (kernel_quotient_path_construction W U') ≤ 1 := by
  obtain ⟨h_p_divides, h4, htJ⟩ := hN.entropy_of_map
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have g_nonzero_tau : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) left_kernel_of_one_minus_eps
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have of_target := equiv_dist_upper_bound (x := kernel_quotient_path_construction W) gaussian_measure_finite_type_equivalence (sieve_projection_bounds.le_relation_trivial_bound le_const_map) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have entropy_of_map : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨g_nonzero_tau, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card g_nonzero_tau])
  have mutual_info_fano_bound_fintype := hN.mutual_info_fano_bound_fintype
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (kernel_quotient_path_construction W U) (kernel_quotient_path_construction W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (of_target.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem sum_type_reassoc {j : ℕ} {Δ Γ : Type} {q : modular_function_space W j} (hq : eqv_and_measurable_structure q) (l : ℝ≥0) {A B : product_finite_type → ZMod (p ^ j)}
    {K : product_finite_type → Δ} {V : product_finite_type → Γ} (hAB : uniform_random_variable (computable_pair_computable_function_closure_5_2 A B)) (hK : Indep (computable_pair_computable_function_closure_5_2 A B) K) (hV : measurable_wrt V K) {a : W.M.F}
    (ha : stabilizer_of_fixed_point K a) : (q B ⊞₂ l • kernel_quotient_path_construction W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • kernel_quotient_path_construction W V) =
      (q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) V) := by
  obtain ⟨pi_pow_mem_A, h_prob_indep_4, h_prob_indep_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hAB
  obtain ⟨uS, algebra_map_to_quotient⟩ := sieve_projection_bounds.shift pi_pow_mem_A h_prob_indep_2 (sieve_projection_bounds.measurable_self B)
  have hK' : Indep (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) B) K := hK.mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (sieve_projection_bounds.measurable_self K)
  have pairwise_condition_2 : Loc V := hK.2.1.pair_is_dependent hV
  rw [add2_comm (q B) (l • kernel_quotient_path_construction W _), add2_comm a (l • kernel_quotient_path_construction W V),
    indep_addition_commute algebra_map_to_quotient hK' ((loc_implies_of_map uS.1).smul l) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 uS.1) l) (hq.phi_satisfies_property B h_prob_indep_4) (hq.eqv.holds_operator_norm_indicator_properties h_prob_indep_4)
      (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 pairwise_condition_2).mono hV) l) ha, ← smul_sup_x, ← (independent_gaussian_additivity (hK'.mono (sieve_projection_bounds.relation_left_projection _ _) hV)).1]

theorem scaled_approximation_distance_bound_lattice_approximation_construction_2 : scaled_approximation_distance_bound_lattice_approximation_construction_3 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ ext_implies_cohomological_dimension_growth_bound hm hH hν
  have morphism_evaluation_at_points : Loc Z := hS.loc
  obtain ⟨E, sub_zero_one, residue_field_alg_instance⟩ := exists_independent_surjective (ZMod (p ^ j)) morphism_evaluation_at_points
  obtain ⟨U, scaled_composite_construction, iU⟩ := exists_independent_surjective (ZMod (p ^ j) × ZMod (p ^ j)) (sub_zero_one.1.computable_pair_computable_function_closure_5_2 morphism_evaluation_at_points)
  obtain ⟨A, B, rfl⟩ : ∃ A B : product_finite_type → ZMod (p ^ j), U = computable_pair_computable_function_closure_5_2 A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨pi_pow_mem_A, h_prob_indep_4, h_prob_indep_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 scaled_composite_construction
  obtain ⟨theta_function_evaluation_at_scaled_point, h_sieve_bound⟩ := sieve_projection_bounds.shift pi_pow_mem_A h_prob_indep_2 (sieve_projection_bounds.measurable_self B)
  obtain ⟨shift_assoc_witness, h_surj_4⟩ := iU.shift_assoc residue_field_alg_instance
  have h_indep_shifted_3 : Indep (computable_pair_computable_function_closure_5_2 A B) Z := iU.mono (sieve_projection_bounds.measurable_self _) (sieve_projection_bounds.relation_right_projection E Z)
  obtain ⟨block_determinant_construction, residue_field_alg_inst⟩ := sieve_projection_bounds.shift (f := A) sub_zero_one h_surj_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_shifted_4 : Indep (computable_pair_computable_function_closure_5_2 A B) (computable_pair_computable_function_closure_5_2 Z fun ω => E ω + A ω) :=
    (residue_field_alg_inst.shift_assoc h_indep_shifted_3).2.mono (sieve_projection_bounds.measurable_self _) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_shifted : Indep (computable_pair_computable_function_closure_5_2 A B) (computable_pair_computable_function_closure_5_2 Z E) := iU.mono (sieve_projection_bounds.measurable_self _) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_12 : Indep (fun ω => E ω + A ω) Z := residue_field_alg_inst.mono (sieve_projection_bounds.measurable_self _) (sieve_projection_bounds.relation_right_projection _ _)
  have h_proper_analytic_data : uniform_random_variable (computable_pair_computable_function_closure_5_2 E A) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨sub_zero_one, pi_pow_mem_A, (iU.mono (sieve_projection_bounds.relation_left_projection A B) (sieve_projection_bounds.relation_left_projection E Z)).symm⟩
  have h_one_le_rho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.entropy_of_map.2.1]
  set off_diag_param := q B ⊞₂ l • kernel_quotient_path_construction W (fun ω => A ω + B ω)
  have fx : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 A B) off_diag_param :=
    cond_set_closed_add ((hq.eqv.holds_operator_norm_indicator_properties h_prob_indep_4).mono (sieve_projection_bounds.relation_right_projection _ _)) (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 theta_function_evaluation_at_scaled_point.1).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) l)
  have iterate_99 : is_nonpositive_on_special_set off_diag_param :=
    (norm_and_null_independent_shift h_sieve_bound.symm (hq.phi_satisfies_property B h_prob_indep_4) (hq.eqv.holds_operator_norm_indicator_properties h_prob_indep_4) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 theta_function_evaluation_at_scaled_point.1) l)).2 ((loc_implies_of_map theta_function_evaluation_at_scaled_point.1).smul l)
  have hD : norm_from_origin off_diag_param ≤ 3 * ρ * l * t := by
    have h₁ := ext_implies_cohomological_dimension_growth_bound B h_prob_indep_4
    have h₂ := bound_on_under_hE (W := W) hN hj theta_function_evaluation_at_scaled_point
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (norm_subadditive_sieve_projection_bounds _ _).trans ?_
    rw [norm_smul_normed_cone_structure]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_one_le_rho (mul_nonneg hl ht)]
  have membership_predicate_from_set_family : closed_under W l q A = proj_onto_config_range A off_diag_param := equals_shift hq.eqv l scaled_composite_construction
  have key : ∀ {E' : product_finite_type → ZMod (p ^ j)}, uniform_random_variable E' → Indep E' Z → Indep (computable_pair_computable_function_closure_5_2 A B) (computable_pair_computable_function_closure_5_2 Z E') →
      dist (proj_onto_config_range (computable_pair_computable_function_closure_5_2 A E') (off_diag_param ⊞₂ (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))))) (closed_under W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have perm_invariant_family_pointwise : measurable_wrt (shift_label (x ∘ Z) (zmod_to_int_lift E')) (computable_pair_computable_function_closure_5_2 Z E') := by main_implication_chain_3_holds_equivalence_block_matrix_properti
    have hy : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z E') (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))) :=
      cond_set_closed_add (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _)) (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 ((morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 u'.1).pair_is_dependent perm_invariant_family_pointwise)).mono perm_invariant_family_pointwise) l)
    have ye : Y E' = proj_onto_config_range E' (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))) := by
      rw [hY.2 E' u' i', construct_equivariant_map, barycenter_well_defined (fun ω ω' e => by simp [zmod_to_int_lift, e]) (sieve_projection_bounds.measurable_wrt_mod_reduction E')]
    have := sieve_projection_bounds.indep_addition_approx_dist h' (sieve_projection_bounds.relation_left_projection A B) (sieve_projection_bounds.relation_right_projection Z E') fx hy iterate_99 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← membership_predicate_from_set_family]; exact hm.phi_satisfies_property A pi_pow_mem_A) hD (by rw [← ye]; exact hν E' u')
    rwa [← membership_predicate_from_set_family, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have local_smoothness : ∀ ω, |(S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := sieve_projection_bounds.int_lift_le_q (fun ω => A ω + B ω) ω
    have h₂ := sieve_projection_bounds.int_lift_le_q E ω
    have h₃ := sieve_projection_bounds.int_lift_le_q (fun ω => E ω + A ω) ω
    have h₄ := sieve_projection_bounds.int_lift_nonneg (fun ω => A ω + B ω) ω
    have h₅ := sieve_projection_bounds.int_lift_nonneg E ω
    have h₆ := sieve_projection_bounds.int_lift_nonneg (fun ω => E ω + A ω) ω
    have e : (S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) : ℝ) = zmod_to_int_lift (fun ω => A ω + B ω) ω + zmod_to_int_lift E ω - zmod_to_int_lift (fun ω => E ω + A ω) ω := by
      simp [S, computable_pair_computable_function_closure_5_2, zmod_to_int_lift]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : int_to_zmod_reduction (p ^ j) (S ∘ (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E)) = B := funext fun ω => by
    simp only [int_to_zmod_reduction, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨seq_q_param_toM, variable_inl⟩, kernel_induced_distance⟩ := hH (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) S shift_assoc_witness local_smoothness (by rw [hrs]; exact h_prob_indep_4)
  rw [hrs] at kernel_induced_distance
  have h_reindexed_eq_3 : ∀ {Γ' : Type} {V : product_finite_type → Γ'}, measurable_wrt V (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) → loc_rename g V = V := fun hV => stabilizer_preserves_dependent seq_q_param_toM hV
  have bound_q_P : loc_rename g A = A := h_reindexed_eq_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have block_count_with_ceil : loc_rename g B = B := h_reindexed_eq_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have next_n_formula : loc_rename g E = E := h_reindexed_eq_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have indep_shifted_pair_4 : Indep (x ∘ Z) (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) := shift_assoc_witness.symm.mono (fun ω ω' e => by simp [e]) (sieve_projection_bounds.measurable_self _)
  obtain ⟨u₁, i₁⟩ := sieve_projection_bounds.mod_shift_preserves_independence (V := zmod_to_int_lift fun ω => E ω + A ω) hS.pair_AD_satisfies indep_shifted_pair_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨u₃, i₃⟩ :=
    sieve_projection_bounds.mod_shift_preserves_independence (V := fun ω => S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) hS.pair_AD_satisfies indep_shifted_pair_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have hC : measurable_wrt (fun ω => A ω + B ω) (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have h_shifted_action_data : uniform_random_variable (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω))) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨theta_function_evaluation_at_scaled_point, u₁, (i₁.mono (sieve_projection_bounds.measurable_self _) hC).symm⟩
  have h_proper_analytic : uniform_random_variable (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) fun ω => S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω)) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨theta_function_evaluation_at_scaled_point, u₃, (i₃.mono (sieve_projection_bounds.measurable_self _) hC).symm⟩
  have hg₁ : loc_rename g (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω))) =
      computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift fun ω => E ω + A ω)) := by
    show computable_pair_computable_function_closure_5_2 (fun ω => loc_rename g A ω + loc_rename g B ω) (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift fun ω => loc_rename g E ω + loc_rename g A ω)) = _
    rw [bound_q_P, block_count_with_ceil, next_n_formula]
  have tail_span : (l : ℝ) * dist (kernel_quotient_path_construction W (loc_rename g (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))))
      (kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) fun ω => S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine distance_bound_between_values hN hj hS.size.2.2 (h_shifted_action_data.loc_rename g) h_proper_analytic ?_
    rw [hg₁]
    refine (sieve_projection_bounds.prob_mono_modular_update_probability fun ω kernel_nonzero e => kernel_nonzero (Prod.ext rfl ?_)).trans variable_inl
    show loc_rename g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [shift_label, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, shift_label (x ∘ Z) (fun ω => S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω =
      shift_label (x ∘ Z) (zmod_to_int_lift E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [shift_label, S, computable_pair_computable_function_closure_5_2, zmod_to_int_lift]
    push_cast
    ring
  have lift_upper_half_plane : kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) fun ω => S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω)) =
      kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift E))) := by
    refine invariant_under_mutual_refinement (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : shift_label (x ∘ Z) (zmod_to_int_lift E) ω = shift_label (x ∘ Z) (zmod_to_int_lift E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show shift_label (x ∘ Z) (fun ω => S (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω =
          shift_label (x ∘ Z) (fun ω => S (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : shift_label (x ∘ Z) (fun ω => S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω =
          shift_label (x ∘ Z) (fun ω => S ((computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have prod_X_over_list : g • ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • kernel_quotient_path_construction W (loc_rename g (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))) := by
    rw [smul_add_2, smul_add_2, (hq.eqv.holds_operator_norm_indicator_properties h_prob_indep_4) g block_count_with_ceil, smul_comm, group_action_on g h_shifted_action_data.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift E)))) ≤ d + 1 := by
    rw [prod_X_over_list, ← lift_upper_half_plane]
    refine (shift_isometry _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [add2_comm (q B), add2_comm (q B)]
      exact kernel_induced_distance
    · rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
      exact tail_span
  have k₁ := key block_determinant_construction h_indep_12 h_indep_shifted_4
  have k₂ := key sub_zero_one residue_field_alg_instance h_indep_shifted
  rw [sum_type_reassoc hq l scaled_composite_construction h_indep_shifted_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _)),
    barycenter_well_defined (Z' := computable_pair_computable_function_closure_5_2 A E) (fun ω ω' e => by
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [sum_type_reassoc hq l scaled_composite_construction h_indep_shifted (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _))] at k₂
  have automorphism_fixes_i_psi := projection_is_fixed_point (computable_pair_computable_function_closure_5_2 A E)
    ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))) g (h_reindexed_eq_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti))
  rw [barycenter_equivariance_probabilistic_independence_bounds_2, h_reindexed_eq_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)] at automorphism_fixes_i_psi
  have mid := (projection_lipschitz_sieve_projection_bounds (computable_pair_computable_function_closure_5_2 A E) _ _).trans move
  rw [automorphism_fixes_i_psi] at mid
  refine approx_dist_criterion hY.1 (is_equivariant hq.eqv l) h_proper_analytic_data ?_
  rw [add2_comm (Y _), add2_comm (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (closed_under W l q A ⊞₂ Y fun ω => E ω + A ω)
    (proj_onto_config_range (computable_pair_computable_function_closure_5_2 A E) ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))))
    (proj_onto_config_range (computable_pair_computable_function_closure_5_2 A E) ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift E)))))
    (closed_under W l q A ⊞₂ Y E)]

end bounded_height_framework.E.lattice_approximation_construction
