import Proofs.lattice_approximation_construction_2
import Proofs.conditional_expectation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

private theorem bound_on_under_hE {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : good_parameters_structure_diophantine_approximation_parameters p n l θ R t J) (hj : j ≤ n)
    {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : p_adic_norm_formula (gamma_condition W E) ≤ t := by
  refine (le_variance_entropy_bound constant_map_is_equimeasurable le_constant_map hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.matrix_eq_entrywise.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.matrix_eq_entrywise.1)

private theorem distance_bound_between_values {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : good_parameters_structure_diophantine_approximation_parameters p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : saturation_set → ZMod (p ^ j) × ZMod Q} (hU : proper_analytic_action_data U) (hU' : proper_analytic_action_data U')
    (hpr : probability_x (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (gamma_condition W U) (gamma_condition W U') ≤ 1 := by
  obtain ⟨h_p_divides, h4, htJ⟩ := hN.matrix_eq_entrywise
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have g_nonzero_tau : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) left_kernel_of_one_minus_eps
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have Z_satisfies_relation := equiv_distance_entropy_bound (x := gamma_condition W) W_is_equiv (sieve_projection_bounds.le_implies_zero_bound le_constant_map) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have matrix_eq_entrywise : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨g_nonzero_tau, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card g_nonzero_tau])
  have mutual_info_fano_fintype := hN.mutual_info_fano_fintype
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (gamma_condition W U) (gamma_condition W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (Z_satisfies_relation.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem butterfly_exchange_law {j : ℕ} {Δ Γ : Type} {q : divisibility_structure W j} (hq : eqv_and_measurable_structure q) (l : ℝ≥0) {A B : saturation_set → ZMod (p ^ j)}
    {K : saturation_set → Δ} {V : saturation_set → Γ} (hAB : proper_analytic_action_data (pair_height_add A B)) (hK : Indep (pair_height_add A B) K) (hV : measurable_wrt V K) {a : W.M.F}
    (ha : stabilizer_of_coloring K a) : (q B ⊞₂ l • gamma_condition W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • gamma_condition W V) =
      (q B ⊞₂ a) ⊞₂ l • gamma_condition W (pair_height_add (fun ω => A ω + B ω) V) := by
  obtain ⟨pi_pow_mem_A, h_prob_indep_16, h_prob_indep_11⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hAB
  obtain ⟨uS, algebra_map_to_quotient⟩ := sieve_projection_bounds.shift pi_pow_mem_A h_prob_indep_11 (sieve_projection_bounds.Z_independent_of_itself B)
  have hK' : Indep (pair_height_add (fun ω => A ω + B ω) B) K := hK.mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties) (sieve_projection_bounds.Z_independent_of_itself K)
  have pairwise_condition : Loc V := hK.2.1.pair_relation_base hV
  rw [op_commutativity (q B) (l • gamma_condition W _), op_commutativity a (l • gamma_condition W V),
    independent_free_convolution_associativity algebra_map_to_quotient hK' ((loc_implies_of_construction uS.1).smul l) (measurable_smul_closed (W_Z_satisfies_predicate uS.1) l) (hq.valid_implies_well_formed B h_prob_indep_16) (hq.eqv.span_implies h_prob_indep_16)
      (measurable_smul_closed ((W_Z_satisfies_predicate pairwise_condition).mono hV) l) ha, ← box_equivariant, ← (indep_pair_map_add_and_orthogonal (hK'.mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _) hV)).1]

theorem scaled_approximation_distance_bound_lattice_approximation_construction_2 : scaled_approximation_distance_bound_lattice_approximation_construction_3 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ ext_implies_cohomological_dimension_growth_bound hm hH hν
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := hS.loc
  obtain ⟨E, sub_zero_one, residue_field_alg_instance⟩ := integer_module_rank_bound (ZMod (p ^ j)) one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨U, scaled_composite_construction, iU⟩ := integer_module_rank_bound (ZMod (p ^ j) × ZMod (p ^ j)) (sub_zero_one.1.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds)
  obtain ⟨A, B, rfl⟩ : ∃ A B : saturation_set → ZMod (p ^ j), U = pair_height_add A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨pi_pow_mem_A, h_prob_indep_16, h_prob_indep_11⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 scaled_composite_construction
  obtain ⟨complex_span_of_rational_lattice, h_sieve_bound_2⟩ := sieve_projection_bounds.shift pi_pow_mem_A h_prob_indep_11 (sieve_projection_bounds.Z_independent_of_itself B)
  obtain ⟨shift_assoc_witness, h_surj_6⟩ := iU.shift_associativity residue_field_alg_instance
  have h_indep_shifted_10 : Indep (pair_height_add A B) Z := iU.mono (sieve_projection_bounds.Z_independent_of_itself _) (sieve_projection_bounds.Z_satisfies_property_with_shift E Z)
  obtain ⟨block_determinant_construction, residue_field_alg_inst⟩ := sieve_projection_bounds.shift (f := A) sub_zero_one h_surj_6 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_indep_shifted_11 : Indep (pair_height_add A B) (pair_height_add Z fun ω => E ω + A ω) :=
    (residue_field_alg_inst.shift_associativity h_indep_shifted_10).2.mono (sieve_projection_bounds.Z_independent_of_itself _) (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_indep_shifted_2 : Indep (pair_height_add A B) (pair_height_add Z E) := iU.mono (sieve_projection_bounds.Z_independent_of_itself _) (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_indep_25 : Indep (fun ω => E ω + A ω) Z := residue_field_alg_inst.mono (sieve_projection_bounds.Z_independent_of_itself _) (sieve_projection_bounds.Z_satisfies_property_with_shift _ _)
  have h_proper_analytic_data : proper_analytic_action_data (pair_height_add E A) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨sub_zero_one, pi_pow_mem_A, (iU.mono (sieve_projection_bounds.array_satisfies_property_with_shift A B) (sieve_projection_bounds.array_satisfies_property_with_shift E Z)).symm⟩
  have h_one_le_rho_2 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.matrix_eq_entrywise.2.1]
  set off_diag_param := q B ⊞₂ l • gamma_condition W (fun ω => A ω + B ω)
  have fx : stabilizer_of_coloring (pair_height_add A B) off_diag_param :=
    predicate_closed_under_addition_sieve_projection_bounds ((hq.eqv.span_implies h_prob_indep_16).mono (sieve_projection_bounds.Z_satisfies_property_with_shift _ _)) (measurable_smul_closed ((W_Z_satisfies_predicate complex_span_of_rational_lattice.1).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) l)
  have iterate_99 : is_nonpositive_on_special_set off_diag_param :=
    (indep_box_projection_eq h_sieve_bound_2.symm (hq.valid_implies_well_formed B h_prob_indep_16) (hq.eqv.span_implies h_prob_indep_16) (measurable_smul_closed (W_Z_satisfies_predicate complex_span_of_rational_lattice.1) l)).2 ((loc_implies_of_construction complex_span_of_rational_lattice.1).smul l)
  have hD : p_adic_norm_formula off_diag_param ≤ 3 * ρ * l * t := by
    have h₁ := ext_implies_cohomological_dimension_growth_bound B h_prob_indep_16
    have h₂ := bound_on_under_hE (W := W) hN hj complex_span_of_rational_lattice
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (add_subadditive_norm _ _).trans ?_
    rw [norm_smul_nnreal]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_one_le_rho_2 (mul_nonneg hl ht)]
  have spectral_sum_mul_e : meet_ladder W l q A = preserves_truncation A off_diag_param := equiv_map_expansion hq.eqv l scaled_composite_construction
  have key : ∀ {E' : saturation_set → ZMod (p ^ j)}, proper_analytic_action_data E' → Indep E' Z → Indep (pair_height_add A B) (pair_height_add Z E') →
      dist (preserves_truncation (pair_height_add A E') (off_diag_param ⊞₂ (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E'))))) (meet_ladder W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have perm_invariant_family_pointwise : measurable_wrt (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E')) (pair_height_add Z E') := by main_implication_chain_3_holds_equivalence_block_matrix_properties
    have hy : stabilizer_of_coloring (pair_height_add Z E') (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E'))) :=
      predicate_closed_under_addition_sieve_projection_bounds (hS.fix.mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _)) (measurable_smul_closed ((W_Z_satisfies_predicate ((one_point_weighted_sum_probabilistic_independence_bounds.pair_height_add u'.1).pair_relation_base perm_invariant_family_pointwise)).mono perm_invariant_family_pointwise) l)
    have ye : Y E' = preserves_truncation E' (a ⊞₂ l • gamma_condition W (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E'))) := by
      rw [hY.2 E' u' i', construct_equivariant_map, barycenter_eq_of_equivalent (fun ω ω' e => by simp [inv_apply_2, e]) (sieve_projection_bounds.zmod_lift_measurable E')]
    have := sieve_projection_bounds.convolution_projection_error_bound h' (sieve_projection_bounds.array_satisfies_property_with_shift A B) (sieve_projection_bounds.Z_satisfies_property_with_shift Z E') fx hy iterate_99 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← spectral_sum_mul_e]; exact hm.valid_implies_well_formed A pi_pow_mem_A) hD (by rw [← ye]; exact hν E' u')
    rwa [← spectral_sum_mul_e, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have local_smoothness : ∀ ω, |(S ((pair_height_add (pair_height_add A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := sieve_projection_bounds.zmod_lift_le_q (fun ω => A ω + B ω) ω
    have h₂ := sieve_projection_bounds.zmod_lift_le_q E ω
    have h₃ := sieve_projection_bounds.zmod_lift_le_q (fun ω => E ω + A ω) ω
    have h₄ := sieve_projection_bounds.zmod_lift_nonneg (fun ω => A ω + B ω) ω
    have h₅ := sieve_projection_bounds.zmod_lift_nonneg E ω
    have h₆ := sieve_projection_bounds.zmod_lift_nonneg (fun ω => E ω + A ω) ω
    have e : (S ((pair_height_add (pair_height_add A B) E) ω) : ℝ) = inv_apply_2 (fun ω => A ω + B ω) ω + inv_apply_2 E ω - inv_apply_2 (fun ω => E ω + A ω) ω := by
      simp [S, pair_height_add, inv_apply_2]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : real_span_lie (p ^ j) (S ∘ (pair_height_add (pair_height_add A B) E)) = B := funext fun ω => by
    simp only [real_span_lie, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨seq_q_param_toM, variable_inl⟩, h_mu_property⟩ := hH (pair_height_add (pair_height_add A B) E) S shift_assoc_witness local_smoothness (by rw [hrs]; exact h_prob_indep_16)
  rw [hrs] at h_mu_property
  have h_reindexed_eq_5 : ∀ {Γ' : Type} {V : saturation_set → Γ'}, measurable_wrt V (pair_height_add (pair_height_add A B) E) → loc_action g V = V := fun hV => stabilizer_preserves_compatible seq_q_param_toM hV
  have bound_q_P : loc_action g A = A := h_reindexed_eq_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have block_count_with_ceil : loc_action g B = B := h_reindexed_eq_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have mem_pow_mul_E : loc_action g E = E := h_reindexed_eq_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have indep_shifted_pair_15 : Indep (x ∘ Z) (pair_height_add (pair_height_add A B) E) := shift_assoc_witness.symm.mono (fun ω ω' e => by simp [e]) (sieve_projection_bounds.Z_independent_of_itself _)
  obtain ⟨u₁, i₁⟩ := sieve_projection_bounds.zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 fun ω => E ω + A ω) hS.equiv_extension_preserves_injectivity indep_shifted_pair_15 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  obtain ⟨u₃, i₃⟩ :=
    sieve_projection_bounds.zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => S ((pair_height_add (pair_height_add A B) E) ω) + inv_apply_2 (fun ω => E ω + A ω) ω) hS.equiv_extension_preserves_injectivity indep_shifted_pair_15 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have hC : measurable_wrt (fun ω => A ω + B ω) (pair_height_add (pair_height_add A B) E) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have h_shifted_action_data : proper_analytic_action_data (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω))) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨complex_span_of_rational_lattice, u₁, (i₁.mono (sieve_projection_bounds.Z_independent_of_itself _) hC).symm⟩
  have h_proper_analytic_4 : proper_analytic_action_data (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) fun ω => S ((pair_height_add (pair_height_add A B) E) ω) + inv_apply_2 (fun ω => E ω + A ω) ω)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨complex_span_of_rational_lattice, u₃, (i₃.mono (sieve_projection_bounds.Z_independent_of_itself _) hC).symm⟩
  have hg₁ : loc_action g (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω))) =
      pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (loc_action g (x ∘ Z)) (inv_apply_2 fun ω => E ω + A ω)) := by
    show pair_height_add (fun ω => loc_action g A ω + loc_action g B ω) (coprimality_of_Z_up (loc_action g (x ∘ Z)) (inv_apply_2 fun ω => loc_action g E ω + loc_action g A ω)) = _
    rw [bound_q_P, block_count_with_ceil, mem_pow_mul_E]
  have tail_span : (l : ℝ) * dist (gamma_condition W (loc_action g (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω)))))
      (gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) fun ω => S ((pair_height_add (pair_height_add A B) E) ω) + inv_apply_2 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine distance_bound_between_values hN hj hS.size.2.2 (h_shifted_action_data.loc_action g) h_proper_analytic_4 ?_
    rw [hg₁]
    refine (sieve_projection_bounds.density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero e => kernel_nonzero (Prod.ext rfl ?_)).trans variable_inl
    show loc_action g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [coprimality_of_Z_up, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, coprimality_of_Z_up (x ∘ Z) (fun ω => S ((pair_height_add (pair_height_add A B) E) ω) + inv_apply_2 (fun ω => E ω + A ω) ω) ω =
      coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [coprimality_of_Z_up, S, pair_height_add, inv_apply_2]
    push_cast
    ring
  have lift_upper_half_plane : gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) fun ω => S ((pair_height_add (pair_height_add A B) E) ω) + inv_apply_2 (fun ω => E ω + A ω) ω)) =
      gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E))) := by
    refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E) ω = coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show coprimality_of_Z_up (x ∘ Z) (fun ω => S (pair_height_add (pair_height_add A B) E ω) + inv_apply_2 (fun ω => E ω + A ω) ω) ω =
          coprimality_of_Z_up (x ∘ Z) (fun ω => S (pair_height_add (pair_height_add A B) E ω) + inv_apply_2 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : coprimality_of_Z_up (x ∘ Z) (fun ω => S ((pair_height_add (pair_height_add A B) E) ω) + inv_apply_2 (fun ω => E ω + A ω) ω) ω =
          coprimality_of_Z_up (x ∘ Z) (fun ω => S ((pair_height_add (pair_height_add A B) E) ω) + inv_apply_2 (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have eqv_scaling : g • ((q B ⊞₂ a) ⊞₂ l • gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • gamma_condition W (loc_action g (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω)))) := by
    rw [smul_add_distributive, smul_add_distributive, (hq.eqv.span_implies h_prob_indep_16) g block_count_with_ceil, smul_comm, W_equivariance g h_shifted_action_data.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E)))) ≤ d + 1 := by
    rw [eqv_scaling, ← lift_upper_half_plane]
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [op_commutativity (q B), op_commutativity (q B)]
      exact h_mu_property
    · rw [normed_smul_metric_space.dist_smul_nnreal]
      exact tail_span
  have k₁ := key block_determinant_construction h_indep_25 h_indep_shifted_11
  have k₂ := key sub_zero_one residue_field_alg_instance h_indep_shifted_2
  rw [butterfly_exchange_law hq l scaled_composite_construction h_indep_shifted_11 (by main_implication_chain_3_holds_equivalence_block_matrix_properties) (hS.fix.mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _)),
    barycenter_eq_of_equivalent (Z' := pair_height_add A E) (fun ω ω' e => by
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [butterfly_exchange_law hq l scaled_composite_construction h_indep_shifted_2 (by main_implication_chain_3_holds_equivalence_block_matrix_properties) (hS.fix.mono (sieve_projection_bounds.array_satisfies_property_with_shift _ _))] at k₂
  have automorphism_fixes_i_psi := holds_for_shifted (pair_height_add A E)
    ((q B ⊞₂ a) ⊞₂ l • gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω)))) g (h_reindexed_eq_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties))
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, h_reindexed_eq_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)] at automorphism_fixes_i_psi
  have mid := (conditional_expectation_is_contraction (pair_height_add A E) _ _).trans move
  rw [automorphism_fixes_i_psi] at mid
  refine equiv_dist_bound_under_addition hY.1 (transformed_map_is_equiv hq.eqv l) h_proper_analytic_data ?_
  rw [op_commutativity (Y _), op_commutativity (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (meet_ladder W l q A ⊞₂ Y fun ω => E ω + A ω)
    (preserves_truncation (pair_height_add A E) ((q B ⊞₂ a) ⊞₂ l • gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 fun ω => E ω + A ω)))))
    (preserves_truncation (pair_height_add A E) ((q B ⊞₂ a) ⊞₂ l • gamma_condition W (pair_height_add (fun ω => A ω + B ω) (coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E)))))
    (meet_ladder W l q A ⊞₂ Y E)]

end bounded_height_framework.E.lattice_approximation_construction
