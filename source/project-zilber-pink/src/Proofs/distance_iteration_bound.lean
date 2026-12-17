module
public import Proofs.modular_form_independence
public import Proofs.schanuel_growth_parameters
public import Proofs.siegel_lemma_parameters
public import Proofs.approx_pair_shift_bound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
variable {s : Sc} {C₀ : ℕ} (h : bounded_height_framework.schanuel_constants_2.automorphic_data_axioms s n C₀ p) {T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (saturation_set → ZMod q) → W.M.F} (hS : approx_condition_A T j δ yo) {ρ : ℝ≥0}
include h hS
theorem _root_.bounded_height_framework.schanuel_constants_2.distance_bound_iteration (h_pow_bound_3 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → proper_analytic_action_data E' → p_adic_norm_formula (ρ • T.q j E ⊞₂ s.lam_eq • gamma_condition W E') ≤ D)
    (hν : ∀ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (conditional_modular_form_map s.lam_eq ρ yo E)) ≤ ν) :
    approx_pair_shift_probabilistic_independence_bounds_2 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lam_eq • T.G (j + 1) E) (conditional_modular_form_map s.lam_eq ρ yo) :=
    fun E' E hu => by
  obtain ⟨h_indep_surj, sub_zero_one, residue_field_alg_instance⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨X, prob_indep_bound, iX⟩ := integer_module_rank_bound (ZMod q) hu.1
  have h_indep_join_3 := lin_indep_pair_nonzero prob_indep_bound sub_zero_one (indep_of_measurable_left iX (Z_satisfies_property_with_shift _ _))
  obtain ⟨B, h_prob_indep_16, identity_in_set⟩ := integer_module_rank_bound (ZMod (p ^ n)) (h_indep_surj.1.pair_height_add h_indep_join_3.1)
  have Z_is_equivalence := T.h_eqv_measurable j hj
  have h_val_eq_one := distribution_of_negated_shift h_indep_join_3
  set joint_eigenvector := coprimality_of_Z_up X fun ω => -inv_apply_2 E ω with aeval_sum_elim_eq
  have h_finitely_generated : measurable_wrt joint_eigenvector (pair_height_add X E) := by rw [aeval_sum_elim_eq]; main_implication_chain_3_holds_equivalence_block_matrix_properties
  have step : ∀ {B₁ A : saturation_set → ZMod (p ^ n)}, proper_analytic_action_data (pair_height_add B₁ A) → Indep (pair_height_add B₁ A) (pair_height_add X E) →
      dist (preserves_truncation (pair_height_add A E) ((ρ • T.q j B₁ ⊞₂ s.lam_eq • gamma_condition W fun ω => A ω + B₁ ω) ⊞₂ psi_alpha s.lam_eq ρ yo X E))
        (s.lam_eq • T.G (j + 1) A ⊞₂ conditional_modular_form_map s.lam_eq ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.lam_eq • gamma_condition W fun ω => A ω + B₁ ω) ⊞₂ psi_alpha s.lam_eq ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo joint_eigenvector) ⊞₂ s.lam_eq • gamma_condition W (pair_height_add (fun ω => A ω + B₁ ω) X) := fun {B₁ A} h_mem_16 quot_ring_hom => by
    obtain ⟨h_indep_pair_7, pi_pow_mem_A, i₁⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mem_16
    obtain ⟨uS, algebra_map_to_quotient⟩ := shift pi_pow_mem_A i₁.symm (Z_independent_of_itself B₁)
    have evaluation_norm_bound := (Z_is_equivalence.valid_implies_well_formed _ h_indep_pair_7).smul ρ
    have h_finite_place_log := (loc_implies_of_construction (W := W) uS.1).smul s.lam_eq
    have scale_integer_matrix : stabilizer_of_coloring (pair_height_add B₁ A) (ρ • T.q j B₁) := equivariant_smul_measurable Z_is_equivalence.eqv h_indep_pair_7 (array_satisfies_property_with_shift _ _) ρ
    have main_upper_bound_expression : stabilizer_of_coloring (pair_height_add B₁ A) (s.lam_eq • gamma_condition W fun ω => A ω + B₁ ω) := equivariant_smul_measurable W_is_equiv uS (by main_implication_chain_3_holds_equivalence_block_matrix_properties) _
    have iterate_99 := (indep_box_projection_eq algebra_map_to_quotient.symm evaluation_norm_bound (equivariant_smul_measurable Z_is_equivalence.eqv h_indep_pair_7 (Z_independent_of_itself _) ρ) (measurable_smul_closed (W_Z_satisfies_predicate uS.1) s.lam_eq)).2 h_finite_place_log
    constructor
    · have e := equiv_map_expansion (equivariant_smul_preserves_equivariance Z_is_equivalence.eqv ρ) s.lam_eq (lin_indep_pair_nonzero pi_pow_mem_A h_indep_pair_7 i₁.symm)
      obtain ⟨n₄, h_dvd_trans⟩ := T.h_nonpositive_field j hj ρ hρ A pi_pow_mem_A
      have e' := shift_equiv_modulus s.lam_eq ρ hS.eqv h_indep_join_3
      have := convolution_projection_error_bound quot_ring_hom (Z_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) (predicate_closed_under_addition_sieve_projection_bounds scale_integer_matrix main_upper_bound_expression) (orthogonality_of_full_construction s.lam_eq ρ hS.eqv h_indep_join_3) iterate_99 (e ▸ n₄)
        (hD _ _ h_indep_pair_7 uS) (e' ▸ hν E sub_zero_one)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((add_left_lipschitz _ _ _).trans (Real.le_sqrt_of_sq_le h_dvd_trans)))
    · rw [psi_alpha, ← (pythagorean_indep_families quot_ring_hom evaluation_norm_bound h_finite_place_log iterate_99 scale_integer_matrix main_upper_bound_expression (equivariant_smul_measurable hS.eqv h_val_eq_one h_finitely_generated ρ)
        (equivariant_smul_measurable W_is_equiv prob_indep_bound (array_satisfies_property_with_shift _ _) _)).2.2, (indep_pair_map_add_and_orthogonal (quot_ring_hom.mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties) (array_satisfies_property_with_shift _ _))).1, box_equivariant,
        box_equivariant]
  have i₀ : Indep (pair_height_add B E') (pair_height_add X E) := (identity_in_set.shift_associativity (iX.shift_associativity residue_field_alg_instance).2).1
  have u₀ := lin_indep_pair_nonzero h_prob_indep_16 h_indep_surj (indep_of_measurable_left identity_in_set (array_satisfies_property_with_shift _ _))
  obtain ⟨u₁, i₁⟩ : proper_analytic_action_data (pair_height_add (fun ω => B ω + (real_span_lie _ (inv_apply_2 X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pair_height_add (fun ω => B ω + (real_span_lie _ (inv_apply_2 X) ω - E ω)) fun ω => E' ω + E ω) (pair_height_add X E) :=
    shift (f := fun ω => (real_span_lie _ (inv_apply_2 X) ω - E ω, E ω)) u₀ i₀ (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have joint_condition_transfer : gamma_condition W (pair_height_add (fun ω => (E' ω + E ω) + (B ω + (real_span_lie _ (inv_apply_2 X) ω - E ω))) X) =
      gamma_condition W (pair_height_add (fun ω => E' ω + B ω) X) := by
    refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pair_height_add, Prod.mk.injEq, real_span_lie, inv_apply_2] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : measurable_wrt (pair_height_add E' E) (pair_height_add (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have indep_right : Indep B joint_eigenvector := indep_of_measurable_left identity_in_set (measurable_transitivity h_finitely_generated (Z_satisfies_property_with_shift _ _))
  have bounded_of_succ := hS.bounded_of_succ joint_eigenvector h_val_eq_one B h_prob_indep_16 indep_right
  have wrap := (exceptional_set_degree_bound prob_indep_bound (V := fun ω => -inv_apply_2 E ω) (indep_of_measurable_left iX (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using zmod_lift_abs_le_q E ω).trans h_pow_bound_3
  have dq := Z_satisfies_relation h.J_at_least_two h.log_card_zmod_p_pow_n_le_J Z_is_equivalence.eqv (iff_not_succ.1 (T.Q_leq_hom_subgroup j hj)) (indep_pair_iff_probabilistic_independence_bounds_3.1 u₁).1
    (shift (f := fun ω => ((joint_eigenvector ω).val : ZMod (p ^ n))) h_prob_indep_16 indep_right (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).1
    ((density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero hw => kernel_nonzero (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zmod_lift_roundtrip_sieve_projection_bounds] at this
      rw [real_span_lie, sub_eq_add_neg, ← this, inv_apply_2, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.weight_nnratio 3, h.weight_nnratio 4])))
  have exists_structure_with_range_property : dist (ρ • (T.q j (fun ω => B ω + (real_span_lie _ (inv_apply_2 X) ω - E ω)) ⊞₂ yo joint_eigenvector) ⊞₂
      s.lam_eq • gamma_condition W (pair_height_add (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo joint_eigenvector) ⊞₂ s.lam_eq • gamma_condition W (pair_height_add (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (add_left_lipschitz _ _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_nnreal]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((add_left_lipschitz _ _ _).trans dq) bounded_of_succ).trans ?_)) ρ.coe_nonneg
    linarith [h.rho_times_defect_at_most_one h.ceiling_of_times_lam.2]
  rw [b₀] at a₀
  rw [b₁, joint_condition_transfer, barycenter_eq_of_equivalent (Z' := pair_height_add E' E) (by main_implication_chain_3_holds_equivalence_block_matrix_properties) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((conditional_expectation_is_contraction _ _ _).trans exists_structure_with_range_property)) a₀).trans_eq (by ring))
theorem _root_.bounded_height_framework.schanuel_constants_2.distance_bound_with_independence (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : two_condition_approximation_structure T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : saturation_set → ZMod q} {X' : saturation_set → ZMod q'} {E : saturation_set → ZMod (p ^ n)}
    (prob_indep_bound : proper_analytic_action_data X) (sub_zero_one : proper_analytic_action_data E) (hi : Indep X (pair_height_add E X')) (hat : probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X')))) (conditional_modular_form_map s.lam_eq ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 X') prob_indep_bound hi (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_indep_join := lin_indep_pair_nonzero h_val_eq_one sub_zero_one (indep_of_measurable_left ring_homomorphism_composition_special_vectors_and_weights (array_satisfies_property_with_shift _ _))
  have var_in_poly_filtration : measurable_wrt X (pair_height_add (coprimality_of_Z_up X (inv_apply_2 X')) X') := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq, coprimality_of_Z_up, inv_apply_2] at e
    simpa [e.2] using e.1
  rw [shift_equiv_modulus s.lam_eq ρ hS.eqv h_indep_join, ← independent_conditional_expectation_coincides ring_homomorphism_composition_special_vectors_and_weights (array_satisfies_property_with_shift _ _) (orthogonality_of_full_construction s.lam_eq ρ hS.eqv h_indep_join),
    ← independent_conditional_expectation_coincides ring_homomorphism_composition_special_vectors_and_weights (Z_satisfies_property_with_shift _ _) (predicate_closed_under_addition_sieve_projection_bounds (equivariant_smul_measurable hS.eqv prob_indep_bound var_in_poly_filtration ρ) (equivariant_smul_measurable W_is_equiv h_val_eq_one (array_satisfies_property_with_shift _ _) _))]
  refine (conditional_expectation_is_contraction _ _ _).trans ((add_left_lipschitz _ _ _).trans ?_)
  rw [normed_smul_metric_space.dist_smul_nnreal]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : saturation_set → ℤ := fun ω => if E ω = real_span_lie _ (inv_apply_2 X') ω then inv_apply_2 X' ω - inv_apply_2 E ω else 0 with hV
  have perm_invariant_family_pointwise : measurable_wrt V (pair_height_add E X') := by rw [hV]; main_implication_chain_3_holds_equivalence_block_matrix_properties
  have one := hP.one X V prob_indep_bound (indep_of_measurable_left hi perm_invariant_family_pointwise) fun ω => by
    have h₁ : (inv_apply_2 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast zmod_lift_le_q E ω
    have h₂ := zmod_lift_le_q X' ω
    have h₃ := zmod_lift_nonneg E ω
    have h₄ := zmod_lift_nonneg X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zmod_lift_roundtrip_sieve_projection_bounds, e, real_span_lie, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := Z_satisfies_relation h.J_at_least_two hq hS.eqv hS.up (zmod_scaled_shift_preserves_uniform_and_independence prob_indep_bound hi perm_invariant_family_pointwise).1 (distribution_of_negated_shift h_indep_join)
    ((density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero e => kernel_nonzero (by simp only [coprimality_of_Z_up, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (coprimality_of_Z_up (coprimality_of_Z_up X (inv_apply_2 X')) fun ω => -inv_apply_2 E ω)) (yo (coprimality_of_Z_up X V)),
    h.rho_times_defect_at_most_one h.ceiling_of_times_lam.2]
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
