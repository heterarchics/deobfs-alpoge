import Proofs.lattice_approximation_ladder
import Proofs.projection_lipschitz_bounds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem dense_step_one_cover_refined_transfer : dense_step_one_cover_refined := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h_gaussian_step, fintype_instance⟩ := exists_independent_surjective (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : product_finite_type → ZMod (p ^ j) := fun ω => (P ω).1
  set E : product_finite_type → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : shifted_pair A E = P := rfl
  rw [← hP] at h_gaussian_step fintype_instance
  refine approx_dist_criterion hr.eqv hY.1 h_gaussian_step ?_
  obtain ⟨pi_pow_mem_A, sub_zero_one, h_prob_independence_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_gaussian_step
  have iA : Indep A (shifted_pair E Z) := indep_swap_pair h_prob_independence_2 fintype_instance
  have lift_to_zmod_p_pow : measurable_wrt E (shifted_pair E Z) := sieve_projection_bounds.relation_left_projection _ _
  have h_measurable_2 : measurable_wrt Z (shifted_pair E Z) := sieve_projection_bounds.relation_right_projection _ _
  set X : product_finite_type → ZMod Q := x ∘ Z with hX
  set joint_eigenvector : product_finite_type → ZMod Q := shift_label X (zmod_to_int_lift E) with aeval_sum_elim_eq
  set F : W.M.F := l • kernel_quotient_path_construction W joint_eigenvector with hF
  have h_meas_wrt_2 : measurable_wrt joint_eigenvector (shifted_pair E Z) := fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp [aeval_sum_elim_eq, hX, shift_label, zmod_to_int_lift, h.1, h.2]
  have fa : stabilizer_of_fixed_point (shifted_pair E Z) a := hS.fix.mono h_measurable_2
  have main_upper_bound_expression : stabilizer_of_fixed_point (shifted_pair E Z) F := cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 ((sub_zero_one.1.shifted_pair hS.loc).pair_is_dependent h_meas_wrt_2)).mono h_meas_wrt_2) l
  have triple_y_one_one_y_inv : stabilizer_of_fixed_point (shifted_pair E Z) (a ⊞₂ F) := cond_set_closed_add fa main_upper_bound_expression
  have hYE : Y E = proj_onto_config_range E (a ⊞₂ F) := by
    rw [hY.2 E sub_zero_one (sieve_projection_bounds.indep_trans_left fintype_instance (sieve_projection_bounds.relation_right_projection A E)), construct_equivariant_map]
    refine barycenter_well_defined (fun ω ω' h => by simp [zmod_to_int_lift, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [sieve_projection_bounds.int_lift_rounds_back_mod_q, sieve_projection_bounds.int_lift_rounds_back_mod_q] at this
  have proj : ∀ S : product_finite_type → ZMod (p ^ j), uniform_random_variable S → Indep S (shifted_pair E Z) →
      proj_onto_config_range (shifted_pair S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS algebra_map_to_quotient => by
    rw [hYE]
    exact proj_add_independent_left algebra_map_to_quotient lift_to_zmod_p_pow (hr.top_and_satisfy S uS) (hr.eqv.flat_implies uS) triple_y_one_one_y_inv
  obtain ⟨-, -, -, ⟨nonvanishing_log_representation, ht, htJ⟩, third_component⟩ := hN
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have sigma_zero_result : 0 ≤ J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one sigma_zero_result (by linarith) (by norm_num)
  have h_pow_le_pow_3 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one sigma_zero_result (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h_sieve_projection, h_lift_zmod⟩ := sieve_projection_bounds.shift pi_pow_mem_A iA lift_to_zmod_p_pow
  set Rx : product_finite_type → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h_config_exists
  obtain ⟨uD, total_index_bound⟩ := sieve_projection_bounds.shift (f := fun ω => -Rx ω) pi_pow_mem_A iA fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp [h_config_exists, h.2]
  set D : product_finite_type → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨h_shift_result_2, sieve_shift_result⟩ := sieve_projection_bounds.shift (f := fun ω => κ (joint_eigenvector ω)) uD total_index_bound fun ω ω' h =>
      congrArg κ (h_meas_wrt_2 ω ω' h)
  have wrap : probability_x (fun ω => A ω + E ω ≠ D ω + κ (joint_eigenvector ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, zmod_to_int_lift (shift_label X (zmod_to_int_lift E)) ω = zmod_to_int_lift X ω + zmod_to_int_lift E ω → A ω + E ω = D ω + κ (joint_eigenvector ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [zmod_to_int_lift, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_config_exists, aeval_sum_elim_eq, hX]
      rw [show ((shift_label (x ∘ Z) (zmod_to_int_lift E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (sieve_projection_bounds.prob_mono_modular_update_probability (B := fun ω => zmod_to_int_lift (shift_label X (zmod_to_int_lift E)) ω ≠ zmod_to_int_lift X ω + zmod_to_int_lift E ω)
      fun ω kernel_nonzero hw => kernel_nonzero (sub ω hw)).trans ?_
    have iX : Indep X (zmod_to_int_lift E) := sieve_projection_bounds.indep_trans_right
        (sieve_projection_bounds.indep_trans_left fintype_instance.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [shifted_pair, zmod_to_int_lift] at h ⊢; rw [h.2]
    refine (small_v_discrepancy_bound hS.bool_generator iX (m := m) fun ω => (sieve_projection_bounds.int_lift_abs_le_q E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ j_squared_eq_neg_one.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg sigma_zero_result 5, pow_nonneg sigma_zero_result 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (joint_eigenvector ω)) ≤ 1 := by
    refine (equiv_dist_upper_bound hr.eqv (correlated_preserves_order.1 hle) h_sieve_projection h_shift_result_2 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := nonvanishing_log_representation.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have relative_measure_of_cell_submodule : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have polynomial_seventh_power_bound := hr.top_and_satisfy D uD
  have c2 : r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (F ⊞₂ a) := by
          rw [add2_comm a F]
      _ = (r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ F) ⊞₂ a :=
          (isometry_and_assoc_independent sieve_shift_result (hr.top_and_satisfy _ h_shift_result_2) (hr.eqv.flat_implies h_shift_result_2) main_upper_bound_expression fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, equiv_independent_smoothing_identity hr.eqv hle uD
                                  (sieve_projection_bounds.indep_trans_right total_index_bound h_meas_wrt_2) κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (isometry_and_assoc_independent total_index_bound polynomial_seventh_power_bound (hr.eqv.flat_implies uD) main_upper_bound_expression fa).2, add2_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (isometry_and_assoc_independent total_index_bound polynomial_seventh_power_bound (hr.eqv.flat_implies uD) fa main_upper_bound_expression).2
  have matrix_divisibility_implies_subspace_preservation : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(isometry_and_assoc_independent iA (hr.top_and_satisfy A pi_pow_mem_A) (hr.eqv.flat_implies pi_pow_mem_A) fa main_upper_bound_expression).2]
    refine (boxop_contractive_left _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, h_config_exists]
    have := hlo D uD (sieve_projection_bounds.indep_trans_right total_index_bound h_measurable_2)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_sieve_projection h_lift_zmod, ← proj _ pi_pow_mem_A iA, barycenter_well_defined (Z' := shifted_pair A E) (fun ω ω' h => by
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (projection_lipschitz_sieve_projection_bounds _ _ _).trans ((dist_triangle _
      (r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_card_bound_7 := (boxop_contractive_left _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_card_bound_7 ⊢
  linarith

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

private theorem distance_bound_single_map {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J)
    (hj : j ≤ n)
    {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : norm_from_origin (kernel_quotient_path_construction W E) ≤ t := by
  refine (equiv_map_norm_bound equiv_const_map le_const_map hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.entropy_entropy_decomposition_determinant.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.entropy_entropy_decomposition_determinant.1)

private theorem distance_bound_two_maps {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ}
    (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : product_finite_type → ZMod (p ^ j) × ZMod Q} (hU : uniform_random_variable U)
    (hU' : uniform_random_variable U')
    (hpr : probability_x (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (kernel_quotient_path_construction W U) (kernel_quotient_path_construction W U') ≤ 1 := by
  obtain ⟨h_p_divides, h4, htJ⟩ := hN.entropy_entropy_decomposition_determinant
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
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have entropy_entropy_decomposition_determinant : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨g_nonzero_tau, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card g_nonzero_tau])
  have entropy_bound_expression := hN.entropy_bound_expression
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (kernel_quotient_path_construction W U) (kernel_quotient_path_construction W U') ≤
        l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (of_target.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem sum_type_reassoc {j : ℕ} {Δ Γ : Type} {q : modular_function_space W j} (hq : eqv_and_measurable_structure q) (l : ℝ≥0)
    {A B : product_finite_type → ZMod (p ^ j)}
    {K : product_finite_type → Δ} {V : product_finite_type → Γ} (hAB : uniform_random_variable (shifted_pair A B)) (hK : Indep (shifted_pair A B) K) (hV : measurable_wrt V K)
    {a : W.M.F}
    (ha : stabilizer_of_fixed_point K a) : (q B ⊞₂ l • kernel_quotient_path_construction W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • kernel_quotient_path_construction W V) =
      (q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω) V) := by
  obtain ⟨pi_pow_mem_A, h_prob_indep_4, h_prob_indep_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hAB
  obtain ⟨uS, algebra_map_to_quotient⟩ := sieve_projection_bounds.shift pi_pow_mem_A h_prob_indep_2 (sieve_projection_bounds.measurable_self B)
  have hK' : Indep (shifted_pair (fun ω => A ω + B ω) B) K := hK.mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (sieve_projection_bounds.measurable_self K)
  have pairwise_condition_2 : Loc V := hK.2.1.pair_is_dependent hV
  rw [add2_comm (q B) (l • kernel_quotient_path_construction W _), add2_comm a (l • kernel_quotient_path_construction W V),
    indep_addition_commute algebra_map_to_quotient hK' ((loc_implies_of_map uS.1).smul l) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 uS.1) l) (hq.top_and_satisfy B h_prob_indep_4) (hq.eqv.flat_implies h_prob_indep_4)
      (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 pairwise_condition_2).mono hV) l) ha, ← smul_sup_2,
          ← (independent_gaussian_additivity (hK'.mono (sieve_projection_bounds.relation_left_projection _ _) hV)).1]

theorem dense_step_two_cover_extension : dense_step_two_cover := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ ext_implies_cohomological_dimension_growth_bound hm hH hν
  have morphism_evaluation_at_points : Loc Z := hS.loc
  obtain ⟨E, sub_zero_one, residue_field_alg_instance⟩ := exists_independent_surjective (ZMod (p ^ j)) morphism_evaluation_at_points
  obtain ⟨U, scaled_composite_construction, iU⟩ := exists_independent_surjective (ZMod (p ^ j) × ZMod (p ^ j)) (sub_zero_one.1.shifted_pair morphism_evaluation_at_points)
  obtain ⟨A, B, rfl⟩ : ∃ A B : product_finite_type → ZMod (p ^ j), U = shifted_pair A B :=
      ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨pi_pow_mem_A, h_prob_indep_4, h_prob_indep_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 scaled_composite_construction
  obtain ⟨theta_function_evaluation_at_scaled_point, h_sieve_bound⟩ := sieve_projection_bounds.shift pi_pow_mem_A h_prob_indep_2 (sieve_projection_bounds.measurable_self B)
  obtain ⟨shift_assoc_witness, h_surj_4⟩ := iU.shift_assoc residue_field_alg_instance
  have h_indep_shifted_3 : Indep (shifted_pair A B) Z := iU.mono (sieve_projection_bounds.measurable_self _) (sieve_projection_bounds.relation_right_projection E Z)
  obtain ⟨block_determinant_construction, residue_field_alg_inst⟩ := sieve_projection_bounds.shift (f := A) sub_zero_one h_surj_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_shifted_4 : Indep (shifted_pair A B) (shifted_pair Z fun ω => E ω + A ω) :=
    (residue_field_alg_inst.shift_assoc h_indep_shifted_3).2.mono (sieve_projection_bounds.measurable_self _) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_shifted : Indep (shifted_pair A B) (shifted_pair Z E) := iU.mono (sieve_projection_bounds.measurable_self _) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_10 : Indep (fun ω => E ω + A ω) Z :=
      residue_field_alg_inst.mono (sieve_projection_bounds.measurable_self _) (sieve_projection_bounds.relation_right_projection _ _)
  have h_proper_analytic_data : uniform_random_variable (shifted_pair E A) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨sub_zero_one, pi_pow_mem_A, (iU.mono (sieve_projection_bounds.relation_left_projection A B) (sieve_projection_bounds.relation_left_projection E Z)).symm⟩
  have h_one_le_rho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.entropy_entropy_decomposition_determinant.2.1]
  set off_diag_param := q B ⊞₂ l • kernel_quotient_path_construction W (fun ω => A ω + B ω)
  have fx : stabilizer_of_fixed_point (shifted_pair A B) off_diag_param :=
    cond_set_closed_add ((hq.eqv.flat_implies h_prob_indep_4).mono (sieve_projection_bounds.relation_right_projection _ _))
        (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 theta_function_evaluation_at_scaled_point.1).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) l)
  have iterate_99 : is_nonpositive_on_special_set off_diag_param :=
    (norm_and_null_independent_shift h_sieve_bound.symm (hq.top_and_satisfy B h_prob_indep_4) (hq.eqv.flat_implies h_prob_indep_4) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 theta_function_evaluation_at_scaled_point.1) l)).2
        ((loc_implies_of_map theta_function_evaluation_at_scaled_point.1).smul l)
  have hD : norm_from_origin off_diag_param ≤ 3 * ρ * l * t := by
    have h₁ := ext_implies_cohomological_dimension_growth_bound B h_prob_indep_4
    have h₂ := distance_bound_single_map (W := W) hN hj theta_function_evaluation_at_scaled_point
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (norm_subadditive_sieve_projection_bounds _ _).trans ?_
    rw [norm_smul_normed_cone_structure]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_one_le_rho (mul_nonneg hl ht)]
  have membership_predicate_from_set_family : closed_under W l q A = proj_onto_config_range A off_diag_param := equals_shift hq.eqv l scaled_composite_construction
  have key : ∀ {E' : product_finite_type → ZMod (p ^ j)}, uniform_random_variable E' → Indep E' Z → Indep (shifted_pair A B) (shifted_pair Z E') →
      dist (proj_onto_config_range (shifted_pair A E') (off_diag_param ⊞₂ (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))))) (closed_under W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have perm_invariant_family_pointwise : measurable_wrt (shift_label (x ∘ Z) (zmod_to_int_lift E')) (shifted_pair Z E') := by main_implication_chain_3_holds_equivalence_block_matrix_properti
    have hy : stabilizer_of_fixed_point (shifted_pair Z E') (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))) :=
      cond_set_closed_add (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _))
          (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 ((morphism_evaluation_at_points.shifted_pair u'.1).pair_is_dependent perm_invariant_family_pointwise)).mono perm_invariant_family_pointwise) l)
    have ye : Y E' = proj_onto_config_range E' (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))) := by
      rw [hY.2 E' u' i', construct_equivariant_map, barycenter_well_defined (fun ω ω' e => by simp [zmod_to_int_lift, e])
          (sieve_projection_bounds.measurable_wrt_mod_reduction E')]
    have := sieve_projection_bounds.indep_addition_approx_dist h' (sieve_projection_bounds.relation_left_projection A B)
        (sieve_projection_bounds.relation_right_projection Z E') fx hy iterate_99 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← membership_predicate_from_set_family]; exact hm.top_and_satisfy A pi_pow_mem_A) hD (by rw [← ye]; exact hν E' u')
    rwa [← membership_predicate_from_set_family, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have local_smoothness : ∀ ω, |(S ((shifted_pair (shifted_pair A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := sieve_projection_bounds.int_lift_le_q (fun ω => A ω + B ω) ω
    have h₂ := sieve_projection_bounds.int_lift_le_q E ω
    have h₃ := sieve_projection_bounds.int_lift_le_q (fun ω => E ω + A ω) ω
    have h₄ := sieve_projection_bounds.int_lift_nonneg (fun ω => A ω + B ω) ω
    have h₅ := sieve_projection_bounds.int_lift_nonneg E ω
    have h₆ := sieve_projection_bounds.int_lift_nonneg (fun ω => E ω + A ω) ω
    have e : (S ((shifted_pair (shifted_pair A B) E) ω) : ℝ) =
        zmod_to_int_lift (fun ω => A ω + B ω) ω + zmod_to_int_lift E ω - zmod_to_int_lift (fun ω => E ω + A ω) ω := by
      simp [S, shifted_pair, zmod_to_int_lift]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : int_to_zmod_reduction (p ^ j) (S ∘ (shifted_pair (shifted_pair A B) E)) = B := funext fun ω => by
    simp only [int_to_zmod_reduction, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨seq_q_param_toM, variable_inl⟩, weighted_distance⟩ := hH (shifted_pair (shifted_pair A B) E) S shift_assoc_witness local_smoothness (by rw [hrs]; exact h_prob_indep_4)
  rw [hrs] at weighted_distance
  have h_reindexed_eq_4 : ∀ {Γ' : Type} {V : product_finite_type → Γ'}, measurable_wrt V (shifted_pair (shifted_pair A B) E) → loc_rename g V = V :=
      fun hV => stabilizer_preserves_dependent seq_q_param_toM hV
  have bound_q_P : loc_rename g A = A := h_reindexed_eq_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have block_count_with_ceil : loc_rename g B = B := h_reindexed_eq_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have next_n_formula : loc_rename g E = E := h_reindexed_eq_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have indep_shifted_pair_4 : Indep (x ∘ Z) (shifted_pair (shifted_pair A B) E) :=
      shift_assoc_witness.symm.mono (fun ω ω' e => by simp [e]) (sieve_projection_bounds.measurable_self _)
  obtain ⟨u₁, i₁⟩ := sieve_projection_bounds.mod_shift_preserves_independence (V := zmod_to_int_lift fun ω => E ω + A ω) hS.bool_generator indep_shifted_pair_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨u₃, i₃⟩ :=
    sieve_projection_bounds.mod_shift_preserves_independence (V := fun ω => S ((shifted_pair (shifted_pair A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω)
        hS.bool_generator indep_shifted_pair_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have hC : measurable_wrt (fun ω => A ω + B ω) (shifted_pair (shifted_pair A B) E) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have h_shifted_action_data : uniform_random_variable (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω))) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨theta_function_evaluation_at_scaled_point, u₁, (i₁.mono (sieve_projection_bounds.measurable_self _) hC).symm⟩
  have h_proper_analytic_2 : uniform_random_variable (shifted_pair (fun ω => A ω + B ω)
      (shift_label (x ∘ Z) fun ω => S ((shifted_pair (shifted_pair A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω)) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨theta_function_evaluation_at_scaled_point, u₃, (i₃.mono (sieve_projection_bounds.measurable_self _) hC).symm⟩
  have hg₁ : loc_rename g (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω))) =
      shifted_pair (fun ω => A ω + B ω) (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift fun ω => E ω + A ω)) := by
    show shifted_pair (fun ω => loc_rename g A ω + loc_rename g B ω)
        (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift fun ω => loc_rename g E ω + loc_rename g A ω)) = _
    rw [bound_q_P, block_count_with_ceil, next_n_formula]
  have tail_span : (l : ℝ) * dist (kernel_quotient_path_construction W (loc_rename g
      (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))))
      (kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) fun ω =>
                                         S ((shifted_pair (shifted_pair A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine distance_bound_two_maps hN hj hS.size.2.2 (h_shifted_action_data.loc_rename g) h_proper_analytic_2 ?_
    rw [hg₁]
    refine (sieve_projection_bounds.prob_mono_modular_update_probability fun ω kernel_nonzero e => kernel_nonzero (Prod.ext rfl ?_)).trans variable_inl
    show loc_rename g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [shift_label, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, shift_label (x ∘ Z) (fun ω => S ((shifted_pair (shifted_pair A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω =
      shift_label (x ∘ Z) (zmod_to_int_lift E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [shift_label, S, shifted_pair, zmod_to_int_lift]
    push_cast
    ring
  have lift_upper_half_plane : kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω)
      (shift_label (x ∘ Z) fun ω => S ((shifted_pair (shifted_pair A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω)) =
      kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift E))) := by
    refine invariant_under_mutual_refinement (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : shift_label (x ∘ Z) (zmod_to_int_lift E) ω = shift_label (x ∘ Z) (zmod_to_int_lift E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show shift_label (x ∘ Z) (fun ω => S (shifted_pair (shifted_pair A B) E ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω =
          shift_label (x ∘ Z) (fun ω => S (shifted_pair (shifted_pair A B) E ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : shift_label (x ∘ Z) (fun ω => S ((shifted_pair (shifted_pair A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω =
          shift_label (x ∘ Z) (fun ω => S ((shifted_pair (shifted_pair A B) E) ω) + zmod_to_int_lift (fun ω => E ω + A ω) ω) ω' :=
                       congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have prod_X_over_list : g • ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω)
      (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • kernel_quotient_path_construction W (loc_rename g (shifted_pair (fun ω => A ω + B ω)
          (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))) := by
    rw [smul_add_2, smul_add_2, (hq.eqv.flat_implies h_prob_indep_4) g block_count_with_ceil, smul_comm, group_action_on g h_shifted_action_data.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W
      (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift E)))) ≤ d + 1 := by
    rw [prod_X_over_list, ← lift_upper_half_plane]
    refine (shift_isometry _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [add2_comm (q B), add2_comm (q B)]
      exact weighted_distance
    · rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
      exact tail_span
  have k₁ := key block_determinant_construction h_indep_10 h_indep_shifted_4
  have k₂ := key sub_zero_one residue_field_alg_instance h_indep_shifted
  rw [sum_type_reassoc hq l scaled_composite_construction h_indep_shifted_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _)),
    barycenter_well_defined (Z' := shifted_pair A E) (fun ω ω' e => by
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [sum_type_reassoc hq l scaled_composite_construction h_indep_shifted (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _))] at k₂
  have automorphism_fixes_i_psi := projection_is_fixed_point (shifted_pair A E)
    ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))) g
        (h_reindexed_eq_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti))
  rw [barycenter_equivariance_probabilistic_independence_bounds_2, h_reindexed_eq_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)] at automorphism_fixes_i_psi
  have mid := (projection_lipschitz_sieve_projection_bounds (shifted_pair A E) _ _).trans move
  rw [automorphism_fixes_i_psi] at mid
  refine approx_dist_criterion hY.1 (is_equivariant hq.eqv l) h_proper_analytic_data ?_
  rw [add2_comm (Y _), add2_comm (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (closed_under W l q A ⊞₂ Y fun ω => E ω + A ω)
    (proj_onto_config_range (shifted_pair A E) ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W
        (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift fun ω => E ω + A ω)))))
    (proj_onto_config_range (shifted_pair A E) ((q B ⊞₂ a) ⊞₂ l • kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω) (shift_label (x ∘ Z) (zmod_to_int_lift E)))))
    (closed_under W l q A ⊞₂ Y E)]

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace box_averaged_covering

theorem extend_independent_family_3 {N n : ℕ} [NeZero N] {Δ : Type} {E : product_finite_type → Fin n → ZMod N} {Z : product_finite_type → Δ}
    (hE : uniform_random_variable E)
    (hi : Indep E Z) : ∃ E' : product_finite_type → Fin (n + 1) → ZMod N, uniform_random_variable E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := exists_independent_surjective (ZMod N) (hE.1.shifted_pair hi.2.1)
  have hFE : Indep F E := hFi.mono (independent_family_measure.measurable_self F) (independent_family_measure.relation_left_projection E Z)
  have hu : uniform_random_variable (shifted_pair E F) := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (shifted_pair E F) Z := (hFi.shift_assoc hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (independent_family_measure.measurable_self Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (shifted_pair E F ω), independent_family_measure.measurable_comp_equiv hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (independent_family_measure.measurable_self Z), fun ω a => ?_⟩
  simp [e, shifted_pair]

end box_averaged_covering

theorem main_result_e_derived (h_eval_restrict : averaged_shift_distance_bound) (h_eval_dist_col : evaluation_distance_and_column_properties) : box_averaged_covering := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq norm_inv_two_rat_le_one hη hI hu hA hk hlk boolean_component_weight hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.two_element_finset i).1]
      exact hI i (by omega)
    · rw [(c.two_element_finset i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).multi_poly_index_map (v a)).mono hsub).mem_inv_x).2 ω ω' e
  have next_witness : Function.Injective fun a => ((v a : ℤ) : ZMod p) :=
      fun a b h => hinj (by simpa using h)
  have h_alg_map_in_e : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    next_witness ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
                 (by simpa only [map_intCast] using h))
  refine ⟨cond_set_closed_smul (eval_preserves_valuation_condition h_alg_map_in_e label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', h_k_exists, hi', extended_family⟩ := box_averaged_covering.extend_independent_family_3 hE hi
  have hf : measurable_wrt (fun ω (a : Fin (n + 1)) => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) (coordinate_projection_probabilistic_independence_bounds I) :=
      fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [int_to_zmod_reduction, zmod_to_int_lift, chain_of_boxes.X, single_entry_row, coordinate_projection_probabilistic_independence_bounds] at h ⊢
    rw [h]
  have h_inclusion_matrix : uniform_random_variable (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) :=
      (sieve_projection_bounds.shift h_k_exists hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) (coordinate_projection_probabilistic_independence_bounds I) :=
      (sieve_projection_bounds.shift h_k_exists hi' hf).2
  have s0 : polynomial_coefficient_update E' i 0 = E := by
    funext ω a
    simp [polynomial_coefficient_update, extended_family]
  have h_coefficient_update : polynomial_coefficient_update (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) i 0 =
      fun ω a => E ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω := by
    funext ω a
    simp [polynomial_coefficient_update, extended_family]
  have ht : 0 < t := by linarith [hN.entropy_entropy_decomposition_determinant.2.1]
  have one := h_eval_restrict L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    next_witness h_k_exists hi' label
  have two := h_eval_restrict L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    next_witness h_inclusion_matrix hi'' label
  rw [s0] at one
  rw [h_coefficient_update] at two
  have realized_L_lipschitz := eval_lipschitz_in_z_probabilistic_independence_bounds p h_alg_map_in_e
    (fun a => g_interpolation_def L n (polynomial_coefficient_update (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) i (v a)) ⊞₂
        (c.box i).g (v a) • u)
    (fun a => g_interpolation_def L n (polynomial_coefficient_update E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_eval_dist_col L c i (v a) hN hP hq norm_inv_two_rat_le_one hI hu hA (boolean_component_weight a) h_k_exists hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p (fun a => (v a : ℤ)) (fun a =>
        g_interpolation_def L n (polynomial_coefficient_update (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g
            (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p (fun a => (v a : ℤ)) (fun a =>
        g_interpolation_def L n (polynomial_coefficient_update E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ transition_matrix_existence]
    exact realized_L_lipschitz.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.entropy_entropy_decomposition_determinant.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add
        (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end bounded_height_framework.E.lattice_approximation_construction

end

end
