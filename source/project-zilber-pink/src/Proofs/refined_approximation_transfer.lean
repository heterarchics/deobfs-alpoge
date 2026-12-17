import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem refined_approximation_transfer_holds : refined_approximation_transfer := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h_gaussian_step, fintype_instance⟩ := integer_module_rank_bound (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : saturation_set → ZMod (p ^ j) := fun ω => (P ω).1
  set E : saturation_set → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pair_height_add A E = P := rfl
  rw [← hP] at h_gaussian_step fintype_instance
  refine equiv_dist_bound_under_addition hr.eqv hY.1 h_gaussian_step ?_
  obtain ⟨pi_pow_mem_A, sub_zero_one, h_prob_independence⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_gaussian_step
  have iA : Indep A (pair_height_add E Z) := indep_of_finite_family h_prob_independence fintype_instance
  have lift_to_zmod_p_pow : measurable_wrt E (pair_height_add E Z) := sieve_projection_bounds.array_satisfies_property_with_shift _ _
  have h_measurable_4 : measurable_wrt Z (pair_height_add E Z) := sieve_projection_bounds.Z_satisfies_property_with_shift _ _
  set X : saturation_set → ZMod Q := x ∘ Z with hX
  set joint_eigenvector : saturation_set → ZMod Q := coprimality_of_Z_up X (inv_apply_2 E) with aeval_sum_elim_eq
  set F : W.M.F := l • gamma_condition W joint_eigenvector with hF
  have h_meas_wrt_3 : measurable_wrt joint_eigenvector (pair_height_add E Z) := fun ω ω' h => by
    simp only [pair_height_add, Prod.mk.injEq] at h
    simp [aeval_sum_elim_eq, hX, coprimality_of_Z_up, inv_apply_2, h.1, h.2]
  have fa : stabilizer_of_coloring (pair_height_add E Z) a := hS.fix.mono h_measurable_4
  have main_upper_bound_expression : stabilizer_of_coloring (pair_height_add E Z) F := measurable_smul_closed ((W_Z_satisfies_predicate ((sub_zero_one.1.pair_height_add hS.loc).pair_relation_base h_meas_wrt_3)).mono h_meas_wrt_3) l
  have triple_y_one_one_y_inv : stabilizer_of_coloring (pair_height_add E Z) (a ⊞₂ F) := predicate_closed_under_addition_sieve_projection_bounds fa main_upper_bound_expression
  have hYE : Y E = preserves_truncation E (a ⊞₂ F) := by
    rw [hY.2 E sub_zero_one (sieve_projection_bounds.indep_of_measurable_right fintype_instance (sieve_projection_bounds.Z_satisfies_property_with_shift A E)), construct_equivariant_map]
    refine barycenter_eq_of_equivalent (fun ω ω' h => by simp [inv_apply_2, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [sieve_projection_bounds.zmod_lift_roundtrip_sieve_projection_bounds, sieve_projection_bounds.zmod_lift_roundtrip_sieve_projection_bounds] at this
  have proj : ∀ S : saturation_set → ZMod (p ^ j), proper_analytic_action_data S → Indep S (pair_height_add E Z) →
      preserves_truncation (pair_height_add S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS algebra_map_to_quotient => by
    rw [hYE]
    exact projection_commutes_with_addition algebra_map_to_quotient lift_to_zmod_p_pow (hr.valid_implies_well_formed S uS) (hr.eqv.span_implies uS) triple_y_one_one_y_inv
  obtain ⟨-, -, -, ⟨nonvanishing_log_representation, ht, htJ⟩, third_component_5⟩ := hN
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have sigma_zero_result : 0 ≤ J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one sigma_zero_result (by linarith) (by norm_num)
  have h_pow_le_pow_16 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one sigma_zero_result (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h_sieve_projection, h_lift_zmod_2⟩ := sieve_projection_bounds.shift pi_pow_mem_A iA lift_to_zmod_p_pow
  set Rx : saturation_set → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h_config_exists
  obtain ⟨uD, total_index_bound⟩ := sieve_projection_bounds.shift (f := fun ω => -Rx ω) pi_pow_mem_A iA fun ω ω' h => by
    simp only [pair_height_add, Prod.mk.injEq] at h
    simp [h_config_exists, h.2]
  set D : saturation_set → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨h_shift_result_5, sieve_shift_result⟩ := sieve_projection_bounds.shift (f := fun ω => κ (joint_eigenvector ω)) uD total_index_bound fun ω ω' h => congrArg κ (h_meas_wrt_3 ω ω' h)
  have wrap : probability_x (fun ω => A ω + E ω ≠ D ω + κ (joint_eigenvector ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, inv_apply_2 (coprimality_of_Z_up X (inv_apply_2 E)) ω = inv_apply_2 X ω + inv_apply_2 E ω → A ω + E ω = D ω + κ (joint_eigenvector ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [inv_apply_2, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_config_exists, aeval_sum_elim_eq, hX]
      rw [show ((coprimality_of_Z_up (x ∘ Z) (inv_apply_2 E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (sieve_projection_bounds.density_monotone_equidistribution_zeta_properties_3 (B := fun ω => inv_apply_2 (coprimality_of_Z_up X (inv_apply_2 E)) ω ≠ inv_apply_2 X ω + inv_apply_2 E ω)
      fun ω kernel_nonzero hw => kernel_nonzero (sub ω hw)).trans ?_
    have iX : Indep X (inv_apply_2 E) := sieve_projection_bounds.indep_of_measurable_left (sieve_projection_bounds.indep_of_measurable_right fintype_instance.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pair_height_add, inv_apply_2] at h ⊢; rw [h.2]
    refine (exceptional_set_degree_bound hS.equiv_extension_preserves_injectivity iX (m := m) fun ω => (sieve_projection_bounds.zmod_lift_abs_le_q E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ j_squared_eq_neg_one.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg sigma_zero_result 5, pow_nonneg sigma_zero_result 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (joint_eigenvector ω)) ≤ 1 := by
    refine (equiv_distance_entropy_bound hr.eqv (iff_not_succ.1 hle) h_sieve_projection h_shift_result_5 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := nonvanishing_log_representation.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have p_adic_prime_nonzero : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have bound_on_exponential_expression := hr.valid_implies_well_formed D uD
  have c2 : r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (F ⊞₂ a) := by rw [op_commutativity a F]
      _ = (r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ F) ⊞₂ a :=
          (dist_add_indep_eq sieve_shift_result (hr.valid_implies_well_formed _ h_shift_result_5) (hr.eqv.span_implies h_shift_result_5) main_upper_bound_expression fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, le_implies_shift_invariance hr.eqv hle uD (sieve_projection_bounds.indep_of_measurable_left total_index_bound h_meas_wrt_3)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (dist_add_indep_eq total_index_bound bound_on_exponential_expression (hr.eqv.span_implies uD) main_upper_bound_expression fa).2, op_commutativity F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (dist_add_indep_eq total_index_bound bound_on_exponential_expression (hr.eqv.span_implies uD) fa main_upper_bound_expression).2
  have abs_le_one_cases : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(dist_add_indep_eq iA (hr.valid_implies_well_formed A pi_pow_mem_A) (hr.eqv.span_implies pi_pow_mem_A) fa main_upper_bound_expression).2]
    refine (add_right_lipschitz_sieve_projection_bounds _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, h_config_exists]
    have := hlo D uD (sieve_projection_bounds.indep_of_measurable_left total_index_bound h_measurable_4)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_sieve_projection h_lift_zmod_2, ← proj _ pi_pow_mem_A iA, barycenter_eq_of_equivalent (Z' := pair_height_add A E) (fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (conditional_expectation_is_contraction _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (joint_eigenvector ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_card_bound_17 := (add_right_lipschitz_sieve_projection_bounds _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_card_bound_17 ⊢
  linarith

end bounded_height_framework.E.lattice_approximation_construction
