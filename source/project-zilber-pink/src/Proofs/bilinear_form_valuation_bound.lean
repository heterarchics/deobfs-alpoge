module
public import Proofs.matroid_field_bridge
import Proofs.submodule_measure_bounds
import Proofs.reduction_map_monotonicity
import Proofs.submodule_reduction
import Proofs.continuous_lub_selection
import Proofs.height_limit_bound
import Proofs.lattice_measure_bounds
import Proofs.joint_measure_shifts
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.step_function_integration_2
import Proofs.step_function_lattice_metric

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant normed_smul_metric_space
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}

theorem bilinear_sieve_bound (Z : reduction_data_field_valuation_galois B ι R) {y z : M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.valuation_subring_from_prime_ideal_valuation_galois_descent.b y (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) ≤ fin_sum_inclusion (Z.field_map y) (Z.field_map z).is_rat_of := by
  have quadratic_form_real_part_nonnegativity : B.valuation_subring_from_prime_ideal_valuation_galois_descent.atom_2 (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) = 0 := (B.valuation_subring_from_prime_ideal_valuation_galois_descent.g_lipschitz_and_bilinear_bound z z).2.1
  rw [B.valuation_subring_from_prime_ideal_valuation_galois_descent.b_as_integral_over_steps y hy _ quadratic_form_real_part_nonnegativity]
  obtain ⟨pair_relation_def, r_nonneg⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation hy
  have hR : (0 : ℝ) ≤ pair_relation_def := pair_relation_def.2
  have computable_bound_existence_established : Z.red (⊥ : M.Sub Unit) = ⊥ := Z.red_bot_is_bot_scaled_section_coefficient_bounds_3
  have diag_conjugator_low_eigenvalue : (Z.field_map y).step (-(pair_relation_def : ℝ)) = ⊤ := by
    rw [Z.red_step_commutes, r_nonneg.low _ le_rfl, Z.red_top_is_top_ring_hom_reduction_properties]
  have h_pow_bound_14 : ∀ a > (pair_relation_def : ℝ), (Z.field_map y).step a = ⊥ := fun a ha => by
    rw [Z.red_step_commutes, r_nonneg.high a ha, computable_bound_existence_established]
  have h_m_le_n_2 : lift_sum_formula (R.Sub Unit) = 1 := Z.top_val_eq_one_2
  rw [step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR diag_conjugator_low_eigenvalue h_pow_bound_14, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero h_m_le_n_2, mul_zero, zero_add]
  have hbot : B.valuation_subring_from_prime_ideal_valuation_galois_descent.T.limit_under_at_top_def (B.valuation_subring_from_prime_ideal_valuation_galois_descent.conjugate_tau (⊥ : M.Sub Unit)) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1 = 0 := by
    rw [B.valuation_subring_from_prime_ideal_valuation_galois_descent.lattice_map_bot_is_bot]; exact ring_like_structure_on_relation.height_of_bot_is_zero (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.2
  have htop : B.valuation_subring_from_prime_ideal_valuation_galois_descent.T.limit_under_at_top_def (B.valuation_subring_from_prime_ideal_valuation_galois_descent.conjugate_tau (⊤ : M.Sub Unit)) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1 = 0 := by
    rw [B.valuation_subring_from_prime_ideal_valuation_galois_descent.matrix_sub_top_eq_pow, ring_like_structure_on_relation.pure_filter_structure.equals_on_l_elements (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.2]; exact quadratic_form_real_part_nonnegativity
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a ∉ Set.Ioc (-(pair_relation_def : ℝ)) pair_relation_def,
      B.valuation_subring_from_prime_ideal_valuation_galois_descent.T.limit_under_at_top_def (B.valuation_subring_from_prime_ideal_valuation_galois_descent.conjugate_tau (y.step a)) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1 = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [r_nonneg.low a ha]; exact htop
    · rw [r_nonneg.high a ha]; exact hbot
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_eq_zero_house_function_and_theta_polynomials,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => B.valuation_subring_from_prime_ideal_valuation_galois_descent.T.limit_under_at_top_def (B.valuation_subring_from_prime_ideal_valuation_galois_descent.conjugate_tau (y.step a)) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1 :=
    step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable hy (fun S => B.valuation_subring_from_prime_ideal_valuation_galois_descent.T.limit_under_at_top_def (B.valuation_subring_from_prime_ideal_valuation_galois_descent.conjugate_tau S) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1) hbot htop
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 (Z.field_map y) _ _ _) (fun a _ => ?_)
  rw [Z.red_step_commutes]
  exact measure_bound_via_reduction Z _ hz hzi

theorem bilinear_form_bound_symmetric (Z : reduction_data_field_valuation_galois B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.valuation_subring_from_prime_ideal_valuation_galois_descent.b y (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) ≤ fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of := by
  have quadratic_form_real_part_nonnegativity : B.valuation_subring_from_prime_ideal_valuation_galois_descent.atom_2 (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) = 0 := (B.valuation_subring_from_prime_ideal_valuation_galois_descent.g_lipschitz_and_bilinear_bound z z).2.1
  have hm : lift_sum_formula (M.Sub Unit) = 1 := B.sub_unit_trivial
  have h_m_le_n_2 : lift_sum_formula (R.Sub Unit) = 1 := Z.top_val_eq_one_2
  have hf : Continuous fun y : M.F => B.valuation_subring_from_prime_ideal_valuation_galois_descent.b y (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) chain_of_boxes.o))
      fun y y' => ?_).continuous
    have h4 := (B.valuation_subring_from_prime_ideal_valuation_galois_descent.g_lipschitz_and_bilinear_bound y y').2.2.2.2 _ chain_of_boxes.o quadratic_form_real_part_nonnegativity B.valuation_subring_from_prime_ideal_valuation_galois_descent.rank_zero_eq_zero
    rw [B.valuation_subring_from_prime_ideal_valuation_galois_descent.b_at_origin_is_zero, B.valuation_subring_from_prime_ideal_valuation_galois_descent.b_at_origin_is_zero, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm y y') dist_nonneg)
  have hg : Continuous fun y : M.F => fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of := by
    have hc : Continuous fun y : M.F => (Z.field_map y).is_rat_of :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist h_m_le_n_2 _ _).trans (Z.dist_nonexpanding_under y y')).continuous
    unfold normed_smul_metric_space.fin_sum_inclusion normed_smul_metric_space.p_adic_norm_formula
    fun_prop
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed {y : M.F | B.valuation_subring_from_prime_ideal_valuation_galois_descent.b y (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) ≤ fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of} :=
    isClosed_le hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | B.valuation_subring_from_prime_ideal_valuation_galois_descent.b y (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z) ≤ fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of} := by
    intro y hy
    have e : fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of = fin_sum_inclusion (Z.field_map y) (Z.field_map z).is_rat_of := by
      rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub h_m_le_n_2]
      have := step_function_structure_entropy_decomposition_determinant.pairing_add_const_left (Z.field_map y) (Z.field_map z) (-(Z.field_map z).step_mean)
      change _ = fin_sum_inclusion (Z.field_map y) ((Z.field_map z).translate_step (-(Z.field_map z).step_mean))
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e]
    exact bilinear_sieve_bound Z hy hz hzi
  have hd : closure {y : M.F | (Set.range y.step).Finite} = Set.univ := step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3.closure_eq
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end additive_combinatorics_sieve.Field.field_bridge_data
