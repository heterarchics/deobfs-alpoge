module
public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.l2_tower_comparison_bound
public import Proofs.bilinear_form_lower_bound
public import Proofs.weighted_integral_cone
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.sieve_error_lower_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

private theorem integrable_on_f_over_mu {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ μ, 0 ≤ f μ)
    (h1 : ∀ μ, f μ ≤ 1) {Y : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Y) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hg (hf.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  by_cases h : f μ = 0
  · simp only [h, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs μ h), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (h0 μ) hμ0.le), div_eq_mul_inv]
    calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact h1 μ
      _ = μ⁻¹ := one_mul _

private theorem shifted_sequence_decomposition (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0)
    (hi1 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) * (a m μ - θ : ℝ≥0) / μ) (Set.Ioi 0))
    (norm_inv_two_i_complex_le_one : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) / μ) (Set.Ioi 0)) :
    weighted_integral_sum_additive_combinatorics_sieve n a (fun m μ => a m μ - θ) =
      weighted_integral_sum_additive_combinatorics_sieve n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) + θ * single_weight_integral_sum n (fun m μ => a m μ - θ) := by
  unfold weighted_integral_sum_additive_combinatorics_sieve single_weight_integral_sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul, ← integral_add (hi1 m) ((norm_inv_two_i_complex_le_one m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  rcases le_total θ (a m μ) with h | h
  · simp only [NNReal.coe_sub h]
    ring
  · simp only [tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring

private theorem power_bound_inequality_sieve_error_lower_bound {T N θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hN : N ≤ T ^ (1 / 2000 : ℝ))
    (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ 1) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) + 10 * T ^ (-((1 / 3 : ℝ) ^ 1)) * N + θ * (1 / T) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  set s := T ^ (-(1 / 3 : ℝ) + 1 / 2000) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ s := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have he0 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by positivity
  have heN : T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ s := by
    have hN' : N ≤ T ^ (1 / 2000 : ℝ) := hN
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hN' he0
      _ = s := by rw [hs, ← Real.rpow_add valuation_subring_integral]; norm_num
  have hinv : 1 / T ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_eventually_3 : θ * (1 / T) ≤ s := by
    have : 0 ≤ 1 / T := by positivity
    nlinarith
  have h12 : (12 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : (12 : ℝ) ^ (100 : ℝ) ≤ T := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ hT
      calc (12 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (200 : ℕ) := by norm_num
        _ ≤ (10 : ℝ) ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (12 : ℝ) = ((12 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
      _ ≤ T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hfin : T ^ (1 / 100 : ℝ) * s ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    rw [hs, ← Real.rpow_add valuation_subring_integral]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  nlinarith

theorem main_lower_bound_sieve_error_lower_bound (hT : sieve_condition sc) {θ : ℝ≥0} (hθ : θ ≤ 1) {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (approx_cond_transform : w.field_sieve_data sc Q a) (shifted_approximation_cond : w.field_sieve_data sc Q fun m μ => a m μ - θ) (h_approx_cond_q2 : w.field_sieve_data sc Q₂ a)
    {ζ : structure_with_cell_distance_bound w sc q a} {h_shifted_approx_struct : structure_with_cell_distance_bound w sc q fun m μ => a m μ - θ} (hζ : approximation_structure_zmod_equidistribution_main ζ) (h_range_base : approximation_structure_zmod_equidistribution_main h_shifted_approx_struct)
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) - sieve_decay_power sc 2 ≤
      inner_product_form ((scale_tower θ ζ.toapproximation_data_field_sieve_construction).Y X) (h_shifted_approx_struct.Y X) := by
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  set height_cardinality_instances : ℝ := sc.T ^ (1 / 2000 : ℝ) with sc_reaches_class_def
  have h_sc_reaches : 1 ≤ height_cardinality_instances := Real.one_le_rpow analytic_approx (by norm_num)
  have h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have kronecker_delta_index_expr : height_cardinality_instances ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [sc_reaches_class_def, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have gram_det_result : ∀ {c : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc Q c), weighted_integral_sum_additive_combinatorics_sieve sc.n c c ≤ height_cardinality_instances ^ 2 := by
    intro c J
    have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.lo_bounded_by_Y⟩
    rw [kronecker_delta_index_expr]
    exact (self_bound_by_log J.iterative_join.1 J.le_one h_r_bound_le_qy hs).trans hT.2.1
  have hga := gram_det_result approx_cond_transform
  have hgr := gram_det_result shifted_approximation_cond
  have hle : Le (zmod_add_from_other_mod Q q) approx_cond_transform.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ζ.toapproximation_data_field_sieve_construction (sieve_decay_power sc 1) :=
    l2_comparison_with_zeta (fun m μ => le_refl (a m μ)) approx_cond_transform approx_cond_transform hQ₂ h_q2_ne_q h_approx_cond_q2 hζ hQ pair_second_component hT
  have hy : ∀ X : product_finite_type → ZMod q, uniform_random_variable X → norm_from_origin (ζ.toapproximation_data_field_sieve_construction.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X' hX'
    have h1 := (abs_le.mp (hζ.sq_norm_eq_integral_sq X' hX')).2
    have hsq : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    have h_class_sq_bound : height_cardinality_instances ^ 2 ≤ sc.T - 1 := by
      rw [kronecker_delta_index_expr]
      have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (2 : ℝ) ≤ sc.T := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (le_trans (by norm_num : ((2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
      nlinarith
    have hinv : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
    have hn2 : norm_from_origin (ζ.toapproximation_data_field_sieve_construction.Y X') ^ 2 ≤ (sc.T ^ (1 / 2 : ℝ)) ^ 2 := by
      show norm_from_origin (ζ.Y X') ^ 2 ≤ _
      rw [hsq]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hn2
  have hip := bilinear_form_lower_bound_zmod_equidistribution_main hT h_sc_reaches h_le_t_6 hga hgr (id : ZMod q → ZMod q)
    (by simpa using matrix_word_data.equiv_is_valid (Equiv.refl (ZMod q))) approx_cond_transform ζ.toapproximation_data_field_sieve_construction hy hle hQ pair_second_component shifted_approximation_cond h_range_base hX
  obtain ⟨E, -, h_eval_ne_prob⟩ := exists_independent_rename Unit hX.1
  obtain ⟨B, hB, -⟩ := uniform_random_variable.indep_implies_exists_basis hX h_eval_ne_prob.symm
  have hfix : stabilizer_of_coloring X (ζ.Y X) := ζ.fix X hX
  have hfr : stabilizer_of_coloring X (h_shifted_approx_struct.Y X) := h_shifted_approx_struct.fix X hX
  have h_k_g_snd : (scale_tower θ ζ.toapproximation_data_field_sieve_construction).Y X = preserves_truncation X (ζ.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := eq_G_minus hB hfix θ
  have h_vf_bound := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed X).1 (fixed_set_of_cocycle_nonempty_closed X).2 (ζ.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)).2.2.1
    (h_shifted_approx_struct.Y X) hfr
  have height_product_bound_height_invariance_and_dependence := additive_pairing (h_shifted_approx_struct.Y X) (ζ.Y X) (θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
  have aeval_homogeneous_scaling_span_integrality_transcendence : inner_product_form (h_shifted_approx_struct.Y X) (θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = θ * inner_product_form (h_shifted_approx_struct.Y X) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    have h := smul_invariant_dist 1 θ (h_shifted_approx_struct.Y X) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
    rw [one_smul, NNReal.coe_one, one_mul] at h
    exact h
  have h_main_implication_2 : B.is_pull_family (h_shifted_approx_struct.Y X) := hfr.on hB.ge
  have h_weyl_norm := ((partition_block.top_relation (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B).step_partition_characterization _).1 (partition_block.predicate_implies_measure_equality h_main_implication_2)
  rw [hB.top] at h_weyl_norm
  have coeff_in_filter_shifted := (abs_le.mp (h_range_base.zmod_equidist_cond X hX)).2
  have hs : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(shifted_approximation_cond.supp m μ (by exact_mod_cast h)).1, lt_of_lt_of_le (shifted_approximation_cond.supp m μ (by exact_mod_cast h)).2 sc.lo_bounded_by_Y⟩
  have hmeas : ∀ m, Measurable fun μ => ((a m μ - θ : ℝ≥0) : ℝ) := fun m =>
    measurable_coe_nnreal_real.comp (shifted_approximation_cond.iterative_join.1 m)
  have padic_val_bound : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≤ 1 := fun m μ => by exact_mod_cast shifted_approximation_cond.le_one m μ
  have fiber_product_construction := shifted_sequence_decomposition sc.n a θ
    (fun m => integrable_on_f_over_mu ((hmeas m).mul (hmeas m)) (fun μ => by positivity)
      (fun μ => by nlinarith [padic_val_bound m μ, NNReal.coe_nonneg (a m μ - θ)])
      (fun μ h => hs m μ (by rintro h'; exact h (by rw [h', zero_mul]))))
    (fun m => integrable_on_f_over_mu (hmeas m) (fun μ => by positivity) (padic_val_bound m) (hs m))
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have h_j_bound_2 := power_bound_inequality_sieve_error_lower_bound hT.1 (le_refl height_cardinality_instances) h_siegel_exists h_theta_le_bound_2
  have h_m_theta_bound : (θ : ℝ) * inner_product_form (h_shifted_approx_struct.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤
      θ * single_weight_integral_sum sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) h_siegel_exists
  have h_mul_le_pow_2 : (θ : ℝ) * inner_product_form (h_shifted_approx_struct.Y X) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) =
      -((θ : ℝ) * inner_product_form (h_shifted_approx_struct.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)) := by
    linear_combination (θ : ℝ) * h_weyl_norm
  have inner_product_bound_2 : inner_product_form (ζ.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (h_shifted_approx_struct.Y X) ≤
      inner_product_form (preserves_truncation X (ζ.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)) (h_shifted_approx_struct.Y X) := h_vf_bound
  have h_triple_bound_2 : weighted_integral_sum_additive_combinatorics_sieve sc.n a (fun m μ => a m μ - θ) - sieve_decay_power sc 1 - 10 * sieve_decay_power sc 1 * height_cardinality_instances ≤
      inner_product_form (ζ.Y X) (h_shifted_approx_struct.Y X) := hip
  rw [h_k_g_snd]
  have hc1 : inner_product_form (h_shifted_approx_struct.Y X) (ζ.Y X) = inner_product_form (ζ.Y X) (h_shifted_approx_struct.Y X) := inner_symm_normed_cone_structure _ _
  have norm_inv_two_complex_le_one := inner_symm_normed_cone_structure (ζ.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (h_shifted_approx_struct.Y X)
  unfold sieve_decay_power at h_triple_bound_2 ⊢
  linarith

end spectral_character_approximation.zmod_equidistribution_main.sieve_error_lower_bound
