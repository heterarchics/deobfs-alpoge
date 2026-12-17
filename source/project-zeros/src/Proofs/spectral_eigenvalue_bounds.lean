module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.approximation_transfer_2
public import Proofs.approximate_character_closeness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

private theorem eigenvalue_magnitude_bounds {A : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {h η : ℝ} (hh : h ≠ 0)
    (hη : η ≠ 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) (kernel_nonzero_2 : A.iterative_join h η j μ ≠ 0) :
    μ ∈ Set.Icc (|h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)))
      (|h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) := by
  set K : ℝ := |(k₀ : ℝ)| + |(k₁ : ℝ)| + 1 with hK
  have hne' : A j (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
    intro h0
    apply kernel_nonzero_2
    simp only [grid_function_type.iterative_join, hμ, ↓reduceIte, h0]
  have hk := hA.2.2.2 j _ hne'
  set x := Real.log (μ / h) / η with hx
  have hc1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have norm_inv_two_complex_le_one : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
  have transition_matrix_existence : ((k₀ : ℤ) : ℝ) ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hk.1
  have from_membership : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((k₁ : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at transition_matrix_existence from_membership
  have hxK : |x| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k₀ : ℝ), abs_nonneg (k₁ : ℝ)]
    · linarith [le_abs_self (k₁ : ℝ), abs_nonneg (k₀ : ℝ)]
  have nonvanishing_log_representation : Real.log (μ / |h|) = x * η := by
    rw [hx, div_mul_cancel₀ _ hη, ← Real.log_abs (μ / h), abs_div, abs_of_pos hμ]
  have hL : |Real.log (μ / |h|)| ≤ K * |η| := by
    rw [nonvanishing_log_representation, abs_mul]
    exact mul_le_mul_of_nonneg_right hxK (abs_nonneg η)
  rw [abs_le] at hL
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < |h| := abs_pos.mpr hh
  have hy : 0 < μ / |h| := div_pos hμ height_bound_with_discriminant_height_and_lattice_definitions
  have h1 : Real.exp (-(K * |η|)) ≤ μ / |h| := by
    rw [← Real.le_log_iff_exp_le hy]; exact hL.1
  have h2 : μ / |h| ≤ Real.exp (K * |η|) := by
    rw [← Real.log_le_iff_le_exp hy]; exact hL.2
  constructor
  · rw [le_div_iff₀ height_bound_with_discriminant_height_and_lattice_definitions] at h1; linarith
  · rw [div_le_iff₀ height_bound_with_discriminant_height_and_lattice_definitions] at h2; linarith

private theorem step_function_measurable_step_function_properties_3 (A : grid_function_type) (h η : ℝ) (j : ℕ) : Measurable (A.iterative_join h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (fun t : ℤ => A j (t - 1))).comp
    ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)).ceil)

private theorem eigenvalue_degenerate_case (A : grid_function_type) {h η : ℝ} (hz : h = 0 ∨ η = 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    A.iterative_join h η j μ = A j (-1) := by
  unfold grid_function_type.iterative_join
  rw [ite_eq_left_iff.mpr (fun h => absurd hμ h)]
  rcases hz with rfl | rfl <;> simp

private theorem inner_product_nonneg_shared_spectral {A B : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hB : B.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁)
    (h η : ℝ) (n : ℕ) : 0 ≤ zmod_equidistribution_main.energy_difference n (A.iterative_join h η) (B.iterative_join h η) := by
  have padic_val_bound : ∀ (C : grid_function_type), C.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ → ∀ j μ, (C.iterative_join h η j μ : ℝ) ≤ 1 := by
    intro C hC j μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact_mod_cast hC.2.1 j _
    · simp
  have key : ∀ j, 2 * ∫ μ in Set.Ioi (0 : ℝ), (A.iterative_join h η j μ : ℝ) * B.iterative_join h η j μ / μ ≤
      (∫ μ in Set.Ioi (0 : ℝ), (A.iterative_join h η j μ : ℝ) * A.iterative_join h η j μ / μ) +
        ∫ μ in Set.Ioi (0 : ℝ), (B.iterative_join h η j μ : ℝ) * B.iterative_join h η j μ / μ := by
    intro j
    by_cases hz : h = 0 ∨ η = 0
    · have e : ∀ C D : grid_function_type, ∫ μ in Set.Ioi (0 : ℝ), (C.iterative_join h η j μ : ℝ) * D.iterative_join h η j μ / μ =
          ((C j (-1) : ℝ) * D j (-1)) * ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ := by
        intro C D
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
        simp only [eigenvalue_degenerate_case C hz j μ hμ, eigenvalue_degenerate_case D hz j μ hμ]
        ring
      rw [e A B, e A A, e B B]
      have hI : 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ => inv_nonneg.mpr (le_of_lt hμ)
      nlinarith [mul_nonneg (sq_nonneg ((A j (-1) : ℝ) - B j (-1))) hI]
    · rw [not_or] at hz
      obtain ⟨hh, hη⟩ := hz
      set a0 : ℝ := |h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) with ha0
      set index_three : ℝ := |h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|) with corollary_Q
      have h_a0_pos_2 : 0 < a0 := mul_pos (abs_pos.mpr hh) (Real.exp_pos _)
      have hint : ∀ C D : grid_function_type, C.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ → D.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ →
          IntegrableOn (fun μ => (C.iterative_join h η j μ : ℝ) * D.iterative_join h η j μ / μ) (Set.Ioi 0) := by
        intro C D hC hD
        have hg : Integrable ((Set.Icc a0 index_three).indicator fun _ => a0⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const (c := a0⁻¹)).integrableOn_Icc.integrable_indicator measurableSet_Icc).restrict
        refine hg.mono' ?_ ?_
        · exact ((((step_function_measurable_step_function_properties_3 C h η j).coe_nnreal_real).mul
            ((step_function_measurable_step_function_properties_3 D h η j).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
          have hμ' : (0 : ℝ) < μ := hμ
          by_cases hc : C.iterative_join h η j μ = 0
          · simp only [hc, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr h_a0_pos_2.le) μ
          · have hmem := eigenvalue_magnitude_bounds hC hh hη j μ hμ' hc
            rw [Set.indicator_of_mem hmem]
            have derivation_valuation_transfer_from_hypotheses : (0 : ℝ) ≤ C.iterative_join h η j μ := NNReal.coe_nonneg _
            have hdn : (0 : ℝ) ≤ D.iterative_join h η j μ := NNReal.coe_nonneg _
            have hc1 := padic_val_bound C hC j μ
            have moller_column_decomposition := padic_val_bound D hD j μ
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg derivation_valuation_transfer_from_hypotheses hdn) hμ'.le)]
            calc (C.iterative_join h η j μ : ℝ) * D.iterative_join h η j μ / μ ≤ 1 / μ :=
                  div_le_div_of_nonneg_right (by nlinarith) hμ'.le
              _ ≤ 1 / a0 := one_div_le_one_div_of_le h_a0_pos_2 hmem.1
              _ = a0⁻¹ := one_div a0
      have hAB := hint A B hA hB
      rw [← integral_add (hint A A hA hA) (hint B B hB hB), ← integral_const_mul]
      refine setIntegral_mono_on (hAB.const_mul 2) ((hint A A hA hA).add (hint B B hB hB))
        measurableSet_Ioi fun μ hμ => ?_
      have hμ' : (0 : ℝ) < μ := hμ
      have e : (A.iterative_join h η j μ : ℝ) * A.iterative_join h η j μ / μ + (B.iterative_join h η j μ : ℝ) * B.iterative_join h η j μ / μ -
          2 * ((A.iterative_join h η j μ : ℝ) * B.iterative_join h η j μ / μ) =
          ((A.iterative_join h η j μ : ℝ) - B.iterative_join h η j μ) ^ 2 / μ := by
        field_simp
        ring
      have : 0 ≤ ((A.iterative_join h η j μ : ℝ) - B.iterative_join h η j μ) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ'.le
      linarith
  unfold zmod_equidistribution_main.energy_difference weighted_integral_sum_additive_combinatorics_sieve
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => key j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

private def average_element (A B : grid_function_type) : grid_function_type := (1 / 2 : ℝ≥0) • (A + B)

private theorem average_preserves_spectral_data {A B : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hB : B.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) :
    (average_element A B).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨hA1, hA2, coeff_map_2, homogeneous_ideal_mem⟩ := hA
  obtain ⟨hB1, etale_lifting_3, p_adic_instances, integrality_adjoint_kernel_2⟩ := hB
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · intro i j hij
    simp only [average_element, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA1 k hij) (hB1 k hij)) (by positivity)
  · simp only [average_element, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h1 := hA2 j k
    have h2 := etale_lifting_3 j k
    calc (1 / 2 : ℝ≥0) * (A j k + B j k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 1 := by norm_num
  · simp [average_element, coeff_map_2 j k hj, p_adic_instances j k hj]
  · by_cases ha : A j k = 0
    · have hb : B j k ≠ 0 := by
        intro hb
        apply kernel_nonzero_2
        simp [average_element, ha, hb]
      exact integrality_adjoint_kernel_2 j k hb
    · exact homogeneous_ideal_mem j k ha

private theorem midpoint_of_pair_evaluation_is_average (A B : grid_function_type) (h η : ℝ) :
    (average_element A B).iterative_join h η = (1 / 2 : ℝ≥0) • (A.iterative_join h η + B.iterative_join h η) := by
  funext j μ
  simp only [grid_function_type.iterative_join, average_element, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem existence_large_smooth_number {T lo U : ℝ} {q : ℕ} (hq : q ≠ 0) (hT : (10 : ℝ) ^ 5000 ≤ T)
    (hlo : lo + 30 * Real.log T ≤ U) (tail_in_u : Real.log q + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have he : Real.exp 1 ≤ T := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 := by
      calc (3 : ℝ) ≤ 10 := by norm_num
        _ = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (this.le.trans h3).trans hT
  have h_log_abs_norm : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]; exact he
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  set X : ℝ := max (Real.exp lo) ((q : ℝ) * T ^ 10) with hX
  have hX1 : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le integral_valued_implies_bounded_denominator t_plus_s1_ne) (le_max_right _ _)
  have h_log_height_nonneg_4 : 0 < X := by linarith
  refine ⟨⌈X⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr h_log_height_nonneg_4).ne'
  · exact le_trans (le_max_right _ _) (Nat.le_ceil X)
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos lo) (le_max_left _ _)
      _ ≤ Real.log ⌈X⌉₊ := Real.log_le_log h_log_height_nonneg_4 (Nat.le_ceil X)
  · have hc : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
      have := Nat.ceil_lt_add_one h_log_height_nonneg_4.le
      linarith
    have hcpos : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr h_log_height_nonneg_4
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_le_bound_2 : Real.log X ≤ max lo (Real.log q + 10 * Real.log T) := by
      rcases le_total (Real.exp lo) ((q : ℝ) * T ^ 10) with hm | hm
      · rw [hX, max_eq_right hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        exact le_max_right _ _
      · rw [hX, max_eq_left hm, Real.log_exp]
        exact le_max_left _ _
    calc Real.log ⌈X⌉₊ ≤ Real.log (2 * X) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) h_log_height_nonneg_4.ne'
      _ ≤ U := by
        rcases le_total lo (Real.log q + 10 * Real.log T) with hm | hm
        · rw [max_eq_right hm] at h_le_bound_2; linarith
        · rw [max_eq_left hm] at h_le_bound_2; linarith

private theorem sqrt_bound_by_o1 {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) :
    Real.sqrt (2 / sc.T + zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 50) ≤ o₁ sc := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set u : ℝ := o₁ sc with hu
  have hu0 : 0 ≤ u := by rw [hu, o₁, zmod_equidistribution_main.sieve_decay_power]; positivity
  have h_two_pow_bound : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ u := by
    rw [hu, o₁, zmod_equidistribution_main.sieve_decay_power, zmod_equidistribution_main.sieve_decay_power]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_pow_le_pow_48 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by rw [zmod_equidistribution_main.sieve_decay_power]; positivity
  have hs : (10 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) valuation_subring_integral.le]
    calc (10 : ℝ) ^ 2 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  have hs0 : 0 < Real.sqrt sc.T := by linarith
  have hu2 : (Real.sqrt sc.T)⁻¹ ≤ u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg valuation_subring_integral.le, hu, o₁, zmod_equidistribution_main.sieve_decay_power, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hTs : sc.T = Real.sqrt sc.T * Real.sqrt sc.T := (Real.mul_self_sqrt valuation_subring_integral.le).symm
  have h_ramsey_bound : 2 / sc.T ≤ u ^ 2 / 2 := by
    rw [hTs, div_le_iff₀ (by positivity)]
    have : 2 ≤ u ^ 2 / 2 * Real.sqrt sc.T * Real.sqrt sc.T := by
      have h1 : 1 ≤ u ^ 2 * Real.sqrt sc.T := by
        rw [inv_le_iff_one_le_mul₀ hs0] at hu2
        linarith [mul_comm (u ^ 2) (Real.sqrt sc.T)]
      nlinarith
    linarith
  have hsq : zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_pow_le_pow_48 h_two_pow_bound 2
  calc Real.sqrt (2 / sc.T + zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 50) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = u := Real.sqrt_sq hu0

private theorem sqrt_sum_shifted_bound {σ : Type} [Fintype σ] {d : σ → ℝ} {shifted_val_difference κ : ℝ} (hd : ∀ α, 0 ≤ d α) (iterated_deriv_eq : 0 ≤ shifted_val_difference)
    (hκ : 0 ≤ κ) (hs : ∑ α, d α ≤ Fintype.card σ * shifted_val_difference ^ 2) :
    Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ (shifted_val_difference + κ) * Real.sqrt (Fintype.card σ) := by
  set M : ℝ := (Fintype.card σ : ℝ) with matrix_def_proof
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have hsq : ∀ α, Real.sqrt (d α) ^ 2 = d α := fun α => Real.sq_sqrt (hd α)
  have hcs : (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun α => Real.sqrt (d α))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq] at this
    simpa [matrix_def_proof] using this
  have hS0 : 0 ≤ ∑ α, Real.sqrt (d α) := Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have h_sum_bound_23 : ∑ α, Real.sqrt (d α) ≤ M * shifted_val_difference := by
    have h2 : (∑ α, Real.sqrt (d α)) ^ 2 ≤ (M * shifted_val_difference) ^ 2 := by
      calc (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := hcs
        _ ≤ M * (M * shifted_val_difference ^ 2) := mul_le_mul_of_nonneg_left hs omega1_relation
        _ = (M * shifted_val_difference) ^ 2 := by ring
    nlinarith [h2, hS0, mul_nonneg omega1_relation iterated_deriv_eq]
  have exp_nilpotent_intertiner : ∑ α, (Real.sqrt (d α) + κ) ^ 2 = ∑ α, d α + 2 * κ * ∑ α, Real.sqrt (d α) + M * κ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, hsq, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, matrix_def_proof]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hle : ∑ α, (Real.sqrt (d α) + κ) ^ 2 ≤ ((shifted_val_difference + κ) * Real.sqrt M) ^ 2 := by
    rw [exp_nilpotent_intertiner, mul_pow, Real.sq_sqrt omega1_relation]
    nlinarith [mul_le_mul_of_nonneg_left h_sum_bound_23 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)]
  calc Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ Real.sqrt (((shifted_val_difference + κ) * Real.sqrt M) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (shifted_val_difference + κ) * Real.sqrt M := Real.sqrt_sq (mul_nonneg (add_nonneg iterated_deriv_eq hκ) (Real.sqrt_nonneg _))

theorem main_sieve_comparison_sieve_parity_and_spectral_tools : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (P' : σ → grid_function_type) (shifted_val_difference : ℝ),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ shifted_val_difference → (∀ α, (P' α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) →
    ∑ α, zmod_equidistribution_main.energy_difference sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P' α) ≤ Fintype.card σ * shifted_val_difference ^ 2 →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η P' q D R o (ε + shifted_val_difference + o₁ sc), s'.y = s.y := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val P' shifted_val_difference hT _ hSup hP coeff_complex_height_bound _ _ _ _ _ _ _ tail_in_u h_lo_nonneg_2 _ _
    hUT iterated_deriv_eq hP' hsum s
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    have h := h_lo_nonneg_2
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hcell : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q α) ((P' α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := fun α =>
    (hSup (P' α) (hP' α)).2 (q α) (coeff_complex_height_bound α) (by linarith [tail_in_u α])
  choose ζ' hζ' using hcell
  have box_extension_bound : ∀ α, corner_distance_structure (s.ζ α).toapproximation_data_field_sieve_construction (ζ' α).toapproximation_data_field_sieve_construction
      (Real.sqrt (zmod_equidistribution_main.energy_difference sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P' α)) +
        Real.sqrt (2 / sc.T + zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 50)) := by
    intro α X hX
    obtain ⟨Q, h_log_height_nonneg_2, hQq, h_exponent_bound_2, h_pow_le_5⟩ :=
      existence_large_smooth_number (NeZero.ne (q α)) hT.1 hlo (tail_in_u α)
    have : NeZero Q := ⟨h_log_height_nonneg_2⟩
    have h_log_q_upper : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hM := hSup (average_element (P α) (P' α)) (average_preserves_spectral_data (hP α) (hP' α))
    rw [midpoint_of_pair_evaluation_is_average] at hM
    obtain ⟨torsion_character_quotient_representation⟩ := (hSup (P α) (hP α)).1 Q h_exponent_bound_2 h_log_q_upper
    obtain ⟨six_condition_conjunction_structure⟩ := (hSup (P' α) (hP' α)).1 Q h_exponent_bound_2 h_log_q_upper
    obtain ⟨lie_exp_nilpotent_decomposition⟩ := hM.1 Q h_exponent_bound_2 h_log_q_upper
    obtain ⟨h_cell_distance_bound_2, h_zeta_pow⟩ := hM.2 (q α) (coeff_complex_height_bound α) (by linarith [tail_in_u α])
    exact zmod_equidistribution_main.closeness_of_characters_with_smoothness hQq pair_second_component hT torsion_character_quotient_representation six_condition_conjunction_structure lie_exp_nilpotent_decomposition h_zeta_pow (s.good α) (hζ' α) hX
  have hpi := corner_distance_structure.iInf_mem_x (F := fun α => (s.ζ α).toapproximation_data_field_sieve_construction) (F' := fun α => (ζ' α).toapproximation_data_field_sieve_construction) box_extension_bound
  have hd : ∀ α, 0 ≤ zmod_equidistribution_main.energy_difference sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P' α) := fun α =>
    inner_product_nonneg_shared_spectral (hP α) (hP' α) h η sc.n
  have h_nonneg_expression : 0 ≤ Real.sqrt (2 / sc.T + zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 50) := Real.sqrt_nonneg _
  have hsq := sqrt_sum_shifted_bound hd iterated_deriv_eq h_nonneg_expression hsum
  have hκ := sqrt_bound_by_o1 hT
  refine ⟨{ ζ := ζ', good := hζ', y := s.y, rat := s.rat, Z_satisfies_relation := ?_ }, rfl⟩
  intro X hX
  have h1 := s.Z_satisfies_relation X hX
  have h2 := hpi X hX
  have omega1_relation : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  calc dist (s.y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X)
      ≤ dist (s.y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y X) +
        dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ) + (shifted_val_difference + Real.sqrt (2 / sc.T + zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 50)) *
        Real.sqrt (Fintype.card σ) := add_le_add h1 (h2.trans hsq)
    _ ≤ (ε + shifted_val_difference + o₁ sc) * Real.sqrt (Fintype.card σ) := by nlinarith

end spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools
