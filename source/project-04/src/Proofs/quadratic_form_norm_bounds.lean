import Proofs.cone_bound_implication_chain
import Proofs.holomorphic_unit_ball_extension

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private lemma norm_sq_le_quadratic_form_cone_bound_implication_chain (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fatou_component : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) fatou_component 2
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt h0

private lemma quadratic_form_le_card_norm_sq (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  calc squared_norm_sum_main_multivariable_approximation v ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma cone_squared_norm_nonnegativity (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma pairing_scalar_invariance (y V : complex_vector_main_multivariable_approximation N) (c : ℂ) : normalized_schur_complement y (c • V) = ‖c‖ ^ 2 * normalized_schur_complement y V := by
  simp only [normalized_schur_complement, norm_sq_smul_norm_sq_properties_and_scaling, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma derivative_integral_bound_cone_bound_implication_chain (hD : scaling_log_bound) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} {x : complex_vector_main_multivariable_approximation N} {ε : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} (hφ : smooth_scale_invariant φ) (hε : 0 < ε)
    (hX : C.minimizer_condition δ φ ε x X) :
    ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      winding_number_integral X - ∫ z in ball (0 : ℂ) r, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ≤ K * (1 - r) := by
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  set f := normalized_schur_complement (X 0) (deriv X 0) with hf
  refine ⟨2 * (|f| + |b * winding_number_integral X|) / ε, by positivity, fun r hr1 norm_inv_two_real_le_one => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hadm, lift_zeros_mod_nilpotent, hch⟩ := hb x X hX.1 r ⟨hr0, norm_inv_two_real_le_one⟩
  have hg := hX.2 _ hadm
  have h_diff_at_zero_2 : DifferentiableAt ℂ X 0 :=
    hX.1.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have homogeneous_poly_deriv_at_zero : deriv (fun z => X (r * z)) 0 = (r : ℂ) • deriv X 0 := by
    have hh : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h_log_height_nonneg_3 : HasDerivAt X (deriv X 0) ((fun z : ℂ => (r : ℂ) * z) 0) := by
      simpa using h_diff_at_zero_2.hasDerivAt
    exact (h_log_height_nonneg_3.scomp (0 : ℂ) hh).deriv
  simp only [kahler_pair.modified_energy_functional, mul_zero, homogeneous_poly_deriv_at_zero, pairing_scalar_invariance, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    lift_zeros_mod_nilpotent] at hg
  rw [← hf] at hg
  have h_log_nonneg_14 : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le norm_inv_two_real_le_one.le)
  have nonvanishing_log_representation : -Real.log r ≤ 2 * (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have h3 : 0 < r⁻¹ := inv_pos.2 hr0
    nlinarith
  have h1 : (1 - r ^ 2) * f ≤ (1 - r ^ 2) * |f| :=
    mul_le_mul_of_nonneg_left (le_abs_self f) (by nlinarith)
  have h2 : (1 - r ^ 2) * |f| ≤ 2 * (1 - r) * |f| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg f)
  have h3 : C.weighted_log_integral δ φ (fun z => X (r * z)) - C.weighted_log_integral δ φ X ≤ b * winding_number_integral X * (-Real.log r) := by
    have := neg_abs_le (C.weighted_log_integral δ φ X - C.weighted_log_integral δ φ fun z => X (r * z))
    linarith
  have h4 : b * winding_number_integral X * (-Real.log r) ≤ |b * winding_number_integral X| * (2 * (1 - r)) :=
    mul_le_mul (le_abs_self _) nonvanishing_log_representation h_log_nonneg_14 (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith

private lemma deriv_norm_bound_on_ball (hE : derivative_norm_integral_bound) (hD : scaling_log_bound) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} {x : complex_vector_main_multivariable_approximation N} {ε : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} (hφ : smooth_scale_invariant φ) (hε : 0 < ε)
    (hX : C.minimizer_condition δ φ ε x X) :
    ∃ M, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := derivative_integral_bound_cone_bound_implication_chain hD hφ hε hX
  set e : ℂ → ℝ := fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) with he
  have h_e_def_2 : winding_number_integral X = ∫ z in ball (0 : ℂ) 1, e z := rfl
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  have kernel_nonzero : ∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1.1.2 z hz).1.1
  have hint : IntegrableOn e (ball 0 1) := hX.1.2.2
  have he0 : ∀ z, 0 ≤ e z := fun z => div_nonneg (cone_squared_norm_nonnegativity _) (cone_squared_norm_nonnegativity _)
  obtain ⟨b', hb'⟩ := hE N (winding_number_integral X)
  have h_radius_bound_3 : ∀ a : ℂ, 2 / 3 ≤ ‖a‖ → ‖a‖ < 1 → e a * (1 - ‖a‖) ≤ 6 * |b'| * K := by
    intro a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer
    set s := (1 - ‖a‖) / 2 with h_s_def
    set r := (3 * ‖a‖ - 1) / 2 with h_r_def
    have hs : 0 < s := by linarith
    have hsub : ball a s ⊆ ball 0 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le z a
      linarith
    have h_ball_subset_5 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball a s) (ball (0 : ℂ) r) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hz'
      have h := norm_sub_norm_le a z
      rw [norm_sub_rev] at h
      linarith
    have hI : ∫ z in ball a s, e z ≤ winding_number_integral X - ∫ z in ball (0 : ℂ) r, e z := by
      have hu := setIntegral_union hdisj measurableSet_ball (hint.mono_set hsub) (hint.mono_set h_ball_subset_5)
      have hm : ∫ z in ball a s ∪ ball 0 r, e z ≤ ∫ z in ball (0 : ℂ) 1, e z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z)
          (union_subset hsub h_ball_subset_5).eventuallyLE
      rw [h_e_def_2]
      linarith
    have hIE : ∫ z in ball a s, e z ≤ winding_number_integral X := by
      rw [h_e_def_2]
      exact setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z) hsub.eventuallyLE
    have hb_applied := hb' X a s hs (hd.mono hsub) (fun z hz => kernel_nonzero z (hsub hz)) (hint.mono_set hsub) hIE
    have hT := hK r (by linarith) (by linarith)
    have hI0 : 0 ≤ ∫ z in ball a s, e z := setIntegral_nonneg measurableSet_ball fun z _ => he0 z
    have h5 : b' * ∫ z in ball a s, e z ≤ |b'| * ∫ z in ball a s, e z :=
      mul_le_mul_of_nonneg_right (le_abs_self b') hI0
    have reduction_coordinate_height_dichotomy : |b'| * ∫ z in ball a s, e z ≤ |b'| * (K * (1 - r)) :=
      mul_le_mul_of_nonneg_left (hI.trans hT) (abs_nonneg _)
    have h7 : s * (s * e a) ≤ s * (3 * |b'| * K) := by
      have z_sub_x_ne_zero : 1 - r = 3 * s := by linarith
      rw [z_sub_x_ne_zero] at reduction_coordinate_height_dichotomy
      linarith
    have h_sub_ne_zero := le_of_mul_le_mul_left h7 hs
    have eval_sum_result : e a * (1 - ‖a‖) = 2 * (s * e a) := by rw [h_s_def]; ring
    linarith
  have h_compact : IsCompact (closedBall (0 : ℂ) (2 / 3)) := isCompact_closedBall _ _
  have h_ball_subset_4 : closedBall (0 : ℂ) (2 / 3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (deriv X) (ball 0 1) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨D, hD⟩ := h_compact.exists_bound_of_continuousOn (hdc.mono h_ball_subset_4)
  obtain ⟨z0, norm_nonneg_z, exists_orthogonal_nilpotent_element⟩ := h_compact.exists_isMinOn (nonempty_closedBall.2 (by norm_num))
    (continuous_norm.comp_continuousOn (hd.continuousOn.mono h_ball_subset_4))
  have hm : 0 < ‖X z0‖ := norm_pos_iff.2 (kernel_nonzero z0 (h_ball_subset_4 norm_nonneg_z))
  refine ⟨max (6 * |b'| * K * N) (D ^ 2 / ‖X z0‖ ^ 2), fun a ha => ?_⟩
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  by_cases imaginary_part_inequality : 2 / 3 ≤ ‖a‖
  · have h1 := h_radius_bound_3 a imaginary_part_inequality ha'
    have hpos : 0 < squared_norm_sum_main_multivariable_approximation (X a) :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (kernel_nonzero a ha); positivity) (norm_sq_le_quadratic_form_cone_bound_implication_chain _)
    have hq : squared_norm_sum_main_multivariable_approximation (deriv X a) = e a * squared_norm_sum_main_multivariable_approximation (X a) := (div_mul_cancel₀ _ hpos.ne').symm
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ squared_norm_sum_main_multivariable_approximation (deriv X a) * (1 - ‖a‖) :=
          mul_le_mul_of_nonneg_right (norm_sq_le_quadratic_form_cone_bound_implication_chain _) (by linarith)
      _ = (e a * (1 - ‖a‖)) * squared_norm_sum_main_multivariable_approximation (X a) := by rw [hq]; ring
      _ ≤ (6 * |b'| * K) * (N * ‖X a‖ ^ 2) :=
          mul_le_mul h1 (quadratic_form_le_card_norm_sq _) hpos.le (by positivity)
      _ = (6 * |b'| * K * N) * ‖X a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have intertwining_structured_decomposition_partition_2 : a ∈ closedBall (0 : ℂ) (2 / 3) := mem_closedBall_zero_iff.2 (by linarith)
    have algebra_map_prod := hD a intertwining_structured_decomposition_partition_2
    have integrality_from_condition : ‖X z0‖ ≤ ‖X a‖ := isMinOn_iff.1 exists_orthogonal_nilpotent_element a intertwining_structured_decomposition_partition_2
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ D ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) algebra_map_prod 2) (by linarith [norm_nonneg a]) (by linarith)
            (sq_nonneg _)
      _ = D ^ 2 / ‖X z0‖ ^ 2 * ‖X z0‖ ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ ≤ D ^ 2 / ‖X z0‖ ^ 2 * ‖X a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le integrality_from_condition 2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem prop_h_instance_main_multivariable_approximation : prop_h_cone_bound_implication_chain := by
  intro _ hE hD N n C δ φ x ε X hφ hε hX
  obtain ⟨M, hM⟩ := deriv_norm_bound_on_ball hE hD hφ hε hX
  have hS : IsClosed {y : complex_vector_main_multivariable_approximation N | ∀ j, MvPolynomial.eval y (C.eqn j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  obtain ⟨Y, h_continuous_ext, hYX, norm_imag_bound, B, hB⟩ := bounded_height_framework.main_multivariable_approximation.scaled_path_estimates.continuous_nonvanishing_extension hS hd
    (fun z hz => (hX.1.1.2 z hz).1.2) (hX.1.1.2 0 (mem_ball_self one_pos)).1.1 hM
  have h_diff_at_7 : DifferentiableOn ℂ Y (ball 0 1) := hd.congr fun z hz => hYX hz
  refine ⟨Y, ⟨h_continuous_ext, h_diff_at_7, ?_⟩, hYX, fun z hz => ⟨(norm_imag_bound z hz).2, (norm_imag_bound z hz).1⟩⟩
  have homogeneous_poly_deriv_at_zero : EqOn (deriv Y) (deriv X) (ball 0 1) := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hYX).deriv_eq
  refine (hX.1.2.2.const_mul ((N : ℝ) * B ^ 2)).mono'
    (((h_diff_at_7.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  have h_xc_apply : X z ≠ 0 := (hX.1.1.2 z hz).1.1
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation (X z) := lt_of_lt_of_le (by positivity) (norm_sq_le_quadratic_form_cone_bound_implication_chain (X z))
  have hXB : ‖X z‖ ≤ B := hYX hz ▸ hB z (ball_subset_closedBall hz)
  rw [homogeneous_poly_deriv_at_zero hz, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv X z‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (deriv X z) := norm_sq_le_quadratic_form_cone_bound_implication_chain _
    _ = squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) * squared_norm_sum_main_multivariable_approximation (X z) := by field_simp
    _ ≤ squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) * (N * B ^ 2) :=
        mul_le_mul_of_nonneg_left ((quadratic_form_le_card_norm_sq _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hXB 2) (Nat.cast_nonneg _)))
          (div_nonneg (cone_squared_norm_nonnegativity _) hpos.le)
    _ = N * B ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) := mul_comm _ _

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
