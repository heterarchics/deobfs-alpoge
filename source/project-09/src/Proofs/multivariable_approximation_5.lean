import Proofs.viscosity_solution_equiv
import Proofs.lintegral_unit_ball
import Proofs.mean_value_holomorphic_bound
import Proofs.local_root_sections
import Proofs.sesquilinear_form_props

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

open lintegral_decomposition_and_bounds mean_value_inequality_2 local_root_sections tail_norm_sesquilinear_inequality

variable {n : ℕ}

private lemma norm_sq_nonneg_norm_sq_properties_and_scaling {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma eval_denom_positive (Z : implicit_function_data_main_multivariable_approximation n) (a : ℕ) {ξ : complex_vector_main_multivariable_approximation n} (h : MvPolynomial.eval ξ Z.abbrev_polynomial_in_X ≠ 0) :
    0 < Z.distance_p1X_2L a ξ := by
  have h2 : 0 < 2 + squared_norm_sum_main_multivariable_approximation ξ := by have := norm_sq_nonneg_norm_sq_properties_and_scaling ξ; linarith
  exact pow_pos (div_pos (norm_pos_iff.mpr h) (pow_pos h2 a)) a

private lemma eval_denom_bounded_below_on_compact (Z : implicit_function_data_main_multivariable_approximation n) (a : ℕ) {K : Set (complex_vector_main_multivariable_approximation n)} (hK : IsCompact K)
    (hd : ∀ ξ ∈ K, MvPolynomial.eval ξ Z.abbrev_polynomial_in_X ≠ 0) : ∃ γ > 0, ∀ ξ ∈ K, γ ≤ Z.distance_p1X_2L a ξ := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact ⟨1, one_pos, by simp⟩
  have h2 : Continuous fun ξ : complex_vector_main_multivariable_approximation n => 2 + squared_norm_sum_main_multivariable_approximation ξ := by unfold squared_norm_sum_main_multivariable_approximation; fun_prop
  have hc : ContinuousOn (Z.distance_p1X_2L a) K := by
    refine Continuous.continuousOn ?_
    unfold implicit_function_data_main_multivariable_approximation.distance_p1X_2L
    refine Continuous.pow (Continuous.div (MvPolynomial.continuous_eval _).norm (h2.pow a) fun ξ => ?_) a
    exact pow_ne_zero _ (by have := norm_sq_nonneg_norm_sq_properties_and_scaling ξ; linarith)
  obtain ⟨x, hx, exists_orthogonal_nilpotent_element⟩ := hK.exists_isMinOn kernel_nonzero hc
  exact ⟨Z.distance_p1X_2L a x, eval_denom_positive Z a (hd x hx), fun ξ hξ => exists_orthogonal_nilpotent_element hξ⟩

private lemma local_lower_bound_on_compact {f : complex_vector_main_multivariable_approximation n → ℝ} {K U : Set (complex_vector_main_multivariable_approximation n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ y ∈ U, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ f z) : ∃ b, ∀ y ∈ K, b ≤ f y := by
  refine hK.induction_on (p := fun s => ∃ b, ∀ y ∈ s, b ≤ f y) ⟨0, by simp⟩
    (fun s u transcendence_basis_implies_intermediate_field_generation ⟨b, hb⟩ => ⟨b, fun y hy => hb y (transcendence_basis_implies_intermediate_field_generation hy)⟩)
    (fun s u ⟨b, hb⟩ ⟨c, hc⟩ => ⟨min b c, fun y hy => hy.elim (fun h => (min_le_left _ _).trans (hb y h))
      (fun h => (min_le_right _ _).trans (hc y h))⟩) (fun y hy => ?_)
  obtain ⟨b, hb⟩ := hf y (hKU hy)
  exact ⟨{z | b ≤ f z}, mem_nhdsWithin_of_mem_nhds hb, b, fun z hz => hz⟩

private lemma coeff_zero_outside_tsupport {g : complex_vector_main_multivariable_approximation n → ℂ} {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∉ tsupport g) :
    (squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j)) = 0 := by
  have h0 : fderiv ℝ g ξ = 0 := by
    by_contra h
    exact hξ (support_fderiv_subset ℝ h)
  simp [squared_norm_sum_main_multivariable_approximation, complex_holomorphic_derivative, h0]

private lemma mean_value_inequality_one_var (hHL : cauchy_integral_torus) {Ω : Set (complex_vector_main_multivariable_approximation (n + 1))} (sym_implies : IsOpen Ω) {K : complex_vector_main_multivariable_approximation (n + 1) → ℂ}
    (hK : DifferentiableOn ℂ K Ω) (ξ : complex_vector_main_multivariable_approximation n) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ s ∈ ball c ρ, (Fin.cons s ξ : complex_vector_main_multivariable_approximation (n + 1)) ∈ Ω) (Φ : complex_vector_main_multivariable_approximation (n + 1) → ENNReal) {e : ℝ}
    (hΦ : ∀ s ∈ ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) ≤ Φ (Fin.cons s ξ)) :
    ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi ≤ ∫⁻ s, Φ (Fin.cons s ξ) := by
  calc ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi
      = ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2) * NNReal.pi * ENNReal.ofReal e := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ (∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2)) * ENNReal.ofReal e := by
        gcongr; exact mean_value_inequality_mean_value_inequality_3 hHL sym_implies hK ξ c hρ hsub
    _ = ∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext s; rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ s in ball c ρ, Φ (Fin.cons s ξ) := setLIntegral_mono' measurableSet_ball hΦ
    _ ≤ ∫⁻ s, Φ (Fin.cons s ξ) := setLIntegral_le_lintegral _ _

private lemma lintegral_linear_bound {α : Type} [MeasurableSpace α] {μ : Measure α} {f f₁ f₂ : α → ENNReal}
    (h : ∀ x, f x ≤ 2 * f₁ x + 2 * f₂ x) (hf₁ : AEMeasurable f₁ μ) :
    ∫⁻ x, f x ∂μ ≤ 2 * ∫⁻ x, f₁ x ∂μ + 2 * ∫⁻ x, f₂ x ∂μ := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (2 * f₁ x + 2 * f₂ x) ∂μ := lintegral_mono h
    _ = ∫⁻ x, 2 * f₁ x ∂μ + ∫⁻ x, 2 * f₂ x ∂μ := lintegral_add_left' (hf₁.const_mul 2) _
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

theorem main_implication_chain_result_main_multivariable_approximation : prop_implication_chain_j_main_multivariable_approximation := by
  intro hL hHL hP h_intro_18 hS hT n Z
  obtain ⟨Ω, root, a, h_root, bounded_integral_power_and_root, h_integral_power_root, hdisc⟩ := hT n Z
  have sym_implies : IsOpen Ω := h_root.1
  have h_cone_admissibility : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.cone_set := fun q hq => (h_integral_power_root q hq).1
  have sieve_nonzero_cond : ∀ p ∈ Z.cone_set, 0 < Z.distance_p1X_2L a p.1 := fun p hp => eval_denom_positive Z a hp.2
  have hsq : ∀ p ∈ Z.cone_set, Real.sqrt (Z.distance_p1X_2L a p.1) ^ 2 = Z.distance_p1X_2L a p.1 := fun p hp =>
    Real.sq_sqrt (sieve_nonzero_cond p hp).le
  have ball_weighted_finsupp : ∀ p ∈ Z.cone_set, ∀ s ∈ ball p.2 (Real.sqrt (Z.distance_p1X_2L a p.1)),
      (Fin.cons s p.1 : complex_vector_main_multivariable_approximation (n + 1)) ∈ Ω ∧ root (Fin.cons s p.1) = p.2 := by
    intro p hp s hs
    refine hdisc p hp s ?_
    rw [mem_ball, dist_eq_norm] at hs
    rw [← hsq p hp]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero
  refine ⟨a, fun U t y₀ r ht hU => ?_⟩
  have h_finsupp_membership : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.cone_set := ht.2.2
  obtain ⟨γ, hγ, eval_denom_bound⟩ := eval_denom_bounded_below_on_compact Z a (isCompact_closedBall y₀ r) fun ξ hξ => (h_finsupp_membership ξ (hU hξ)).2
  obtain ⟨M₀, h_continuous_bound⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ : complex_vector_main_multivariable_approximation n => (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ 2) (by unfold squared_norm_sum_main_multivariable_approximation; fun_prop)
  set M := max M₀ 0
  have hM : ∀ ξ ∈ closedBall y₀ r, (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ 2 ≤ M := fun ξ hξ =>
    (le_abs_self _).trans ((h_continuous_bound ξ hξ).trans (le_max_left _ _))
  have omega1_relation : 0 ≤ M := le_max_right _ _
  refine ⟨Real.toNNReal (2 * M / γ), fun w l g hw hl hg => ?_⟩
  set S : Set (complex_vector_main_multivariable_approximation (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_s_def_2
  set G : complex_vector_main_multivariable_approximation (n + 1) → ℂ := S.indicator fun q => g (Fin.tail q) with h_indicator_def
  set F : complex_vector_main_multivariable_approximation (n + 1) → ℝ := S.indicator fun q =>
    (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q)) ^ 2 / l * squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g (Fin.tail q) (standard_basis_vector_main_multivariable_approximation j) with h_squared_norm_bound
  set φ : complex_vector_main_multivariable_approximation (n + 1) → ℝ := fun q => l * Real.log (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q)) with phi_def_2
  set W : complex_vector_main_multivariable_approximation (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_weight_def
  have heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') :=
    fun q hq h1 h2 => root_local_agreement Z hS sym_implies bounded_integral_power_and_root h_cone_admissibility ht hq h1 h2
  have h_subharmonic : subharmonic_on_domain Ω W := plurisubharmonicity_of_composition Z hS hL hP sym_implies bounded_integral_power_and_root h_cone_admissibility hw
  have hD : valuation_bound_def Ω G F φ :=
    main_integral_inequality_on_simplex hL sym_implies bounded_integral_power_and_root.continuousOn ht.1 ht.2.1.continuousOn heq hU hg hl
  obtain ⟨H, hH, hest⟩ := h_intro_18 (n + 1) Ω G F φ W h_root h_subharmonic hD

  have analytic_at_squared_norm : Continuous fun v : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation v := by unfold squared_norm_sum_main_multivariable_approximation; fun_prop
  have htail : Continuous fun q : complex_vector_main_multivariable_approximation (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply _
  have h_phi_nonneg : ∀ q, 0 ≤ φ q := fun q =>
    mul_nonneg hl.le (Real.log_nonneg (by have := norm_sq_nonneg_norm_sq_properties_and_scaling (Fin.tail q); linarith))
  have hφc : Continuous φ := continuous_const.mul (Continuous.log (continuous_const.add (analytic_at_squared_norm.comp htail))
    fun q => ne_of_gt (by have := norm_sq_nonneg_norm_sq_properties_and_scaling (Fin.tail q); show (0 : ℝ) < 1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q); linarith))
  have h_upper_semicontinuous : UpperSemicontinuousOn (fun q => W q + φ q) Ω :=
    h_subharmonic.1.1.add hφc.continuousOn.upperSemicontinuousOn
  have top_val_eq : ∀ f : complex_vector_main_multivariable_approximation (n + 1) → ℝ, top_val Ω f (W + φ) =
      ∫⁻ q, Ω.indicator (fun q => ENNReal.ofReal (f q * Real.exp (-(W q + φ q)))) q := fun f => by
    rw [top_val, lintegral_indicator sym_implies.measurableSet]; rfl
  have continuous_on_k : ∀ K : complex_vector_main_multivariable_approximation (n + 1) → ℝ, ContinuousOn K Ω →
      AEMeasurable (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-(W q + φ q)))) :=
    fun K hK => aemeasurable_indicator_exp sym_implies hK h_upper_semicontinuous
  have h_continuous_on_5 : ContinuousOn G Ω := hD.1.continuousOn
  have h_continuous_on : ContinuousOn H Ω := hH.continuousOn
  have hFc : ContinuousOn F Ω := hD.2.2.1
  obtain ⟨b, hb⟩ := local_lower_bound_on_compact (f := fun ξ => w (ξ, t ξ)) hg.2.1.isCompact
    (hg.2.2.trans (ball_subset_closedBall.trans hU)) fun y hy => (hw U t ht).1.2 y hy
  have exp_nilpotent_intertiner : ∀ ξ ∈ tsupport g, Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))) ≤ Real.exp (-b) := by
    intro ξ hξ
    have h1 := hb ξ hξ
    have h2 : 0 ≤ l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ) :=
      mul_nonneg hl.le (Real.log_nonneg (by have := norm_sq_nonneg_norm_sq_properties_and_scaling ξ; linarith))
    exact Real.exp_le_exp.mpr (by linarith)
  have hfd : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have h_continuous_10 : Continuous fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j) := by
    unfold squared_norm_sum_main_multivariable_approximation complex_holomorphic_derivative
    exact continuous_finsetSum _ fun j _ => ((((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const))).div_const 2).norm.pow 2)
  obtain ⟨h_bound_22, h_bound_61⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn h_continuous_10.continuousOn
  obtain ⟨h_continuous_bound_2, exists_bound_x⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ => ‖g ξ‖ ^ 2) (hg.1.continuous.norm.pow 2).continuousOn
  have h_norm_bound_6 : ∀ ξ ∈ closedBall y₀ r, (squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j)) ≤ max h_bound_22 0 := fun ξ hξ =>
    (le_abs_self _).trans ((h_bound_61 ξ hξ).trans (le_max_left _ _))
  have h_valuation_bound_3 : ∀ ξ ∈ closedBall y₀ r, ‖g ξ‖ ^ 2 ≤ max h_continuous_bound_2 0 := fun ξ hξ =>
    (le_abs_self _).trans ((exists_bound_x ξ hξ).trans (le_max_left _ _))
  have h_top_val_bound_2 : top_val (ball y₀ r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      (g := fun _ => ENNReal.ofReal (max h_bound_22 0 * Real.exp (-b))) fun ξ hξ => ?_) ?_
    · apply ENNReal.ofReal_le_ofReal
      beta_reduce
      by_cases h_in_support_4 : ξ ∈ tsupport g
      · exact mul_le_mul (h_norm_bound_6 ξ (ball_subset_closedBall hξ)) (exp_nilpotent_intertiner ξ h_in_support_4) (Real.exp_pos _).le
          (le_max_right _ _)
      · rw [coeff_zero_outside_tsupport h_in_support_4, zero_mul]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have top_val_bound : top_val Ω F (W + φ) ≤ NNReal.pi * (ENNReal.ofReal (M / l) *
      top_val (ball y₀ r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j))
        (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))) := by
    rw [top_val_eq]
    refine (lintegral_unit_ball_bound (continuous_on_k F hFc) t ((ball y₀ r).indicator fun ξ => ENNReal.ofReal (M / l) *
      ENNReal.ofReal ((squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j)) * Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)))))
      fun q zero_character_bounded_denominator => ?_).trans_eq ?_
    · have h_mem_omega : q ∈ Ω := by
        by_contra h; exact zero_character_bounded_denominator (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_mem_omega] at zero_character_bounded_denominator ⊢
      have q_in_set : q ∈ S := by
        by_contra h; apply zero_character_bounded_denominator; simp [h_squared_norm_bound, Set.indicator_of_notMem h]
      have tail_in_u : Fin.tail q ∈ U := q_in_set.1
      have hqt : root q = t (Fin.tail q) := q_in_set.2
      have h_in_support_4 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply zero_character_bounded_denominator; simp [h_squared_norm_bound, Set.indicator_of_mem q_in_set, coeff_zero_outside_tsupport h]
      have tail_in_ball : Fin.tail q ∈ ball y₀ r := hg.2.2 h_in_support_4
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_integral_power_root q h_mem_omega).2
      · rw [Set.indicator_of_mem tail_in_ball, ← ENNReal.ofReal_mul (div_nonneg omega1_relation hl.le)]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_squared_norm_bound, Set.indicator_of_mem q_in_set, h_weight_def, phi_def_2, hqt]
        have h1 := hM _ (ball_subset_closedBall tail_in_ball)
        have h2 := norm_sq_nonneg_norm_sq_properties_and_scaling (fun j => complex_holomorphic_derivative g (Fin.tail q) (standard_basis_vector_main_multivariable_approximation j))
        have h3 := Real.exp_pos (-(w (Fin.tail q, t (Fin.tail q)) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail q))))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hl.le) (mul_nonneg h2 h3.le)
    · rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
  have h_top_val_finite_2 : top_val Ω (fun q => ‖G q‖ ^ 2) (W + φ) < ⊤ := by
    rw [top_val_eq]
    refine lt_of_le_of_lt (lintegral_unit_ball_bound (continuous_on_k (fun q => ‖G q‖ ^ 2) (h_continuous_on_5.norm.pow 2)) t
      ((ball y₀ r).indicator fun _ => ENNReal.ofReal (max h_continuous_bound_2 0 * Real.exp (-b))) fun q zero_character_bounded_denominator => ?_) ?_
    · have h_mem_omega : q ∈ Ω := by
        by_contra h; exact zero_character_bounded_denominator (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_mem_omega] at zero_character_bounded_denominator ⊢
      have q_in_set : q ∈ S := by
        by_contra h; apply zero_character_bounded_denominator; simp [h_indicator_def, Set.indicator_of_notMem h]
      have hqt : root q = t (Fin.tail q) := q_in_set.2
      have h_in_support_4 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply zero_character_bounded_denominator
        simp [h_indicator_def, Set.indicator_of_mem q_in_set, image_eq_zero_of_notMem_tsupport h]
      have tail_in_ball : Fin.tail q ∈ ball y₀ r := hg.2.2 h_in_support_4
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_integral_power_root q h_mem_omega).2
      · rw [Set.indicator_of_mem tail_in_ball]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_indicator_def, Set.indicator_of_mem q_in_set, h_weight_def, phi_def_2, hqt]
        exact mul_le_mul (h_valuation_bound_3 _ (ball_subset_closedBall tail_in_ball)) (exp_nilpotent_intertiner _ h_in_support_4) (Real.exp_pos _).le
          (le_max_right _ _)
    · rw [lintegral_indicator_const measurableSet_ball]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have h_top_val_finite : top_val Ω (fun q => ‖H q‖ ^ 2) (W + φ) < ⊤ := by
    have h2 : top_val Ω (fun q => ‖H q‖ ^ 2) (W + φ) ≤
        2 * top_val Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) + 2 * top_val Ω (fun q => ‖G q‖ ^ 2) (W + φ) := by
      rw [top_val_eq, top_val_eq, top_val_eq]
      refine lintegral_linear_bound (fun q => ?_) (continuous_on_k (fun q => ‖G q - H q‖ ^ 2) ((h_continuous_on_5.sub h_continuous_on).norm.pow 2))
      by_cases hq : q ∈ Ω
      · simp only [Set.indicator_of_mem hq]
        have e0 := Real.exp_pos (-(W q + φ q))
        have hn : ‖H q‖ ≤ ‖G q‖ + ‖G q - H q‖ := by
          calc ‖H q‖ = ‖G q - (G q - H q)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h_norm_sq_bound_2 : ‖H q‖ ^ 2 ≤ 2 * ‖G q - H q‖ ^ 2 + 2 * ‖G q‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖G q‖ - ‖G q - H q‖)]
        calc ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q)))
            ≤ ENNReal.ofReal (2 * (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))) +
                2 * (‖G q‖ ^ 2 * Real.exp (-(W q + φ q)))) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_right h_norm_sq_bound_2 e0.le
              linarith
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (by norm_num)]
              simp
      · simp [Set.indicator_of_notMem hq]
    refine lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) h_top_val_finite_2⟩)
    refine lt_of_le_of_lt (hest.trans (mul_le_mul_of_nonneg_left top_val_bound (by simp))) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_top_val_bound_2))
  have hon : ∀ p ∈ Z.cone_set, ∀ s ∈ ball p.2 (Real.sqrt (Z.distance_p1X_2L a p.1)),
      W (Fin.cons s p.1) + φ (Fin.cons s p.1) = w (p.1, p.2) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) := by
    intro p hp s hs
    simp only [h_weight_def, phi_def_2, Fin.tail_cons, (ball_weighted_finsupp p hp s hs).2]
  refine ⟨fun p => H (Fin.cons p.2 p.1), ?_, ?_, ?_⟩
  · intro U' t' ht'
    have is_unit_preserved_under_ring_map : DifferentiableOn ℂ (fun ξ : complex_vector_main_multivariable_approximation n => (Fin.cons (t' ξ) ξ : complex_vector_main_multivariable_approximation (n + 1))) U' := by
      intro ξ hξ
      refine differentiableWithinAt_pi.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht'.2.1 ξ hξ
      · simp only [Fin.cons_succ]
        fun_prop
    refine hH.comp is_unit_preserved_under_ring_map fun ξ hξ => ?_
    have hp := ht'.2.2 ξ hξ
    exact (ball_weighted_finsupp _ hp (t' ξ) (mem_ball_self (Real.sqrt_pos.mpr (sieve_nonzero_cond _ hp)))).1
  · refine ⟨(top_val Ω (fun q => ‖H q‖ ^ 2) (W + φ)).toNNReal, fun U' t' ht' => ?_⟩
    rw [ENNReal.coe_toNNReal h_top_val_finite.ne]
    show top_val U' (fun ξ => Z.distance_p1X_2L a ξ * ‖H (Fin.cons (t' ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t' ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) ≤ _
    rw [top_val_eq, lintegral_cons_decomposition (continuous_on_k (fun q => ‖H q‖ ^ 2) (h_continuous_on.norm.pow 2))]
    refine (setLIntegral_mono' ht'.1.measurableSet fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
    have hp := ht'.2.2 ξ hξ
    have hρ := Real.sqrt_pos.mpr (sieve_nonzero_cond _ hp)
    have key := mean_value_inequality_one_var hHL sym_implies hH ξ (t' ξ) hρ (fun s hs => (ball_weighted_finsupp _ hp s hs).1)
      (Ω.indicator fun q => ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q))))
      (e := Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)))) fun s hs => by
        rw [Set.indicator_of_mem (ball_weighted_finsupp _ hp s hs).1, hon _ hp s hs]
    rw [hsq _ hp] at key
    refine le_trans ?_ key
    refine le_mul_of_one_le_right (by simp) ?_
    exact ENNReal.one_le_coe_iff.mpr (by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]; linarith [Real.pi_gt_three])
  · show ENNReal.ofReal l * top_val (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) ≤ ENNReal.ofReal (2 * M / γ) * _
    set X := top_val (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))
    set Y := top_val (ball y₀ r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))
    have hX : ENNReal.ofReal γ * NNReal.pi * X ≤ top_val Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) := by
      rw [top_val_eq, lintegral_cons_decomposition (continuous_on_k (fun q => ‖G q - H q‖ ^ 2) ((h_continuous_on_5.sub h_continuous_on).norm.pow 2))]
      simp only [X, top_val]
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
      refine (setLIntegral_mono' measurableSet_ball fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
      have h_mem_closed_ball : ξ ∈ U := hU (ball_subset_closedBall hξ)
      have hp := h_finsupp_membership ξ h_mem_closed_ball
      have hρ := Real.sqrt_pos.mpr (sieve_nonzero_cond _ hp)
      have key := mean_value_inequality_one_var hHL sym_implies ((differentiableOn_const (g ξ)).sub hH) ξ (t ξ) hρ
        (fun s hs => (ball_weighted_finsupp _ hp s hs).1)
        (Ω.indicator fun q => ENNReal.ofReal (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))))
        (e := Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)))) fun s hs => by
          have hm := ball_weighted_finsupp _ hp s hs
          have hS' : (Fin.cons s ξ : complex_vector_main_multivariable_approximation (n + 1)) ∈ S := ⟨by simpa using h_mem_closed_ball, by simpa using hm.2⟩
          rw [Set.indicator_of_mem hm.1, hon _ hp s hs]
          simp only [h_indicator_def, Set.indicator_of_mem hS', Fin.tail_cons]
          rfl
      rw [hsq _ hp] at key
      have boolean_component_weight : ‖((fun _ : complex_vector_main_multivariable_approximation (n + 1) => g ξ) - H) (Fin.cons (t ξ) ξ)‖ = ‖g ξ - H (Fin.cons (t ξ) ξ)‖ := rfl
      rw [boolean_component_weight] at key
      refine le_trans (le_of_eq ?_) (le_trans (?_ : ENNReal.ofReal (γ * (‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2 *
        Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))))) * NNReal.pi ≤ _) key)
      · rw [ENNReal.ofReal_mul hγ.le]; ring
      · gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (eval_denom_bound ξ (ball_subset_closedBall hξ)) (by positivity)
    have h0 : ENNReal.ofReal γ * NNReal.pi ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hγ).ne' (ENNReal.coe_pos.mpr NNReal.pi_pos).ne'
    have htop : ENNReal.ofReal γ * NNReal.pi ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have e1 : ENNReal.ofReal l * ENNReal.ofReal (M / l) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hl.le]; congr 1; field_simp
    have e2 : ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ) = 2 * ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hγ.le, show γ * (2 * M / γ) = 2 * M by field_simp,
        ENNReal.ofReal_mul (by norm_num)]
      simp
    have key : (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X) ≤
        (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal (2 * M / γ) * Y) := by
      calc (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X)
          = ENNReal.ofReal l * (ENNReal.ofReal γ * NNReal.pi * X) := by ring
        _ ≤ ENNReal.ofReal l * (2 * (NNReal.pi * (ENNReal.ofReal (M / l) * Y))) := by
          exact mul_le_mul_of_nonneg_left (hX.trans (hest.trans (mul_le_mul_of_nonneg_left top_val_bound (by simp))))
            (by simp)
        _ = 2 * NNReal.pi * (ENNReal.ofReal l * ENNReal.ofReal (M / l)) * Y := by ring
        _ = NNReal.pi * (ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ)) * Y := by rw [e1, e2]; ring
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right h0 htop).mp key

end bounded_height_framework.main_multivariable_approximation
