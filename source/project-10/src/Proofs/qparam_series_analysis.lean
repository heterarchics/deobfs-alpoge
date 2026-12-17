module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set Filter
open scoped MatrixGroups ModularForm ENNReal ComplexConjugate


private noncomputable def periodic_qparam_series (h : ℝ) (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, b n * Function.Periodic.qParam h z ^ n

private lemma qparam_term_norm (h : ℝ) (b : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖b n * Function.Periodic.qParam h z ^ n‖ = ‖b n‖ * rexp (-2 * π * z.im / h) ^ n := by
  rw [norm_mul, norm_pow, Function.Periodic.norm_qParam]

private lemma qparam_term_continuous (h : ℝ) (b : ℕ → ℂ) (n : ℕ) :
    Continuous fun z : ℂ => b n * Function.Periodic.qParam h z ^ n := by
  unfold Function.Periodic.qParam
  fun_prop

private lemma summable_from_has_sum_upper_half {g : ℍ → ℂ} {h : ℝ} {b : ℕ → ℂ} (hh : 0 < h)
    (hg : ∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ))
    {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ => ‖b n‖ * rexp (-2 * π * y / h) ^ n) := by
  set s := rexp (-2 * π * (y / 2) / h) with hs
  have hs0 : 0 ≤ s := (exp_pos _).le
  have hs1 : s < 1 := by
    rw [hs, ← exp_zero]
    refine exp_lt_exp.mpr ?_
    have : 0 < 2 * π * (y / 2) / h := by positivity
    rw [neg_mul, neg_mul, neg_div]
    linarith
  have hsq : rexp (-2 * π * y / h) = s * s := by
    rw [hs, ← exp_add]
    congr 1
    ring
  let τ₀ : ℍ := ⟨(y / 2 : ℝ) * Complex.I, by simp [hy]⟩
  have ht : Tendsto (fun n : ℕ => ‖b n‖ * s ^ n) atTop (nhds 0) := by
    have := ((hg τ₀).summable.tendsto_atTop_zero).norm
    simp only [norm_zero] at this
    refine this.congr fun n => ?_
    rw [qparam_term_norm]
    simp [τ₀, hs]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ n in atTop, ‖b n‖ * s ^ n ≤ 1 :=
    ht.eventually (ge_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hs0 hs1) ?_
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with n hn
  rw [hsq, mul_pow, ← mul_assoc, Real.norm_of_nonneg (by positivity)]
  calc ‖b n‖ * s ^ n * s ^ n ≤ 1 * s ^ n := by gcongr
    _ = s ^ n := one_mul _

private lemma qparam_series_continuous_on {h : ℝ} {b : ℕ → ℂ} (hh : 0 < h) {Y : ℝ}
    (hs : Summable (fun n : ℕ => ‖b n‖ * rexp (-2 * π * Y / h) ^ n)) :
    ContinuousOn (periodic_qparam_series h b) {z : ℂ | Y ≤ z.im} := by
  refine continuousOn_tsum (fun n => (qparam_term_continuous h b n).continuousOn) hs ?_
  intro n z hz
  rw [qparam_term_norm]
  have h1 : -2 * π * z.im ≤ -2 * π * Y := by
    have : Y ≤ z.im := hz
    nlinarith [pi_pos]
  have h2 : rexp (-2 * π * z.im / h) ≤ rexp (-2 * π * Y / h) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right h1 hh.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h2 n) (norm_nonneg _)

private lemma qparam_orthogonality {h : ℝ} (hh : 0 < h) (b : ℕ → ℂ) (y : ℝ) (m n : ℕ) :
    ∫ x in (0 : ℝ)..h, b m * Function.Periodic.qParam h (x + y * Complex.I) ^ m *
        conj (b n * Function.Periodic.qParam h (x + y * Complex.I) ^ n) =
      if m = n then ((h * (‖b m‖ * rexp (-2 * π * y / h) ^ m) ^ 2 : ℝ) : ℂ) else 0 := by
  set t := rexp (-2 * π * y / h) with ht
  have height_bound_with_discriminant_height_and_lattice_definitions : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hq : ∀ x : ℝ, Function.Periodic.qParam h (x + y * Complex.I) =
      (t : ℂ) * Complex.exp (2 * π * Complex.I / h * x) := by
    intro x
    rw [Function.Periodic.qParam, ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (2 * π * y / h) * Complex.I_sq
  have hc : ∀ x : ℝ, conj (Complex.exp (2 * π * Complex.I / h * x)) =
      Complex.exp (-(2 * π * Complex.I / h) * x) := by
    intro x
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have H_product_rule : ∀ x : ℝ, b m * Function.Periodic.qParam h (x + y * Complex.I) ^ m *
        conj (b n * Function.Periodic.qParam h (x + y * Complex.I) ^ n) =
      b m * conj (b n) * (t : ℂ) ^ (m + n) *
        Complex.exp (((m : ℂ) - n) * (2 * π * Complex.I / h) * x) := by
    intro x
    rw [hq]
    simp only [map_mul, map_pow, hc, Complex.conj_ofReal, mul_pow]
    have he : Complex.exp (2 * π * Complex.I / h * x) ^ m *
        Complex.exp (-(2 * π * Complex.I / h) * x) ^ n =
        Complex.exp (((m : ℂ) - n) * (2 * π * Complex.I / h) * x) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [pow_add]
    linear_combination (b m * conj (b n) * (t : ℂ) ^ m * (t : ℂ) ^ n) * he
  simp_rw [H_product_rule]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one]
    rw [Complex.mul_conj']
    push_cast
    ring
  · have hc0 : ((m : ℂ) - n) * (2 * π * Complex.I / h) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · rw [sub_ne_zero]
        exact_mod_cast hmn
      · have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
        simp [this, height_bound_with_discriminant_height_and_lattice_definitions, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc0]
    have hch : ((m : ℂ) - n) * (2 * π * Complex.I / h) * (h : ℝ) =
        (((m : ℤ) - n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      field_simp
    rw [hch, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma qparam_parseval {h : ℝ} (hh : 0 < h) {b : ℕ → ℂ} {y : ℝ}
    (hs : Summable (fun n : ℕ => ‖b n‖ * rexp (-2 * π * y / h) ^ n)) :
    HasSum (fun n : ℕ => h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2)
      (∫ x in (0 : ℝ)..h, ‖periodic_qparam_series h b (x + y * Complex.I)‖ ^ 2) := by
  set t := rexp (-2 * π * y / h) with ht
  set u : ℕ → ℝ → ℂ := fun n x => b n * Function.Periodic.qParam h (x + y * Complex.I) ^ n with hu
  have hnorm : ∀ n x, ‖u n x‖ = ‖b n‖ * t ^ n := by
    intro n x
    simp only [hu]
    rw [qparam_term_norm, ht]
    simp
  have hcu : ∀ n, Continuous (u n) := fun n => (qparam_term_continuous h b n).comp (by fun_prop)
  have hsn : ∀ x, Summable fun n => ‖u n x‖ := fun x => by simpa only [hnorm] using hs
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ x, Summable fun n => ‖conj (u n x)‖ := fun x => by
    simpa only [Complex.norm_conj] using hsn x
  have hlim : ∀ x : ℝ, HasSum (fun p : ℕ × ℕ => u p.1 x * conj (u p.2 x))
      (((‖periodic_qparam_series h b (x + y * Complex.I)‖ ^ 2 : ℝ)) : ℂ) := by
    intro x
    have h1 := summable_mul_of_summable_norm (hsn x) (eval2_homogeneous_scaling_compatible_embedding_lifting x)
    convert h1.hasSum using 1
    rw [← tsum_mul_tsum_of_summable_norm (hsn x) (eval2_homogeneous_scaling_compatible_embedding_lifting x), ← Complex.conj_tsum]
    push_cast
    rw [← Complex.mul_conj']
    rfl
  have hs' : Summable fun n => ‖‖b n‖ * t ^ n‖ := by
    simpa only [Real.norm_eq_abs] using hs.abs
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : Summable fun p : ℕ × ℕ => (‖b p.1‖ * t ^ p.1) * (‖b p.2‖ * t ^ p.2) :=
    summable_mul_of_summable_norm hs' hs'
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := h)
    (F := fun (p : ℕ × ℕ) x => u p.1 x * conj (u p.2 x))
    (f := fun x => (((‖periodic_qparam_series h b (x + y * Complex.I)‖ ^ 2 : ℝ)) : ℂ))
    (fun p _ => (‖b p.1‖ * t ^ p.1) * (‖b p.2‖ * t ^ p.2))
    (fun p => ((hcu p.1).mul (Complex.continuous_conj.comp (hcu p.2))).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun x _ => by rw [norm_mul, Complex.norm_conj, hnorm, hnorm])
    (Eventually.of_forall fun x _ => homogeneous_poly_eval_bound_galois_valuation_analytic_structure) intervalIntegrable_const
    (Eventually.of_forall fun x _ => hlim x)
  have complex_sign_to_zmod2 : ∀ p : ℕ × ℕ, ∫ x in (0 : ℝ)..h, u p.1 x * conj (u p.2 x) =
      if p.1 = p.2 then ((h * (‖b p.1‖ * t ^ p.1) ^ 2 : ℝ) : ℂ) else 0 :=
    fun p => qparam_orthogonality hh b y p.1 p.2
  simp only [complex_sign_to_zmod2, intervalIntegral.integral_ofReal] at hint
  rw [← Complex.hasSum_ofReal]
  have hinj : Function.Injective fun n : ℕ => (n, n) := fun a c hac => congrArg Prod.fst hac
  rw [← hinj.hasSum_iff] at hint
  · simpa [Function.comp_def] using hint
  · rintro ⟨p, q⟩ hpq
    have : p ≠ q := by
      rintro rfl
      exact hpq ⟨p, rfl⟩
    simp [this]

private lemma qparam_norm_squared_simplify (h y : ℝ) (b : ℕ → ℂ) (n : ℕ) :
    h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2 = h * ‖b n‖ ^ 2 * rexp (-4 * π * n * y / h) := by
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  have : ((n * 2 : ℕ) : ℝ) * (-2 * π * y / h) = -4 * π * n * y / h := by
    push_cast
    ring
  rw [this]
  ring

private lemma integral_ennreal_exponential_decay {h : ℝ} (hh : 0 < h) {b : ℕ → ℂ} (corollary_Q : b 0 = 0) (Y : ℝ) (n : ℕ) :
    ∫⁻ y in Ici Y, ENNReal.ofReal (h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) =
      ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [corollary_Q]
  set k : ℝ := 4 * π * n / h with hk
  have transition_matrix_existence : 0 < k := by positivity
  have exp_nilpotent_intertiner : ∀ y : ℝ, -4 * π * n * y / h = -k * y := fun y => by
    rw [hk]
    ring
  simp_rw [qparam_norm_squared_simplify, exp_nilpotent_intertiner]
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -k < 0)]
    congr 1
    rw [hk]
    field_simp
  · exact (exp_neg_integrableOn_Ioi Y transition_matrix_existence).const_mul _
  · exact Eventually.of_forall fun y => mul_nonneg (by positivity) (exp_pos _).le

theorem fourier_series_integral_formula_valuation_height_bounds_5_2 : fourier_series_integral_formula_valuation_height_bounds_5_3 := by
  intro g h Y b hh hY corollary_Q hg
  have hsY := summable_from_has_sum_upper_half hh hg hY
  set P : Set (ℝ × ℝ) := Ico 0 h ×ˢ Ici Y with hP
  have p_eq_maximal_ideal : MeasurableSet P := measurableSet_Ico.prod measurableSet_Ici
  have himage : ((↑) : ℍ → ℂ) '' horizon_strip_region h Y = Complex.measurableEquivRealProd ⁻¹' P := by
    ext z
    simp only [mem_image, mem_preimage, Complex.measurableEquivRealProd_apply, hP, mem_prod, mem_Ico,
      mem_Ici, horizon_strip_region, mem_ofPred_eq]
    constructor
    · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨z, lt_of_lt_of_le hY h3⟩, ⟨h1, h2, h3⟩, rfl⟩
  set Φ : ℝ × ℝ → ℝ≥0∞ := fun p => ‖periodic_qparam_series h b (p.1 + p.2 * Complex.I)‖ₑ ^ 2 with hΦ
  have top_val_eq : squared_norm_integral g (horizon_strip_region h Y) = ∫⁻ p in P, Φ p := by
    rw [squared_norm_integral, himage, ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    refine setLIntegral_congr_fun (Complex.measurableEquivRealProd.measurable p_eq_maximal_ideal) ?_
    intro z hz
    have hasFDeriv_im_of_hasDerivAt : 0 < z.im := lt_of_lt_of_le hY hz.2
    simp only [hΦ, Complex.measurableEquivRealProd_apply, Complex.re_add_im]
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt, ← (hg ⟨z, hasFDeriv_im_of_hasDerivAt⟩).tsum_eq]
    rfl
  have h1 : ContinuousOn (periodic_qparam_series h b) {z : ℂ | Y ≤ z.im} := qparam_series_continuous_on hh hsY
  have hcont : ContinuousOn Φ P := by
    have h2 : ContinuousOn (fun p : ℝ × ℝ => periodic_qparam_series h b (p.1 + p.2 * Complex.I)) P :=
      h1.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I).continuousOn
        (fun p hp => by simpa using hp.2)
    exact ((ENNReal.continuous_pow 2).comp continuous_enorm).comp_continuousOn h2
  have has_deriv_at_smul_single : ∀ y ∈ Ici Y, ∫⁻ x in Ico 0 h, Φ (x, y) =
      ENNReal.ofReal (∑' n : ℕ, h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hY hy
    have hc : Continuous fun x : ℝ => periodic_qparam_series h b (x + y * Complex.I) :=
      h1.comp_continuous (by fun_prop) (fun x => by simpa using hy)
    rw [(qparam_parseval hh (summable_from_has_sum_upper_half hh hg hy0)).tsum_eq,
      intervalIntegral.integral_of_le hh.le, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun x => ?_
      simp only [hΦ]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    · exact (hc.norm.pow 2).integrableOn_Ioc
    · exact Eventually.of_forall fun x => sq_nonneg _
  have log_bound : squared_norm_integral g (horizon_strip_region h Y) =
      ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π * n)) := by
    rw [top_val_eq, hP, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ ?_]
    · rw [setLIntegral_congr_fun measurableSet_Ici has_deriv_at_smul_single]
      have hsum : ∀ y ∈ Ici Y,
          ENNReal.ofReal (∑' n : ℕ, h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) =
            ∑' n : ℕ, ENNReal.ofReal (h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) :=
        fun y hy => ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (qparam_parseval hh (summable_from_has_sum_upper_half hh hg (lt_of_lt_of_le hY hy))).summable
      have hmeas : ∀ n : ℕ, AEMeasurable
          (fun y : ℝ => ENNReal.ofReal (h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2))
          (volume.restrict (Ici Y)) := fun n =>
        (ENNReal.continuous_ofReal.comp (by fun_prop :
          Continuous fun y : ℝ => h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2)).measurable.aemeasurable
      rw [setLIntegral_congr_fun measurableSet_Ici hsum, lintegral_tsum hmeas]
      exact tsum_congr fun n => integral_ennreal_exponential_decay hh corollary_Q Y n
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hcont.aemeasurable p_eq_maximal_ideal
  refine ⟨log_bound, ?_⟩
  rw [log_bound, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
  · exact ENNReal.ofReal_ne_top
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((qparam_parseval hh hsY).summable.mul_left (h / (4 * π)))
    rw [qparam_norm_squared_simplify]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [corollary_Q]
    calc h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π * n)
        ≤ h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn))
      _ = h / (4 * π) * (h * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h)) := by ring

end valuation_height_bounds_4
