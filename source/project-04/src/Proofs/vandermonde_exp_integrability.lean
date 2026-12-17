import Proofs.discriminant_height_main

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private lemma norm_sq_smul_norm_sq_properties_and_scaling {m : ℕ} (t : ℂ) (Y : Fin m → ℂ) : squared_norm_sum_main_multivariable_approximation (t • Y) = ‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation Y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma exp_log_sum_bound_vandermonde {m : ℕ} (w Y : Fin m → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hw : Function.Injective w) (h : ∀ i, w i = t * Y i) (hY : 1 ≤ squared_norm_sum_main_multivariable_approximation Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (squared_norm_sum_main_multivariable_approximation w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖distance_p1X_2L Y‖ ^ 2 := by
  have h_w_eq_ty : w = t • Y := funext fun i => h i
  have norm_sq_bound_2 : squared_norm_sum_main_multivariable_approximation w = ‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation Y := (congrArg squared_norm_sum_main_multivariable_approximation h_w_eq_ty).trans (norm_sq_smul_norm_sq_properties_and_scaling t Y)
  have htp : 0 < ‖t‖ ^ 2 := by positivity
  have sieve_nonzero_cond : ‖distance_p1X_2L Y‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖Y i - Y j‖ ^ 2 := by
    simp only [distance_p1X_2L, norm_prod, Finset.prod_pow]
  rw [sieve_nonzero_cond, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
  have hij : w i - w j ≠ 0 := sub_ne_zero.mpr (hw.ne (Finset.ne_of_mem_erase hj).symm)
  have hd : ‖w i - w j‖ ^ 2 = ‖t‖ ^ 2 * ‖Y i - Y j‖ ^ 2 := by
    rw [h i, h j, ← mul_sub, norm_mul, mul_pow]
  have h_dot_product_pos : 0 < squared_norm_sum_main_multivariable_approximation Y := lt_of_lt_of_le one_pos hY
  rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by rw [norm_sq_bound_2]; positivity), hd, norm_sq_bound_2,
    mul_div_mul_left _ _ htp.ne']
  exact div_le_self (sq_nonneg _) hY

private lemma exp_log_sum_bound_scaled {d : ℕ} (w Y : Fin (d + 2) → ℂ) (l : Fin (d + 2))
    (hw : Function.Injective w) (h : w = w l • Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (squared_norm_sum_main_multivariable_approximation w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖distance_p1X_2L Y‖ ^ 2 := by
  have hmul : ∀ i, w i = w l * Y i := fun i => congrFun h i
  have hl : w l ≠ 0 := by
    intro h0
    have height_zero_one_bound : w 0 = w 1 := by rw [hmul 0, hmul 1, h0, zero_mul, zero_mul]
    exact zero_ne_one (hw height_zero_one_bound)
  have mem_inf_left : Y l = 1 := mul_left_cancel₀ hl ((hmul l).symm.trans (mul_one _).symm)
  have hY : 1 ≤ squared_norm_sum_main_multivariable_approximation Y := by
    have := Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l)
    simpa [squared_norm_sum_main_multivariable_approximation, mem_inf_left] using this
  exact exp_log_sum_bound_vandermonde w Y (w l) hl hw hmul hY

theorem exponential_integrability_main_instance : finite_generation_bundle := by
  intro _ comb cover integral
  unfold root_separation_integral_bounds induction_scheme_discriminant_height_main
  intro n d N c X _ U y κ T σ a hU hy hA ε hε
  have hκ : ContinuousOn κ U.Ω := by
    have hc := (comb n d N c X U y κ T σ a hU hy hA (0, 0, 1)).2.1
    convert hc using 1
    funext x
    simp [structure_with_polynomial_data.weighted_sum_of_generators]
  have analytic_at_squared_norm : ∀ x, 0 < squared_norm_sum_main_multivariable_approximation (y x) := fun x => by
    have := Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
    have h1 : ‖y x 1‖ ^ 2 = 1 := by simp [(hy.2.1 x).2.2]
    exact lt_of_lt_of_le one_pos (h1 ▸ this)
  have hθ : Continuous (root_element y) := by
    have hyi : ∀ i, Continuous fun x => y x i := fun i => (continuous_apply i).comp hy.1
    have hn : Continuous fun x => squared_norm_sum_main_multivariable_approximation (y x) := by
      unfold squared_norm_sum_main_multivariable_approximation
      exact continuous_finsetSum _ fun i _ => ((hyi i).norm).pow 2
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
    refine (hn.log fun x => (analytic_at_squared_norm x).ne').sub ((((hyi i).sub (hyi j)).norm.pow 2).log fun x => ?_)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (((hy.2.1 x).1).ne (Finset.ne_of_mem_erase hj).symm)))
  refine cover n N X U T (fun x => Real.exp (κ x - ε * root_element y x)) hU hA.covers
    (hκ.sub (continuous_const.mul hθ).continuousOn).rexp fun γ => ?_
  obtain ⟨C₁, hC₁⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, term_drmezt, h_kappa_prop⟩ := hA.monomial γ
  have hsub : (T γ).base_preimage ⊆ ball (T γ).c (2 * (T γ).r) := fun ζ hζ => hζ.1
  have hopen : IsOpen (T γ).base_preimage :=
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  set K : ℝ := Real.exp C₁ * (C₂ ^ 2) ^ ε with hK
  have hK0 : 0 ≤ K := by positivity
  have existence_special_eigenvector : ∀ ζ ∈ (T γ).base_preimage, Real.exp (κ ((T γ).ι ζ) - ε * root_element y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2 ≤
      K * ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) := by
    intro ζ hζ
    obtain ⟨kernel_nonzero, hb⟩ := hC₁ ζ hζ
    obtain ⟨left_kernel_of_one_minus_eps, denominator_ne_zero_x⟩ := div_ne_zero_iff.mp kernel_nonzero
    obtain ⟨-, -, third_component_4⟩ := h_kappa_prop ζ (hsub hζ)
    have h_j_le_pow_n : 0 < ‖(T γ).J ((T γ).ι ζ)‖ := norm_pos_iff.mpr left_kernel_of_one_minus_eps
    have hwn : 0 < ‖grid_point (a γ) ζ‖ := norm_pos_iff.mpr denominator_ne_zero_x
    have exp_bound_sq_x : Real.exp (κ ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ‖ ^ 2 := by
      rw [← Real.exp_log (show 0 < ‖(T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ‖ ^ 2 by positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    have theta_shift_ne_zero : Real.exp (-root_element y ((T γ).ι ζ)) ≤ ‖distance_p1X_2L (Y ζ)‖ ^ 2 :=
      exp_log_sum_bound_scaled _ (Y ζ) l (hy.2.1 _).1 (term_drmezt ζ hζ)
    have h_proj_component : (‖distance_p1X_2L (Y ζ)‖ ^ 2) ^ ε ≤ (C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε := by
      rw [← Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← mul_pow]
      exact Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) third_component_4 2) hε.le
    have exp_nilpotent_intertiner : Real.exp (κ ((T γ).ι ζ) - ε * root_element y ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ‖ ^ 2 *
          ((C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε) := by
      rw [show κ ((T γ).ι ζ) - ε * root_element y ((T γ).ι ζ) = κ ((T γ).ι ζ) + -root_element y ((T γ).ι ζ) * ε by ring,
        Real.exp_add, Real.exp_mul]
      exact mul_le_mul exp_bound_sq_x ((Real.rpow_le_rpow (Real.exp_pos _).le theta_shift_ne_zero hε.le).trans h_proj_component)
        (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine exp_nilpotent_intertiner.trans_eq ?_
    rw [hK, norm_div]
    field_simp
  calc ∫⁻ ζ in (T γ).base_preimage,
        ENNReal.ofReal (Real.exp (κ ((T γ).ι ζ) - ε * root_element y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2)
      ≤ ∫⁻ ζ in (T γ).base_preimage, ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) :=
        setLIntegral_mono' hopen.measurableSet fun ζ hζ =>
          (ENNReal.ofReal_le_ofReal (existence_special_eigenvector ζ hζ)).trans_eq (ENNReal.ofReal_mul hK0)
    _ ≤ ∫⁻ ζ in ball (T γ).c (2 * (T γ).r), ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball (T γ).c (2 * (T γ).r),
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral n (a γ) (T γ).c (2 * (T γ).r) ε hε)

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
