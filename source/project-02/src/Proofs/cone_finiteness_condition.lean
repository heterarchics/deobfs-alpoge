import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure

theorem cone_finiteness_condition_holds : cone_finiteness_condition := by
  intro h n N X _ U T θ κ a hU hT hθ hκ hE ε hε
  refine h.cover n N X U T (fun x => Real.exp (κ x - ε * θ x)) hU hT
    (hκ.sub (continuousOn_const.mul hθ)).rexp fun γ => ?_
  obtain ⟨C₀, hC₀⟩ := (hE γ).1
  obtain ⟨C₁, hC₁⟩ := (hE γ).2
  have hsub : (T γ).image_subring ⊆ ball (T γ).c (2 * (T γ).r) := fun ζ hζ => hζ.1
  have hopen : IsOpen (T γ).image_subring :=
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  set K : ℝ := Real.exp C₁ * Real.exp (ε * C₀) with hK
  have hK0 : 0 ≤ K := by positivity
  have existence_special_eigenvector : ∀ ζ ∈ (T γ).image_subring, Real.exp (κ ((T γ).ι ζ) - ε * θ ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2 ≤
      K * ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) := by
    intro ζ hζ
    obtain ⟨kernel_nonzero, hb⟩ := hC₁ ζ hζ
    obtain ⟨left_kernel_of_one_minus_eps, denominator_ne_zero_x⟩ := div_ne_zero_iff.mp kernel_nonzero
    obtain ⟨hpne, theta_shift_ne_zero⟩ := hC₀ ζ hζ
    beta_reduce at kernel_nonzero hb hpne theta_shift_ne_zero
    have hp : ∏ i, ζ i ^ a γ i ≠ 0 := fun h0 => hpne (by rw [h0, inv_zero])
    have hpn : 0 < ‖∏ i, ζ i ^ a γ i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hp) 2
    have h_j_le_pow_n : 0 < ‖(T γ).J ((T γ).ι ζ)‖ := norm_pos_iff.mpr left_kernel_of_one_minus_eps
    have hwn : 0 < ‖grid_point (a γ) ζ‖ := norm_pos_iff.mpr denominator_ne_zero_x
    have exp_bound_sq_x : Real.exp (κ ((T γ).ι ζ)) ≤ Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ‖ ^ 2 := by
      rw [← Real.exp_log (show 0 < ‖(T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ‖ ^ 2 by positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    have nonvanishing_log_representation : Real.log (‖(∏ i, ζ i ^ a γ i)⁻¹‖ ^ 2) = -Real.log (‖∏ i, ζ i ^ a γ i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv]
    have h_exp_bound_9 : Real.exp (-(ε * θ ((T γ).ι ζ))) ≤ Real.exp (ε * C₀) * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε := by
      rw [Real.rpow_def_of_pos hpn, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp theta_shift_ne_zero).1
      rw [nonvanishing_log_representation] at h1
      have h2 : -θ ((T γ).ι ζ) ≤ C₀ + Real.log (‖∏ i, ζ i ^ a γ i‖ ^ 2) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      linarith
    have exp_nilpotent_intertiner : Real.exp (κ ((T γ).ι ζ) - ε * θ ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ‖ ^ 2 *
          (Real.exp (ε * C₀) * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε) := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul exp_bound_sq_x h_exp_bound_9 (Real.exp_pos _).le (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine exp_nilpotent_intertiner.trans_eq ?_
    rw [hK, norm_div]
    field_simp
  calc ∫⁻ ζ in (T γ).image_subring,
        ENNReal.ofReal (Real.exp (κ ((T γ).ι ζ) - ε * θ ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2)
      ≤ ∫⁻ ζ in (T γ).image_subring, ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) :=
        setLIntegral_mono' hopen.measurableSet fun ζ hζ =>
          (ENNReal.ofReal_le_ofReal (existence_special_eigenvector ζ hζ)).trans_eq (ENNReal.ofReal_mul hK0)
    _ ≤ ∫⁻ ζ in ball (T γ).c (2 * (T γ).r), ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball (T γ).c (2 * (T γ).r),
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖grid_point (a γ) ζ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.integral n (a γ) (T γ).c (2 * (T γ).r) ε hε)

end bounded_height_framework.height_bound_conjectures_2.Cone
