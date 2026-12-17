module

public import Proofs.contour_integral_shift
public import Proofs.bounded_variation_kernel

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem integral_shift_identity_fourier_analysis (D : analytic_input_data sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {F : G → ℝ → ℝ} (hF : measurable_bounded_variation_support T F) :
    ∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) =
      ∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
  classical
  obtain ⟨f, hfd⟩ : ∃ f : ℂ → ℂ, ∀ s, f s = ∑ σ : G, complex_group_autocorrelation T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s := ⟨_, fun _ => rfl⟩
  have hδ2 : 1 / 2 + δ ≤ 2 := by linarith
  have h_theta_3 : ∀ τ, Differentiable ℂ (laplace_transform_fourier_analysis T (F τ)) := by
    intro τ
    refine complex_differentiability_of_integral hT.le (hF τ).1
      (M := |F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal) fun u hu => ?_
    have h := (hF τ).2.1.dist_le hu (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have hpd : ∀ σ, Differentiable ℂ (complex_group_autocorrelation T F σ) := by
    intro σ
    unfold complex_group_autocorrelation
    have := h_theta_3
    fun_prop
  have hf : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ f z := by
    intro z norm_nonneg_z _
    have h_log_nonneg_49 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
      intro k
      have kernel_nonzero_2 : D.fn k z ≠ 0 := D.fn_ne_zero k z (by linarith)
      exact (((D.entire_function_subalgebra k).analyticAt z).deriv.differentiableAt).div ((D.entire_function_subalgebra k) z) kernel_nonzero_2
    rw [show f = fun s => ∑ σ : G, complex_group_autocorrelation T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s from funext hfd]
    fun_prop
  have hint : ∀ c : ℝ, 1 / 2 + δ ≤ c → c ≤ 2 → Integrable fun t : ℝ => f (c + t * I) := by
    intro c hc0 hc1
    have e : (fun t : ℝ => f (c + t * I)) = fun t : ℝ => ∑ σ : G, ∑ k, D.coef σ k *
        (complex_group_autocorrelation T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I)) := by
      funext t
      rw [hfd]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e2 : ((c : ℂ) + (t : ℂ) * I - (1 / 2 + (δ : ℂ))) = c - (1 / 2 + δ) + t * I := by ring
      rw [e2]
      ring
    rw [e]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun k _ =>
      (integrability_of_kernel_times_log_derivative D hT hδ hδ1 hF σ k hc0 hc1).const_mul _
  choose C hC using fun τ => fourier_bounded_variation_decay hT (hF τ).1 (hF τ).2.1 (-2) 2
  obtain ⟨group_action_orbit_separation, -, orbit_separation_2⟩ := D.log_deriv_and_integral_log_bound
  set C_normalized : ℝ := ∑ τ : G, |C τ| with index_membership
  have h_c_nonneg : 0 ≤ C_normalized := Finset.sum_nonneg fun τ _ => abs_nonneg _
  have norm_bound_13 : ∀ τ, C τ ≤ C_normalized := fun τ =>
    (le_abs_self _).trans (Finset.single_le_sum (fun τ _ => abs_nonneg (C τ)) (Finset.mem_univ τ))
  set A : ℝ := (Fintype.card G : ℝ) * C_normalized ^ 2 with hA
  set B : ℝ := |group_action_orbit_separation| / δ with hB
  set integral_valuation_lift : ℝ := ∑ σ : G, ∑ k, ‖D.coef σ k‖ with h_divisibility_2
  set K : ℝ := A * B * integral_valuation_lift with hK
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x y : ℝ, 1 / 2 + δ ≤ x → x ≤ 2 → ‖f (x + y * I)‖ ≤ K / (|y| + 1) := by
    intro x y hx0 hx1
    have hu0 : 0 < |y| + 1 := by positivity
    have h_analytic_on_ball : ∀ τ, ‖laplace_transform_fourier_analysis T (F τ) ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ C_normalized / (|y| + 1) := by
      intro τ
      have e : ((x : ℂ) + y * I - (1 / 2 + δ)) = ((x - (1 / 2 + δ) : ℝ) : ℂ) + y * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ y (by linarith) (by linarith)).trans ?_
      rw [add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (norm_bound_13 τ) hu0.le
    have h_good_structure_bound : ∀ τ, ‖laplace_transform_fourier_analysis T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖ ≤ C_normalized / (|y| + 1) := by
      intro τ
      have e : -((x : ℂ) + y * I - (1 / 2 + δ)) = ((-(x - (1 / 2 + δ)) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ (-y) (by linarith) (by linarith)).trans ?_
      rw [abs_neg, add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (norm_bound_13 τ) hu0.le
    have h_lift_preserves_pair : ∀ σ, ‖complex_group_autocorrelation T F σ ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ A / (|y| + 1) ^ 2 := by
      intro σ
      unfold complex_group_autocorrelation
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ : G, ‖laplace_transform_fourier_analysis T (F (σ * τ)) ((x : ℂ) + y * I - (1 / 2 + δ)) *
              laplace_transform_fourier_analysis T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖
          ≤ ∑ τ : G, C_normalized / (|y| + 1) * (C_normalized / (|y| + 1)) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [norm_mul]
            exact mul_le_mul (h_analytic_on_ball _) (h_good_structure_bound _) (norm_nonneg _) (by positivity)
        _ = A / (|y| + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
            field_simp
    have hasFDeriv_re_of_hasDerivAt : ((x : ℂ) + y * I).re = x := by simp
    have hasFDeriv_im_of_hasDerivAt : ((x : ℂ) + y * I).im = y := by simp
    have h_log_nonneg_59 : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have h_log_nonneg_26 : Real.log (2 + |y|) ≤ |y| + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + |y| by positivity)
      linarith
    have h_log_nonneg_49 : ∀ k, ‖logDeriv (D.fn k) ((x : ℂ) + y * I)‖ ≤ B * (|y| + 1) := by
      intro k
      have h := orbit_separation_2 k δ ((x : ℂ) + y * I) hδ (by linarith) (by rw [hasFDeriv_re_of_hasDerivAt]; exact hx0)
        (by rw [hasFDeriv_re_of_hasDerivAt]; linarith)
      rw [hasFDeriv_im_of_hasDerivAt] at h
      refine h.trans ?_
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self group_action_orbit_separation) h_log_nonneg_59).trans
        (mul_le_mul_of_nonneg_left h_log_nonneg_26 (abs_nonneg group_action_orbit_separation))
    have hB0 : 0 ≤ B := by positivity
    rw [hfd]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : G, ‖complex_group_autocorrelation T F σ ((x : ℂ) + y * I - (1 / 2 + δ)) *
            ∑ k, D.coef σ k * logDeriv (D.fn k) ((x : ℂ) + y * I)‖
        ≤ ∑ σ : G, A / (|y| + 1) ^ 2 * ((∑ k, ‖D.coef σ k‖) * (B * (|y| + 1))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul]
          refine mul_le_mul (h_lift_preserves_pair σ) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (h_log_nonneg_49 k) (norm_nonneg _)
      _ = K / (|y| + 1) := by
          rw [hK, h_divisibility_2, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          field_simp
  have hε : Tendsto (fun y : ℝ => K / (y + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have key := contour_integral_shift_invariance (f := f) hδ2 hf (hint _ le_rfl hδ2) (hint 2 hδ2 le_rfl) hε homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have eL : ∀ t : ℝ, f ((2 : ℝ) + t * I) = ∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  have inverse_complexity_factor : ∀ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) = ∑ σ : G, complex_group_autocorrelation T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  calc _ = ∫ t : ℝ, f ((2 : ℝ) + t * I) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => (eL t).symm)
    _ = ∫ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) := key.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => inverse_complexity_factor t)

end spectral_character_approximation.fourier_analysis
