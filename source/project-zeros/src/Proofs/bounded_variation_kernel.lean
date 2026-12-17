module

public import Proofs.fourier_bounded_variation
public import Proofs.exp_norm_complex_diff
public import Proofs.log_derivative_integral_bound

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

private theorem bounded_variation_implies_bounded_fourier_analysis {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) : ∃ M : ℝ, ∀ u ∈ Set.Icc 0 T, |F u| ≤ M := by
  refine ⟨|F 0| + (eVariationOn F (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := eVariationOn.edist_le F hu h0
  have h2 : dist (F u) (F 0) ≤ (eVariationOn F (Set.Icc 0 T)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hbv h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (F u) (F 0)
  linarith

private theorem log_two_plus_abs_t_bound (t : ℝ) : Real.log (2 + |t|) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have h1 := Real.log_le_rpow_div (x := 2 + |t|) (by positivity) (by norm_num : (0:ℝ) < 1 / 2)
  have h2 : (2 + |t|) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 : (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := by positivity
  have h5 : (2 + |t|) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (2 + |t|) ^ (1 / 2 : ℝ) := by ring
  rw [h5] at h1
  calc Real.log (2 + |t|) ≤ 2 * (2 + |t|) ^ (1 / 2 : ℝ) := h1
    _ ≤ 2 * ((2:ℝ) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ)) := by linarith
    _ ≤ 2 * (2 * (1 + |t|) ^ (1 / 2 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right h3 h4]
    _ = 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by ring

theorem integrability_of_kernel_times_log_derivative (D : analytic_input_data sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : measurable_bounded_variation_support T F) (σ : G) (k : D.idx) {c : ℝ}
    (hc0 : 1 / 2 + δ ≤ c) (hc1 : c ≤ 2) :
    Integrable fun t : ℝ =>
      complex_group_autocorrelation T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I) := by
  set a : ℝ := c - (1 / 2 + δ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have main_implication_one_holds_number_theoretic_transfer : a ≤ 2 := by rw [ha]; linarith
  have hz : ∀ t : ℝ, (c : ℂ) - (1 / 2 + δ) + t * I = (a : ℂ) + t * I := by
    intro t; rw [ha]; push_cast; ring
  have h_frobenius_defect_eq := fun τ => fourier_bounded_variation_decay hT (hF τ).1 (hF τ).2.1 (-2) 2
  choose evaluation_construction_data h_finrank_bound_3 using h_frobenius_defect_eq
  obtain ⟨group_action_orbit_separation, -, hL⟩ := D.log_deriv_and_integral_log_bound
  set S : ℝ := ∑ τ : G, evaluation_construction_data (σ * τ) * evaluation_construction_data τ with hS
  have hP : ∀ t : ℝ, ‖complex_group_autocorrelation T F σ (c - (1 / 2 + δ) + t * I)‖ ≤ S / (1 + |t|) ^ 2 := by
    intro t
    rw [hz t]
    unfold complex_group_autocorrelation
    rw [hS, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul]
    have h1 := h_finrank_bound_3 (σ * τ) a t (by linarith) main_implication_one_holds_number_theoretic_transfer
    have h2 := h_finrank_bound_3 τ (-a) (-t) (by linarith) (by linarith)
    have hneg : -((a : ℂ) + t * I) = ((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [← hneg, abs_neg] at h2
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖laplace_transform_fourier_analysis T (F (σ * τ)) (a + t * I)‖ * ‖laplace_transform_fourier_analysis T (F τ) (-(a + t * I))‖
        ≤ evaluation_construction_data (σ * τ) / (1 + |t|) * (evaluation_construction_data τ / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = evaluation_construction_data (σ * τ) * evaluation_construction_data τ / (1 + |t|) ^ 2 := by field_simp
  have cardinality_bound_9 : ∀ t : ℝ, ‖logDeriv (D.fn k) (c + t * I)‖ ≤ group_action_orbit_separation * Real.log (2 + |t|) / δ := by
    intro t
    have hasFDeriv_re_of_hasDerivAt : ((c : ℂ) + t * I).re = c := by simp
    have hasFDeriv_im_of_hasDerivAt : ((c : ℂ) + t * I).im = t := by simp
    have := hL k δ (c + t * I) hδ (by linarith) (by rw [hasFDeriv_re_of_hasDerivAt]; exact hc0) (by rw [hasFDeriv_re_of_hasDerivAt]; linarith)
    rwa [hasFDeriv_im_of_hasDerivAt] at this
  have hLc : ∀ τ, Continuous (laplace_transform_fourier_analysis T (F τ)) := by
    intro τ
    obtain ⟨M, hM⟩ := bounded_variation_implies_bounded_fourier_analysis hT.le (hF τ).2.1
    exact (complex_differentiability_of_integral hT.le (hF τ).1 hM).continuous
  have coeff_complex_height_bound : Continuous (fun t : ℝ => (c : ℂ) - (1 / 2 + δ) + t * I) := by fun_prop
  have hPc : Continuous (fun t : ℝ => complex_group_autocorrelation T F σ (c - (1 / 2 + δ) + t * I)) := by
    unfold complex_group_autocorrelation
    exact continuous_finsetSum _ fun τ _ => ((hLc _).comp coeff_complex_height_bound).mul ((hLc _).comp coeff_complex_height_bound.neg)
  have h_support_finite_3 : Measurable (fun t : ℝ => logDeriv (D.fn k) (c + t * I)) := by
    have h1 : Measurable (logDeriv (D.fn k)) := by
      unfold logDeriv
      exact (measurable_deriv _).div (D.entire_function_subalgebra k).continuous.measurable
    exact h1.comp (by fun_prop : Continuous (fun t : ℝ => (c : ℂ) + t * I)).measurable
  have hg : Integrable (fun t : ℝ => 4 * |S| * |group_action_orbit_separation| / δ * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hg.mono' (hPc.aestronglyMeasurable.mul h_support_finite_3.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  have hx : 0 < 1 + |t| := by positivity
  have h_log_nonneg_59 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hxr : (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hx]
    norm_num
  have hS' : S / (1 + |t|) ^ 2 ≤ |S| / (1 + |t|) ^ 2 :=
    div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
  have h_pi_property : group_action_orbit_separation * Real.log (2 + |t|) / δ ≤ |group_action_orbit_separation| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ := by
    apply div_le_div_of_nonneg_right _ hδ.le
    calc group_action_orbit_separation * Real.log (2 + |t|) ≤ |group_action_orbit_separation| * Real.log (2 + |t|) :=
          mul_le_mul_of_nonneg_right (le_abs_self group_action_orbit_separation) h_log_nonneg_59
      _ ≤ |group_action_orbit_separation| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (log_two_plus_abs_t_bound t) (abs_nonneg group_action_orbit_separation)
  rw [norm_mul, Real.norm_eq_abs t]
  calc ‖complex_group_autocorrelation T F σ (c - (1 / 2 + δ) + t * I)‖ * ‖logDeriv (D.fn k) (c + t * I)‖
      ≤ S / (1 + |t|) ^ 2 * (group_action_orbit_separation * Real.log (2 + |t|) / δ) :=
        mul_le_mul (hP t) (cardinality_bound_9 t) (norm_nonneg _) ((norm_nonneg _).trans (hP t))
    _ ≤ |S| / (1 + |t|) ^ 2 * (|group_action_orbit_separation| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ) :=
        mul_le_mul hS' h_pi_property ((norm_nonneg _).trans (cardinality_bound_9 t)) (by positivity)
    _ = 4 * |S| * |group_action_orbit_separation| / δ * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by ring
    _ = 4 * |S| * |group_action_orbit_separation| / δ * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [hxr]

end spectral_character_approximation.fourier_analysis
