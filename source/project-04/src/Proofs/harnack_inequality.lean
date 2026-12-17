import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.harnack_inequality

variable {N : ℕ}

private lemma cone_squared_norm_nonnegativity (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma norm_pos_on_sphere {v : complex_vector_main_multivariable_approximation N} (fatou_component : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fatou_component
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma norm_sq_has_deriv {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} {t : ℝ} (hX : DifferentiableAt ℂ X (↑t * z)) :
    HasDerivAt (fun s : ℝ => squared_norm_sum_main_multivariable_approximation (X (↑s * z)))
      (∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) t := by
  have h1 : HasDerivAt (X ∘ fun w : ℂ => w * z) (z • deriv X (↑t * z)) (↑t) :=
    hX.hasDerivAt.scomp (↑t) (hasDerivAt_mul_const z)
  have h2 : HasDerivAt (fun s : ℝ => X (↑s * z)) (z • deriv X (↑t * z)) t := by
    have h3 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa [Function.comp_def] using h3
  unfold squared_norm_sum_main_multivariable_approximation
  exact HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.1 h2) i).norm_sq

private lemma inner_product_bound_by_norm_sq (a b : complex_vector_main_multivariable_approximation N) (c : ℝ) (hc : 0 < c) (hb : ∑ i, ‖b i‖ ^ 2 ≤ c ^ 2 * squared_norm_sum_main_multivariable_approximation a) :
    |∑ i, 2 * inner ℝ (a i) (b i)| ≤ 2 * c * squared_norm_sum_main_multivariable_approximation a := by
  have key : ∀ i, |2 * inner ℝ (a i) (b i)| ≤ c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c := by
    intro i
    have h1 : |inner ℝ (a i) (b i)| ≤ ‖a i‖ * ‖b i‖ := abs_real_inner_le_norm _ _
    have h2 : c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c - 2 * (‖a i‖ * ‖b i‖) = (c * ‖a i‖ - ‖b i‖) ^ 2 / c := by
      field_simp
      ring
    have h3 : 0 ≤ (c * ‖a i‖ - ‖b i‖) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
    rw [abs_mul, abs_two]
    linarith
  calc |∑ i, 2 * inner ℝ (a i) (b i)| ≤ ∑ i, |2 * inner ℝ (a i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c) := Finset.sum_le_sum fun i _ => key i
    _ = c * squared_norm_sum_main_multivariable_approximation a + (∑ i, ‖b i‖ ^ 2) / c := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rfl
    _ ≤ c * squared_norm_sum_main_multivariable_approximation a + c ^ 2 * squared_norm_sum_main_multivariable_approximation a / c := by gcongr
    _ = 2 * c * squared_norm_sum_main_multivariable_approximation a := by
      field_simp
      ring

theorem harnack_inequality_for_nonvanishing (hE : derivative_norm_integral_bound) (L r : ℝ) (hr : r < 1) :
    ∃ κ : ℝ, ∀ X : ℂ → complex_vector_main_multivariable_approximation N, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0) →
      IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball 0 1) → winding_number_integral X ≤ L →
        ∀ z ∈ closedBall (0 : ℂ) r, Real.exp (-κ) * squared_norm_sum_main_multivariable_approximation (X 0) ≤ squared_norm_sum_main_multivariable_approximation (X z) ∧ squared_norm_sum_main_multivariable_approximation (X z) ≤ Real.exp κ * squared_norm_sum_main_multivariable_approximation (X 0) := by
  obtain ⟨b, hb⟩ := hE N L
  have h_scaling_bound : max r 0 < 1 := max_lt hr one_pos
  have hs0 : 0 < 1 - max r 0 := by linarith
  have h_log_height_nonneg_2 : 0 ≤ |b| * |L| / (1 - max r 0) ^ 2 := by positivity
  have hc0 : 0 < Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) := Real.sqrt_pos.2 (by linarith)
  have h_sqrt_sq_eq : Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) ^ 2 = |b| * |L| / (1 - max r 0) ^ 2 + 1 :=
    Real.sq_sqrt (by linarith)
  refine ⟨2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1), fun X hX h_log_height_nonneg_3 hint h_etale_field z hz => ?_⟩
  have hz' : ‖z‖ ≤ max r 0 := (mem_closedBall_zero_iff.1 hz).trans (le_max_left _ _)
  have h_diff_determinant : ∀ a : ℂ, ‖a‖ ≤ max r 0 →
      squared_norm_sum_main_multivariable_approximation (deriv X a) ≤ |b| * |L| / (1 - max r 0) ^ 2 * squared_norm_sum_main_multivariable_approximation (X a) := by
    intro a ha
    have hsub : ball a (1 - max r 0) ⊆ ball (0 : ℂ) 1 := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hnn : ∀ w, 0 ≤ squared_norm_sum_main_multivariable_approximation (deriv X w) / squared_norm_sum_main_multivariable_approximation (X w) := fun w => div_nonneg (cone_squared_norm_nonnegativity _) (cone_squared_norm_nonnegativity _)
    have hI : ∫ w in ball a (1 - max r 0), squared_norm_sum_main_multivariable_approximation (deriv X w) / squared_norm_sum_main_multivariable_approximation (X w) ≤ winding_number_integral X := by
      unfold winding_number_integral
      exact setIntegral_mono_set hint (ae_of_all _ hnn) hsub.eventuallyLE
    have hI0 : 0 ≤ ∫ w in ball a (1 - max r 0), squared_norm_sum_main_multivariable_approximation (deriv X w) / squared_norm_sum_main_multivariable_approximation (X w) :=
      setIntegral_nonneg measurableSet_ball fun w _ => hnn w
    have key := hb X a (1 - max r 0) hs0 (hX.mono hsub) (fun w hw => h_log_height_nonneg_3 w (hsub hw)) (hint.mono_set hsub)
      (hI.trans h_etale_field)
    have h_analytic_at_2 : 0 < squared_norm_sum_main_multivariable_approximation (X a) := norm_pos_on_sphere (h_log_height_nonneg_3 a (by rw [mem_ball_zero_iff]; linarith))
    have h1 : (1 - max r 0) ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a)) ≤ |b| * |L| := by
      calc _ ≤ b * ∫ w in ball a (1 - max r 0), squared_norm_sum_main_multivariable_approximation (deriv X w) / squared_norm_sum_main_multivariable_approximation (X w) := key
        _ ≤ |b| * ∫ w in ball a (1 - max r 0), squared_norm_sum_main_multivariable_approximation (deriv X w) / squared_norm_sum_main_multivariable_approximation (X w) :=
          mul_le_mul_of_nonneg_right (le_abs_self b) hI0
        _ ≤ |b| * |L| := mul_le_mul_of_nonneg_left ((hI.trans h_etale_field).trans (le_abs_self L)) (abs_nonneg b)
    have h2 : squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a) ≤ |b| * |L| / (1 - max r 0) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (div_le_iff₀ h_analytic_at_2).1 h2
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖(↑t : ℂ) * z‖ ≤ max r 0 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * max r 0 := mul_le_mul ht.2 hz' (norm_nonneg _) zero_le_one
      _ = max r 0 := one_mul _
  have opaque_X_property_from_group_data : ∀ t ∈ Icc (0 : ℝ) 1, (↑t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff]
    linarith [hmem t ht]
  have h_norm_pos_7 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < squared_norm_sum_main_multivariable_approximation (X (↑t * z)) := fun t ht => norm_pos_on_sphere (h_log_height_nonneg_3 _ (opaque_X_property_from_group_data t ht))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Real.log (squared_norm_sum_main_multivariable_approximation (X (↑s * z))))
      ((∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) / squared_norm_sum_main_multivariable_approximation (X (↑t * z))) t := by
    intro t ht
    have hd : DifferentiableAt ℂ X (↑t * z) := hX.differentiableAt (isOpen_ball.mem_nhds (opaque_X_property_from_group_data t ht))
    exact (norm_sq_has_deriv hd).log (h_norm_pos_7 t ht).ne'
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) / squared_norm_sum_main_multivariable_approximation (X (↑t * z))‖ ≤
        2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have chi_in_weighted_set := h_norm_pos_7 t ht'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos chi_in_weighted_set, div_le_iff₀ chi_in_weighted_set]
    apply inner_product_bound_by_norm_sq _ _ _ hc0
    have coordinate_satisfies_H : ‖z‖ ≤ 1 := by linarith
    calc ∑ i, ‖(z • deriv X (↑t * z)) i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (deriv X (↑t * z)) := by
          unfold squared_norm_sum_main_multivariable_approximation
          gcongr with i
          rw [Pi.smul_apply, smul_eq_mul, norm_mul]
          calc ‖z‖ * ‖deriv X (↑t * z) i‖ ≤ 1 * ‖deriv X (↑t * z) i‖ := by gcongr
            _ = _ := one_mul _
      _ ≤ |b| * |L| / (1 - max r 0) ^ 2 * squared_norm_sum_main_multivariable_approximation (X (↑t * z)) := h_diff_determinant _ (hmem t ht')
      _ ≤ Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) ^ 2 * squared_norm_sum_main_multivariable_approximation (X (↑t * z)) := by
          rw [h_sqrt_sq_eq]
          gcongr
          linarith
  have norm_image_sub_le_x := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound 1
    (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero, mul_one] at norm_image_sub_le_x
  rw [Real.norm_eq_abs, abs_le] at norm_image_sub_le_x
  have h0 : 0 < squared_norm_sum_main_multivariable_approximation (X 0) := norm_pos_on_sphere (h_log_height_nonneg_3 0 (by simp))
  have coordinate_satisfies_H : 0 < squared_norm_sum_main_multivariable_approximation (X z) := by simpa using h_norm_pos_7 1 (right_mem_Icc.2 zero_le_one)
  constructor
  · have := Real.exp_le_exp.2 (show -(2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1)) + Real.log (squared_norm_sum_main_multivariable_approximation (X 0)) ≤
      Real.log (squared_norm_sum_main_multivariable_approximation (X z)) by linarith)
    rwa [Real.exp_add, Real.exp_log h0, Real.exp_log coordinate_satisfies_H] at this
  · have := Real.exp_le_exp.2 (show Real.log (squared_norm_sum_main_multivariable_approximation (X z)) ≤
      2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) + Real.log (squared_norm_sum_main_multivariable_approximation (X 0)) by linarith)
    rwa [Real.exp_add, Real.exp_log h0, Real.exp_log coordinate_satisfies_H] at this

end bounded_height_framework.main_multivariable_approximation.harnack_inequality
