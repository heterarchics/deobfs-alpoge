import Proofs.viscosity_solution_equiv
import Proofs.convolution_smoothness
import Proofs.lipschitz_dominated_convergence
import Proofs.mollification_l2_bounds

noncomputable section

namespace bounded_height_framework.main_multivariable_approximation

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

private abbrev fiber_type_sign_decomposition_obstruction (n : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin n × Fin n

private def bump_function (n k : ℕ) : ContDiffBump (0 : complex_vector_main_multivariable_approximation n) where
  rIn := 1 / (k + 2)
  rOut := 2 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private def mollified_function_main_multivariable_approximation {n : ℕ} (k : ℕ) (f : complex_vector_main_multivariable_approximation n → ℂ) : complex_vector_main_multivariable_approximation n → ℂ :=
  (bump_function n k).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma bump_outer_radius_le_one {n : ℕ} (k : ℕ) : (bump_function n k).rOut ≤ 1 := by
  show 2 / ((k : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma bump_vanishes_outside_unit_ball {n : ℕ} (k : ℕ) (t : complex_vector_main_multivariable_approximation n) (ht : 1 ≤ ‖t‖) :
    (bump_function n k).normed volume t = 0 := by
  have h : t ∉ Function.support ((bump_function n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (bump_outer_radius_le_one k).trans ht
  simpa using h

private lemma mollified_vanishes_beyond_support {n : ℕ} {f : complex_vector_main_multivariable_approximation n → ℂ} {R : ℝ} (hf : ∀ x : complex_vector_main_multivariable_approximation n, R < ‖x‖ → f x = 0)
    (k : ℕ) (y : complex_vector_main_multivariable_approximation n) (hy : R + 1 < ‖y‖) : mollified_function_main_multivariable_approximation k f y = 0 :=
  convolution_smoothness_integrability.convolution_vanishes_outside_support (bump_vanishes_outside_unit_ball k) hf y hy

private lemma mollified_locally_integrable {n : ℕ} {f : complex_vector_main_multivariable_approximation n → ℂ} {R : ℝ} (hf : ∀ x : complex_vector_main_multivariable_approximation n, R < ‖x‖ → f x = 0)
    (hl : LocallyIntegrable f volume) (k : ℕ) : compact_support_test_function univ (mollified_function_main_multivariable_approximation k f) := by
  refine ⟨convolution_smoothness_integrability.convolution_smooth ((bump_function n k).contDiff_normed (μ := volume))
    ((bump_function n k).hasCompactSupport_normed (μ := volume)) hl, ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => ?_
  exact mollified_vanishes_beyond_support hf k y (by simpa using hy)

private lemma mollification_converges_in_L2 {n : ℕ} {f : complex_vector_main_multivariable_approximation n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm (fun y => mollified_function_main_multivariable_approximation k f y - f y) 2 volume) atTop (𝓝 0) := by
  refine mollification_l2_bounds.mollification_converges_to_f_in_L2 (K := 2) ?_ (fun k => ?_) hf
  · have : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact this
  · show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
    rw [mul_one_div]

private lemma mollified_weak_derivative_identity {n : ℕ} {α : Fin n → complex_vector_main_multivariable_approximation n → ℂ} {β : complex_vector_main_multivariable_approximation n → ℂ}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, compact_support_test_function univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j))
    (k : ℕ) (y : complex_vector_main_multivariable_approximation n) : ∑ j, complex_anti_holomorphic_derivative (mollified_function_main_multivariable_approximation k (α j)) y (standard_basis_vector_main_multivariable_approximation j) = mollified_function_main_multivariable_approximation k β y := by
  have hθ := convolution_smoothness_integrability.convolution_kernel_integrable ((bump_function n k).contDiff_normed (μ := volume))
    ((bump_function n k).hasCompactSupport_normed (μ := volume)) y
  simp only [mollified_function_main_multivariable_approximation, convolution_smoothness_integrability.directional_derivative_convolution_first ((bump_function n k).contDiff_normed (μ := volume))
    ((bump_function n k).hasCompactSupport_normed (μ := volume)) (hα _), convolution_smoothness_integrability.convolution_pointwise_formula,
    hw _ hθ]
  rw [integral_finsetSum _ fun j _ => convolution_smoothness_integrability.integrable_f_times_directional_derivative (hα j) hθ _,
    Finset.sum_neg_distrib]

private lemma mollified_curl_identity {n : ℕ} {α : Fin n → complex_vector_main_multivariable_approximation n → ℂ} {g : complex_vector_main_multivariable_approximation n → ℂ} {j l : Fin n}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, compact_support_test_function univ θ → ∫ y, g y * θ y = -∫ y, (α l y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - α j y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation l)))
    (k : ℕ) (y : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (mollified_function_main_multivariable_approximation k (α l)) y (standard_basis_vector_main_multivariable_approximation j) - complex_holomorphic_derivative (mollified_function_main_multivariable_approximation k (α j)) y (standard_basis_vector_main_multivariable_approximation l) = mollified_function_main_multivariable_approximation k g y := by
  have hθ := convolution_smoothness_integrability.convolution_kernel_integrable ((bump_function n k).contDiff_normed (μ := volume))
    ((bump_function n k).hasCompactSupport_normed (μ := volume)) y
  simp only [mollified_function_main_multivariable_approximation, convolution_smoothness_integrability.directional_derivative_convolution_second ((bump_function n k).contDiff_normed (μ := volume))
    ((bump_function n k).hasCompactSupport_normed (μ := volume)) (hα _), convolution_smoothness_integrability.convolution_pointwise_formula,
    hw _ hθ]
  rw [integral_sub (convolution_smoothness_integrability.integrable_kernel_product (hα l) hθ _)
    (convolution_smoothness_integrability.integrable_kernel_product (hα j) hθ _)]
  ring

private lemma bilinear_form_diagonal_inequality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |B a a - B b b| ≤ ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  have h : B a a - B b b = B (a - b) a + B b (a - b) := by simp only [map_sub, sub_apply]; ring
  rw [h]
  calc |B (a - b) a + B b (a - b)| ≤ |B (a - b) a| + |B b (a - b)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ + ‖B‖ * ‖b‖ * ‖a - b‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma complex_norm_squared_inequality (p q : ℂ) : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by
  have h : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ + ‖q‖)]
  gcongr
  exact abs_norm_sub_norm_le p q

private def weight_energy_scalar {n : ℕ} (φ : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) (w : fiber_type_sign_decomposition_obstruction n → ℂ) : ℝ :=
  complex_hessian_quadratic_form_main_multivariable_approximation φ y (fun j => w (Sum.inl j)) * Real.exp (-φ y)

private def weight_energy_full {n : ℕ} (φ : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) (w : fiber_type_sign_decomposition_obstruction n → ℂ) : ℝ :=
  (‖w (Sum.inr (Sum.inl ())) - ∑ j, complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * w (Sum.inl j)‖ ^ 2 +
    (∑ j, ∑ l, ‖w (Sum.inr (Sum.inr (j, l)))‖ ^ 2) / 2) * Real.exp (-φ y)

private def nth_element {n : ℕ} (α : Fin n → complex_vector_main_multivariable_approximation n → ℂ) (β : complex_vector_main_multivariable_approximation n → ℂ) (γ : Fin n → Fin n → complex_vector_main_multivariable_approximation n → ℂ)
    (y : complex_vector_main_multivariable_approximation n) : fiber_type_sign_decomposition_obstruction n → ℂ :=
  Sum.elim (fun j => α j y) (Sum.elim (fun _ => β y) (fun p => γ p.1 p.2 y))

private lemma quadratic_form_lipschitz_bound {n : ℕ} (f : complex_vector_main_multivariable_approximation n → ℝ) (y a b : complex_vector_main_multivariable_approximation n) :
    |complex_hessian_quadratic_form_main_multivariable_approximation f y a - complex_hessian_quadratic_form_main_multivariable_approximation f y b| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set B := fderiv ℝ (fderiv ℝ f) y
  have hI : ∀ x : complex_vector_main_multivariable_approximation n, ‖I • x‖ = ‖x‖ := fun x => by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := bilinear_form_diagonal_inequality B a b
  have h2 := bilinear_form_diagonal_inequality B (I • a) (I • b)
  rw [← smul_sub, hI, hI, hI] at h2
  have h : complex_hessian_quadratic_form_main_multivariable_approximation f y a - complex_hessian_quadratic_form_main_multivariable_approximation f y b = ((B a a - B b b) + (B (I • a) (I • a) - B (I • b) (I • b))) / 4 := by
    simp only [complex_hessian_quadratic_form_main_multivariable_approximation, B]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B a a - B b b + (B (I • a) (I • a) - B (I • b) (I • b))| / 4
      ≤ (|B a a - B b b| + |B (I • a) (I • a) - B (I • b) (I • b)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) + ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖))) / 4 := by gcongr
    _ = ‖B‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma inl_component_norm_le_full {n : ℕ} (w : fiber_type_sign_decomposition_obstruction n → ℂ) : ‖fun j => w (Sum.inl j)‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w (Sum.inl j)

private lemma norm_inr_inl_minus_sum_le_bound {n : ℕ} (d : Fin n → ℂ) (w : fiber_type_sign_decomposition_obstruction n → ℂ) :
    ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖ ≤ (1 + ∑ j, ‖d j‖) * ‖w‖ := by
  calc ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖
      ≤ ‖w (Sum.inr (Sum.inl ()))‖ + ∑ j, ‖d j‖ * ‖w (Sum.inl j)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        simp only [norm_mul, le_refl]
    _ ≤ ‖w‖ + ∑ j, ‖d j‖ * ‖w‖ := by
        gcongr with j
        · exact norm_le_pi_norm w _
        · exact norm_le_pi_norm w _
    _ = (1 + ∑ j, ‖d j‖) * ‖w‖ := by rw [← Finset.sum_mul]; ring

private lemma difference_bound_weight_energy_full {n : ℕ} (φ : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) (a b : fiber_type_sign_decomposition_obstruction n → ℂ) :
    |weight_energy_full φ y a - weight_energy_full φ y b| ≤ ((1 + ∑ j, ‖complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)‖) ^ 2 +
      (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set d : Fin n → ℂ := fun j => complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)
  set S := ∑ j, ‖d j‖
  set L : (fiber_type_sign_decomposition_obstruction n → ℂ) → ℂ := fun w => w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)
  have hL : L a - L b = L (a - b) := by
    simp only [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hX : |‖L a‖ ^ 2 - ‖L b‖ ^ 2| ≤ (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (complex_norm_squared_inequality _ _).trans ?_
    rw [hL]
    calc ‖L (a - b)‖ * (‖L a‖ + ‖L b‖) ≤ ((1 + S) * ‖a - b‖) * ((1 + S) * ‖a‖ + (1 + S) * ‖b‖) := by
          gcongr
          · exact norm_inr_inl_minus_sum_le_bound d _
          · exact norm_inr_inl_minus_sum_le_bound d _
          · exact norm_inr_inl_minus_sum_le_bound d _
      _ = (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
  have hY : |∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)| ≤
      (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)|
        ≤ ∑ j : Fin n, ∑ l : Fin n, ‖a - b‖ * (‖a‖ + ‖b‖) := by
          gcongr with j
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (complex_norm_squared_inequality _ _).trans ?_
          gcongr
          · exact norm_le_pi_norm (a - b) _
          · exact norm_le_pi_norm a _
          · exact norm_le_pi_norm b _
      _ = (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by simp [Finset.sum_const]; ring
  have h : weight_energy_full φ y a - weight_energy_full φ y b = ((‖L a‖ ^ 2 - ‖L b‖ ^ 2) +
      (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2) *
        Real.exp (-φ y) := by
    simp only [weight_energy_full, L, d, Finset.sum_sub_distrib]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp : 0 ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by positivity
  calc |‖L a‖ ^ 2 - ‖L b‖ ^ 2 + (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 -
        ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2| * Real.exp (-φ y)
      ≤ ((1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) + (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) / 2) *
          Real.exp (-φ y) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add hX ?_)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
    _ = ((1 + S) ^ 2 + (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma weight_energy_scalar_at_zero_is_zero {n : ℕ} (φ : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : weight_energy_scalar φ y 0 = 0 := by
  have h : (fun j : Fin n => (0 : fiber_type_sign_decomposition_obstruction n → ℂ) (Sum.inl j)) = 0 := rfl
  simp only [weight_energy_scalar, h, complex_hessian_quadratic_form_main_multivariable_approximation, smul_zero, map_zero, add_zero, zero_div, zero_mul]

private lemma weight_energy_full_at_zero_is_zero {n : ℕ} (φ : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : weight_energy_full φ y 0 = 0 := by
  simp [weight_energy_full]

theorem main_result_prop_triple_implication_b : triple_implication_b_main_multivariable_approximation := by
  intro _ h_reg n φ α β γ R hφ hα hβ hγ hsupp h_weighted_integral_zero
  have h_alpha_eq : ∀ j, LocallyIntegrable (α j) volume := fun j => (hα j).locallyIntegrable (by norm_num)
  have h_beta_ne_l : LocallyIntegrable β volume := hβ.locallyIntegrable (by norm_num)
  have gamma_locally_integrable : ∀ j l, LocallyIntegrable (γ j l) volume := fun j l => (hγ j l).locallyIntegrable (by norm_num)
  have h_witness_27 : ∀ x : complex_vector_main_multivariable_approximation n, R < ‖x‖ → β x = 0 := fun x hx => (hsupp x hx).1
  have alpha_vanishes : ∀ j, ∀ x : complex_vector_main_multivariable_approximation n, R < ‖x‖ → α j x = 0 := fun j x hx => ((hsupp x hx).2 j).1
  have h_vanishing_2 : ∀ j l, ∀ x : complex_vector_main_multivariable_approximation n, R < ‖x‖ → γ j l x = 0 := fun j l x hx => ((hsupp x hx).2 j).2 l
  set u : ℕ → complex_vector_main_multivariable_approximation n → fiber_type_sign_decomposition_obstruction n → ℂ := fun k =>
    nth_element (fun j => mollified_function_main_multivariable_approximation k (α j)) (mollified_function_main_multivariable_approximation k β) (fun j l => mollified_function_main_multivariable_approximation k (γ j l))
  set v : complex_vector_main_multivariable_approximation n → fiber_type_sign_decomposition_obstruction n → ℂ := nth_element α β γ
  have hk : ∀ k, ∫ y, weight_energy_scalar φ y (u k y) ≤ ∫ y, weight_energy_full φ y (u k y) := by
    intro k
    have h := h_reg n φ (fun j => mollified_function_main_multivariable_approximation k (α j)) hφ (fun j => mollified_locally_integrable (alpha_vanishes j) (h_alpha_eq j) k)
    have hd : ∀ j l y, complex_holomorphic_derivative (mollified_function_main_multivariable_approximation k (α l)) y (standard_basis_vector_main_multivariable_approximation j) - complex_holomorphic_derivative (mollified_function_main_multivariable_approximation k (α j)) y (standard_basis_vector_main_multivariable_approximation l) =
        mollified_function_main_multivariable_approximation k (γ j l) y := fun j l y => mollified_curl_identity h_alpha_eq (fun θ hθ => (h_weighted_integral_zero θ hθ).2 j l) k y
    have hs : ∀ y, ∑ j, complex_anti_holomorphic_derivative (mollified_function_main_multivariable_approximation k (α j)) y (standard_basis_vector_main_multivariable_approximation j) = mollified_function_main_multivariable_approximation k β y :=
      mollified_weak_derivative_identity h_alpha_eq (fun θ hθ => (h_weighted_integral_zero θ hθ).1) k
    simp only [Finset.sum_sub_distrib, hs, hd] at h
    exact h
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hφc : Continuous (fderiv ℝ (fun z => (φ z : ℂ))) :=
    (ofRealCLM.contDiff.comp hφ).continuous_fderiv (by simp)
  have hdc : ∀ j, Continuous fun y => complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) := fun j => by
    unfold complex_anti_holomorphic_derivative; fun_prop
  set K : Set (complex_vector_main_multivariable_approximation n) := closedBall 0 (R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (R + 1)
  have phi_bound := hφ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y)) (by fun_prop)
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ((1 + ∑ j, ‖complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)‖) ^ 2 + (n : ℝ) * n / 2) *
      Real.exp (-φ y)) (by fun_prop)
  have apply_hg_mem : ∀ k, ∀ y ∉ K, u k y = 0 := fun k y hy => by
    have hy' : R + 1 < ‖y‖ := by simpa [K] using hy
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact mollified_vanishes_beyond_support (alpha_vanishes j) k y hy'
    · exact mollified_vanishes_beyond_support h_witness_27 k y hy'
    · exact mollified_vanishes_beyond_support (h_vanishing_2 j l) k y hy'
  have nat_abs_bound : ∀ y ∉ K, v y = 0 := fun y hy => by
    have hy' : R < ‖y‖ := by have : R + 1 < ‖y‖ := by simpa [K] using hy
                             linarith
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact alpha_vanishes j y hy'
    · exact h_witness_27 y hy'
    · exact h_vanishing_2 j l y hy'
  have hu : ∀ k i, MemLp (fun y => u k y i) 2 := fun k i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact mollification_l2_bounds.smoothed_function_memLp _ (hα j)
    · exact mollification_l2_bounds.smoothed_function_memLp _ hβ
    · exact mollification_l2_bounds.smoothed_function_memLp _ (hγ j l)
  have boolean_component_weight : ∀ i, MemLp (fun y => v y i) 2 := fun i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hα j
    · exact hβ
    · exact hγ j l
  have hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
    intro i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact mollification_converges_in_L2 (hα j)
    · exact mollification_converges_in_L2 hβ
    · exact mollification_converges_in_L2 (hγ j l)
  have hL : Tendsto (fun k => ∫ y, weight_energy_scalar φ y (u k y)) atTop (𝓝 (∫ y, weight_energy_scalar φ y (v y))) := by
    refine lipschitz_integrability.dominated_convergence_lipschitz _ ?_ K (M / 2) (fun y hy a b => ?_)
      (weight_energy_scalar_at_zero_is_zero φ) hu boolean_component_weight apply_hg_mem nat_abs_bound hlim
    · unfold weight_energy_scalar complex_hessian_quadratic_form_main_multivariable_approximation; fun_prop
    · have hB := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      simp only [weight_energy_scalar]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |complex_hessian_quadratic_form_main_multivariable_approximation φ y (fun j => a (Sum.inl j)) - complex_hessian_quadratic_form_main_multivariable_approximation φ y (fun j => b (Sum.inl j))| * Real.exp (-φ y)
          ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖(fun j => a (Sum.inl j)) - fun j => b (Sum.inl j)‖ *
              (‖fun j => a (Sum.inl j)‖ + ‖fun j => b (Sum.inl j)‖)) * Real.exp (-φ y) := by
            gcongr; exact quadratic_form_lipschitz_bound φ y _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) * Real.exp (-φ y) := by
            gcongr
            · exact inl_component_norm_le_full (a - b)
            · exact inl_component_norm_le_full a
            · exact inl_component_norm_le_full b
        _ = ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y) / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
        _ ≤ M / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by gcongr
  have hR : Tendsto (fun k => ∫ y, weight_energy_full φ y (u k y)) atTop (𝓝 (∫ y, weight_energy_full φ y (v y))) := by
    refine lipschitz_integrability.dominated_convergence_lipschitz _ ?_ K N (fun y hy a b => ?_)
      (weight_energy_full_at_zero_is_zero φ) hu boolean_component_weight apply_hg_mem nat_abs_bound hlim
    · have := hdc; unfold weight_energy_full; fun_prop
    · refine (difference_bound_weight_energy_full φ y a b).trans ?_
      have hB := hN y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      gcongr
  exact le_of_tendsto_of_tendsto' hL hR hk

end bounded_height_framework.main_multivariable_approximation
