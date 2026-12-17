module

public import Proofs.gaussian_theta_continuity
public import Proofs.quadratic_form_bounds_4
public import Proofs.schur_complement_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

variable {g : ℕ}

private theorem matrix_eval_continuous_on (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M p.1 p.2 c)
      {p | symmetric_positive_definite_complex_matrix p.1} := by
  rintro ⟨τ₀, z₀⟩ h_tau0_nonneg
  obtain ⟨ε, hε, -, hC⟩ := main_theorem_gaussian_theta_transformations_7 g M τ₀ h_tau0_nonneg
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : upper_triangle_indices g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (matrix_to_symmetric_form (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [matrix_to_symmetric_form, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (matrix_to_symmetric_form (τ₀ - τ₀), z₀) = ((0 : upper_triangle_indices g → ℂ), z₀) := by
    congr 1
    funext q
    simp [matrix_to_symmetric_form]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change theta_series_with_shift_gaussian_theta_transformations_3 M p.1 p.2 c =
      theta_series_with_shift_gaussian_theta_transformations_3 M (τ₀ + matrix_from_symmetric_function (matrix_to_symmetric_form (p.1 - τ₀))) p.2 c
    rw [symmetric_form_involutive (hp.1.sub h_tau0_nonneg.1), add_sub_cancel]
  · change theta_series_with_shift_gaussian_theta_transformations_3 M τ₀ z₀ c =
      theta_series_with_shift_gaussian_theta_transformations_3 M (τ₀ + matrix_from_symmetric_function (matrix_to_symmetric_form (τ₀ - τ₀))) z₀ c
    rw [symmetric_form_involutive (h_tau0_nonneg.1.sub h_tau0_nonneg.1), add_sub_cancel]

theorem continuous_on_nonvanishing_set_holds : continuous_on_nonvanishing_set := by
  intro g M
  have hθ : ∀ c : derivation_rank_kernel_structure g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M p.1 p.2.1 c)
      {p | symmetric_positive_definite_complex_matrix p.1} := fun c =>
    (matrix_eval_continuous_on M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | symmetric_positive_definite_complex_matrix p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : derivation_rank_kernel_structure g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M p.1 0 c)
      {p | symmetric_positive_definite_complex_matrix p.1} := fun c =>
    (matrix_eval_continuous_on M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | symmetric_positive_definite_complex_matrix p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [sum_elim_linear_map_gaussian_theta_transformations_3, eval_tau_at_c, theta_series_zero_linear_term]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [sum_elim_linear_map_gaussian_theta_transformations_3]

end bounded_height_framework_2.gaussian_theta_transformations
