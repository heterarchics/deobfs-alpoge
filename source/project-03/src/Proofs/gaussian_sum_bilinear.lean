module
public import Proofs.theta_series_analyticity_3

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def bilinear_form_pi_i (u : Fin g → ℂ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (Real.pi * I * u i * u j) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i))

private lemma bilinear_form_eval_gaussian_theta_transformations (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    bilinear_form_pi_i u τ = ∑ i, ∑ j, Real.pi * I * u i * u j * τ i j := by
  simp [bilinear_form_pi_i]

private lemma bilinear_form_quadratic (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    Real.pi * I * (u ⬝ᵥ Matrix.of τ *ᵥ u) = bilinear_form_pi_i u τ := by
  rw [bilinear_form_eval_gaussian_theta_transformations]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma eval_bilinear_form_symm (u : Fin g → ℂ) (D : Matrix (Fin g) (Fin g) ℂ) :
    eval u (pair_product_from_option D) = bilinear_form_pi_i u (Matrix.of.symm D) := by
  rw [bilinear_form_eval_gaussian_theta_transformations]
  simp only [pair_product_from_option, map_mul, map_sum, eval_C, eval_X, Finset.mul_sum,
    Matrix.of_symm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def phase_factor_gaussian_theta_transformations_3 {M : ℕ} (c : derivation_rank_kernel_structure g M) (u : Fin g → ℂ) : ℂ :=
  2 * Real.pi * I * (u ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)

private lemma gaussian_sum_decomposition_gaussian_theta_transformations (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Fin g → Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    theta_summand_gaussian_theta_transformations_5 M P (Matrix.of τ) c n = eval (lattice_shift_frac_part c n) P *
      exp (bilinear_form_pi_i (lattice_shift_frac_part c n) τ + phase_factor_gaussian_theta_transformations_3 c (lattice_shift_frac_part c n)) := by
  rw [theta_summand_gaussian_theta_transformations_5, bilinear_form_quadratic, phase_factor_gaussian_theta_transformations_3]

private lemma gaussian_sum_product_rule (M : ℕ) (P Q : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    theta_summand_gaussian_theta_transformations_5 M (P * Q) τ c n =
      eval (lattice_shift_frac_part c n) Q * theta_summand_gaussian_theta_transformations_5 M P τ c n := by
  simp only [theta_summand_gaussian_theta_transformations_5, eval_mul]
  ring

private lemma gaussian_sum_fderiv (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) (τ : Fin g → Fin g → ℂ) :
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => theta_summand_gaussian_theta_transformations_5 M P (Matrix.of τ) c n)
      (theta_summand_gaussian_theta_transformations_5 M P (Matrix.of τ) c n • bilinear_form_pi_i (lattice_shift_frac_part c n)) τ := by
  simp_rw [gaussian_sum_decomposition_gaussian_theta_transformations]
  have := (((bilinear_form_pi_i (lattice_shift_frac_part c n)).hasFDerivAt (x := τ)).add_const
    (phase_factor_gaussian_theta_transformations_3 c (lattice_shift_frac_part c n))).cexp.const_mul (eval (lattice_shift_frac_part c n) P)
  convert this using 1
  rw [smul_smul]

private lemma bilinear_form_norm_bound_gaussian_theta_transformations (u : Fin g → ℂ) :
    ‖bilinear_form_pi_i u‖ ≤ ∑ i, ∑ j, Real.pi * ‖u i * u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [bilinear_form_eval_gaussian_theta_transformations, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : ‖τ i j‖ ≤ ‖τ‖ := (norm_le_pi_norm (τ i) j).trans (norm_le_pi_norm τ i)
  calc ‖(Real.pi : ℂ) * I * u i * u j * τ i j‖ = Real.pi * ‖u i * u j‖ * ‖τ i j‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ Real.pi * ‖u i * u j‖ * ‖τ‖ := by gcongr

private lemma gaussian_sum_derivative_norm_bound (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    ‖theta_summand_gaussian_theta_transformations_5 M P τ c n • bilinear_form_pi_i (lattice_shift_frac_part c n)‖ ≤
      ∑ i, ∑ j, Real.pi * ‖theta_summand_gaussian_theta_transformations_5 M (P * (X i * X j)) τ c n‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (bilinear_form_norm_bound_gaussian_theta_transformations _) (norm_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum, gaussian_sum_product_rule, norm_mul, eval_mul, eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma gaussian_sum_differentiability (hS : local_uniform_bound_gaussian_theta_transformations) (M : ℕ)
    (P : MvPolynomial (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) (τ₀ : Fin g → Fin g → ℂ)
    (h_tau0_nonneg : Matrix.of τ₀ ∈ positive_definite_imaginary_set g) :
    Summable (fun n =>
      theta_summand_gaussian_theta_transformations_5 M P (Matrix.of τ₀) c n • bilinear_form_pi_i (lattice_shift_frac_part c n)) ∧
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => generalized_theta_series_gaussian_theta_transformations M P (Matrix.of τ) c)
      (∑' n, theta_summand_gaussian_theta_transformations_5 M P (Matrix.of τ₀) c n • bilinear_form_pi_i (lattice_shift_frac_part c n))
      τ₀ := by
  obtain ⟨U, hU, b, hb, h_exists_4⟩ := hS g M P (Matrix.of τ₀) h_tau0_nonneg
  choose V hV w hw hwV using fun i j : Fin g => hS g M (P * (X i * X j)) (Matrix.of τ₀) h_tau0_nonneg
  have upper_half_apply : Continuous (Matrix.of : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ) :=
    continuous_id
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ τ in 𝓝 τ₀, Matrix.of τ ∈ U ∧ ∀ i j, Matrix.of τ ∈ V i j :=
    (upper_half_apply.tendsto τ₀).eventually (Filter.Eventually.and hU
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hV i j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 homogeneous_form_eval_diophantine_approximation_main_2
  have hu : Summable fun n => ∑ i, ∑ j, Real.pi * w i j n :=
    summable_sum fun i _ => summable_sum fun j _ => (hw i j).mul_left _
  have hf' : ∀ n τ, τ ∈ Metric.ball τ₀ ε →
      ‖theta_summand_gaussian_theta_transformations_5 M P (Matrix.of τ) c n • bilinear_form_pi_i (lattice_shift_frac_part c n)‖ ≤
        ∑ i, ∑ j, Real.pi * w i j n :=
    fun n τ hτ => (gaussian_sum_derivative_norm_bound M P (Matrix.of τ) c n).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwV i j _ ((hball τ hτ).2 i j) c n) Real.pi_pos.le)
  have h₀ : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε
  refine ⟨hu.of_norm_bounded fun n => hf' n τ₀ h₀, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball τ₀ ε).isPreconnected (fun n τ _ => gaussian_sum_fderiv M P c n τ) hf' h₀
    (hb.of_norm_bounded fun n => h_exists_4 _ (hball τ₀ h₀).1 c n) h₀

public theorem theta_analyticity_self_implication : implication_prop_a_to_b := by
  intro hS g M P c
  have hD : ∀ τ ∈ positive_definite_imaginary_set g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => generalized_theta_series_gaussian_theta_transformations M P (τ + t • D) c)
        (generalized_theta_series_gaussian_theta_transformations M (P * pair_product_from_option D) τ c) 0 := by
    intro τ hτ D
    have hτ' : Matrix.of (Matrix.of.symm τ) ∈ positive_definite_imaginary_set g := by simpa using hτ
    obtain ⟨hsum, hF⟩ := gaussian_sum_differentiability hS M P c _ hτ'
    have has_deriv_at_smul_single : HasDerivAt (fun t : ℂ => Matrix.of.symm τ + t • Matrix.of.symm D)
        (Matrix.of.symm D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm D)).const_add
        (Matrix.of.symm τ)
    have hcomp := hF.comp_hasDerivAt_of_eq (x := (0 : ℂ)) has_deriv_at_smul_single (by simp)
    have complex_sign_to_zmod2 := ((ContinuousLinearMap.apply ℂ ℂ (Matrix.of.symm D)).hasSum
      hsum.hasSum).tsum_eq
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul]
      at complex_sign_to_zmod2
    rw [← complex_sign_to_zmod2] at hcomp
    convert hcomp using 1
    · funext t
      simp only [Function.comp_apply]
      congr 1
    · unfold generalized_theta_series_gaussian_theta_transformations
      refine tsum_congr fun n => ?_
      rw [gaussian_sum_product_rule, eval_bilinear_form_symm, mul_comm]
      simp
  refine ⟨fun τ hτ D => (hD τ hτ D).differentiableAt, fun τ hτ => ?_, fun τ hτ => ?_, hD⟩
  · have hτ' : Matrix.of (Matrix.of.symm τ) ∈ positive_definite_imaginary_set g := by simpa using hτ
    have hsymm : Continuous
        (Matrix.of.symm : Matrix (Fin g) (Fin g) ℂ → (Fin g → Fin g → ℂ)) := continuous_id
    have := ((gaussian_sum_differentiability hS M P c _ hτ').2.continuousAt.comp_of_eq
      hsymm.continuousAt rfl).continuousWithinAt (s := positive_definite_imaginary_set g)
    simpa [Function.comp_def] using this
  · exact (gaussian_sum_differentiability hS M P c τ hτ).2.differentiableAt.differentiableWithinAt

end bounded_height_framework.gaussian_theta_transformations
