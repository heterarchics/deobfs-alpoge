module
public import Proofs.theta_quotient_local_ring
public import Proofs.dft_gaussian_theta_embedding
public import Proofs.theta_frame_nonvanishing
public import Proofs.gaussian_summability_theta_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}



private def fin_to_int_embedding_gaussian_theta_transformations {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma map_smul_gaussian_theta_transformations (m : ℤ) (u : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (m • u) = (m : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 u := by
  ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma dot_product_preserved (u v : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 u ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct]

private lemma dft_basis_formula {M : ℕ} (a : Fin g → Fin M) :
    rational_embedding_gaussian_theta_transformations M a = (M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 (fin_to_int_embedding_gaussian_theta_transformations a) := by
  ext j; simp [rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2, fin_to_int_embedding_gaussian_theta_transformations, div_eq_inv_mul]

private lemma exp_periodic_2 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def partial_fderiv_of_theta (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (c : derivation_rank_kernel_structure g M) (w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (fun x => theta_series_with_shift_gaussian_theta_transformations_3 M τ x c) w (Pi.single k 1)

private def wronskian_like_expression_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (b c : derivation_rank_kernel_structure g M) (w : Fin g → ℂ) : ℂ :=
  theta_series_with_shift_gaussian_theta_transformations_3 M τ w b * partial_fderiv_of_theta M τ k c w - theta_series_with_shift_gaussian_theta_transformations_3 M τ w c * partial_fderiv_of_theta M τ k b w

private lemma theta_integer_shift_invariance {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ (w + int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q)) c = theta_series_with_shift_gaussian_theta_transformations_3 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [theta_sum_decomposition_gaussian_theta_transformations, theta_sum_decomposition_gaussian_theta_transformations, theta_z_integer_shift]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  rw [← Complex.exp_int_mul_two_pi_mul_I (fin_to_int_embedding_gaussian_theta_transformations c.1 ⬝ᵥ q)]
  congr 1
  rw [dft_basis_formula, map_smul_gaussian_theta_transformations, smul_dotProduct, dotProduct_smul, dot_product_preserved]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma gaussian_sum_shift_identity_gaussian_theta_transformations {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (c : derivation_rank_kernel_structure g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ (w + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • p)) c =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (int_to_complex_embedding_gaussian_theta_transformations_2 p ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p)) +
        ((-(2 * Real.pi * I * M)) • int_to_complex_embedding_gaussian_theta_transformations_2 p) ⬝ᵥ w) * theta_series_with_shift_gaussian_theta_transformations_3 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [theta_sum_decomposition_gaussian_theta_transformations, theta_sum_decomposition_gaussian_theta_transformations,
    theta_tau_integer_shift hτ]
  congr 1
  rw [← exp_periodic_2 _ (p ⬝ᵥ fin_to_int_embedding_gaussian_theta_transformations c.2)]
  congr 1
  rw [dft_basis_formula, map_smul_gaussian_theta_transformations]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, smul_eq_mul,
    Int.cast_natCast, dot_product_preserved]
  field_simp
  ring

private lemma fderiv_of_exponential_shift {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (v μ : Fin g → ℂ) (κ : ℂ) (h : ∀ w, F (w + v) = exp (κ + μ ⬝ᵥ w) * F w) (w e : Fin g → ℂ) :
    fderiv ℂ F (w + v) e = exp (κ + μ ⬝ᵥ w) * (fderiv ℂ F w e + (μ ⬝ᵥ e) * F w) := by
  have h_sum_elim_eq : (fun x => F (x + v)) = fun x => exp (κ + μ ⬝ᵥ x) * F x := funext h
  have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := w) v
  rw [h_sum_elim_eq] at h1
  rw [← h1]
  set L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, μ j • ContinuousLinearMap.proj j with hessian_def
  have hL : ∀ x, L x = μ ⬝ᵥ x := fun x => by
    simp [hessian_def, dotProduct]
  have h_linear_map : HasFDerivAt (fun x => κ + μ ⬝ᵥ x) L w := by
    have h_option_elim_eq : (fun x => κ + μ ⬝ᵥ x) = fun x => κ + L x := funext fun x => by rw [hL]
    rw [h_option_elim_eq]
    exact (L.hasFDerivAt).const_add κ
  have hd := h_linear_map.cexp.mul (hF w).hasFDerivAt
  rw [show (fun x => exp (κ + μ ⬝ᵥ x) * F x) = (fun x => exp (κ + μ ⬝ᵥ x)) * F from rfl, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hL]
  ring

private lemma theta_differentiable_gaussian_theta_transformations_2 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (c : derivation_rank_kernel_structure g M) : Differentiable ℂ fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c :=
  differentiableOn_univ.mp (theta_function_analytic_on_univ g M τ hτ c).differentiableOn

private lemma differentiable_theta_function {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (k : Fin g) (c : derivation_rank_kernel_structure g M) :
    Differentiable ℂ (partial_fderiv_of_theta M τ k c) := by
  have h := differentiableOn_univ.mp ((theta_function_analytic_on_univ g M τ hτ c).fderiv).differentiableOn
  exact h.clm_apply (differentiable_const _)

private lemma theta_periodic_integer_shift {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g) (b c : derivation_rank_kernel_structure g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    wronskian_like_expression_gaussian_theta_transformations M τ k b c (w + int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q)) = wronskian_like_expression_gaussian_theta_transformations M τ k b c w := by
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ d : derivation_rank_kernel_structure g M,
      partial_fderiv_of_theta M τ k d (w + int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q)) = partial_fderiv_of_theta M τ k d w := by
    intro d
    unfold partial_fderiv_of_theta
    rw [← fderiv_comp_add_right]
    simp only [theta_integer_shift_invariance]
  unfold wronskian_like_expression_gaussian_theta_transformations
  rw [valuation_bound_estimate_discriminant_solution_decomposition, valuation_bound_estimate_discriminant_solution_decomposition, theta_integer_shift_invariance, theta_integer_shift_invariance]

private lemma theta_quasi_periodic_tau_shift {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (k : Fin g) (b c : derivation_rank_kernel_structure g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    wronskian_like_expression_gaussian_theta_transformations M τ k b c (w + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (int_to_complex_embedding_gaussian_theta_transformations_2 p ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p)) +
        ((-(2 * Real.pi * I * M)) • int_to_complex_embedding_gaussian_theta_transformations_2 p) ⬝ᵥ w) ^ 2 * wronskian_like_expression_gaussian_theta_transformations M τ k b c w := by
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ d : derivation_rank_kernel_structure g M, partial_fderiv_of_theta M τ k d (w + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (int_to_complex_embedding_gaussian_theta_transformations_2 p ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p)) +
        ((-(2 * Real.pi * I * M)) • int_to_complex_embedding_gaussian_theta_transformations_2 p) ⬝ᵥ w) * (partial_fderiv_of_theta M τ k d w +
          (((-(2 * Real.pi * I * M)) • int_to_complex_embedding_gaussian_theta_transformations_2 p) ⬝ᵥ Pi.single k 1) * theta_series_with_shift_gaussian_theta_transformations_3 M τ w d) :=
    fun d => fderiv_of_exponential_shift (theta_differentiable_gaussian_theta_transformations_2 hτ d) _ _ _
      (fun x => gaussian_sum_shift_identity_gaussian_theta_transformations hτ.1 d p x) w _
  unfold wronskian_like_expression_gaussian_theta_transformations
  rw [valuation_bound_estimate_discriminant_solution_decomposition, valuation_bound_estimate_discriminant_solution_decomposition, gaussian_sum_shift_identity_gaussian_theta_transformations hτ.1, gaussian_sum_shift_identity_gaussian_theta_transformations hτ.1]
  ring

private lemma theta_functional_equation_gaussian_theta_transformations_2 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (k : Fin g) (b c : derivation_rank_kernel_structure g M) :
    modular_form_transformation_property (M ^ 2 + M ^ 2) τ fun z => wronskian_like_expression_gaussian_theta_transformations M τ k b c ((M : ℂ) • z) := by
  have hW : Differentiable ℂ fun w => wronskian_like_expression_gaussian_theta_transformations M τ k b c w := by
    simp only [wronskian_like_expression_gaussian_theta_transformations]
    exact ((theta_differentiable_gaussian_theta_transformations_2 hτ b).mul (differentiable_theta_function hτ k c)).sub
      ((theta_differentiable_gaussian_theta_transformations_2 hτ c).mul (differentiable_theta_function hτ k b))
  have hs : Differentiable ℂ fun z : Fin g → ℂ => (M : ℂ) • z := by fun_prop
  refine ⟨hW.comp hs, fun m z => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [smul_add, show (M : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 m = int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m) by
      rw [map_smul_gaussian_theta_transformations, Int.cast_natCast], theta_periodic_integer_shift]
  · beta_reduce
    rw [smul_add, show (M : ℂ) • (τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) = τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m) by
      rw [map_smul_gaussian_theta_transformations, Int.cast_natCast, mulVec_smul], theta_quasi_periodic_tau_shift hτ, sq,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring

private lemma theta_ratio_polynomial_representation {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (b : derivation_rank_kernel_structure g M)
    {F : (Fin g → ℂ) → ℂ} (hF : F ∈ dual_submodule_dual_submodule_span (M ^ 2) (M ^ 2) τ) :
    ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ, ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) b ≠ 0 →
      F z = theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) b ^ 2 * eval (fun a =>
        theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) a / theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) b) P := by
  have h_linear_map : ∀ f ∈ Submodule.span ℂ
      (Set.range fun c : derivation_rank_kernel_structure g M => fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) c),
      ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ, ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) b ≠ 0 →
        f z = theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) b * eval (fun a =>
          theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) a / theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) b) P := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨X a, fun z hz => by simp [mul_div_cancel₀ _ hz]⟩
    | zero => exact ⟨0, fun z _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
    | smul s x _ hx =>
      obtain ⟨P, hP⟩ := hx
      exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, hf, hh, rfl⟩ := hx
    obtain ⟨P, hP⟩ := h_linear_map f (f_in_span_of_theta_functions hτ hf)
    obtain ⟨Q, hQ⟩ := h_linear_map h (f_in_span_of_theta_functions hτ hh)
    exact ⟨P * Q, fun z hz => by simp [hP z hz, hQ z hz]; ring⟩
  | zero => exact ⟨0, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
  | smul s x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩

private lemma fderiv_division_rule {c d : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c w) (hd : DifferentiableAt ℂ d w) (hw : d w ≠ 0) (e : Fin g → ℂ) :
    fderiv ℂ (fun x => c x / d x) w e =
      (d w * fderiv ℂ c w e - c w * fderiv ℂ d w e) / d w ^ 2 := by
  have hinv := (hasDerivAt_inv hw).comp_hasFDerivAt w hd.hasFDerivAt
  have key : HasFDerivAt (fun x => c x / d x)
      (c w • ((-(d w ^ 2)⁻¹) • fderiv ℂ d w) + (d w)⁻¹ • fderiv ℂ c w) w := by
    refine (hc.hasFDerivAt.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  rw [key.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem derivative_ratios_are_polynomial_gaussian_theta_transformations_2 : derivative_ratios_are_polynomial_gaussian_theta_transformations_3 := by
  intro g
  obtain ⟨N₀, hN₀⟩ := eventual_frame_membership_property_holds g
  refine ⟨max N₀ 1, by omega, fun M hM hdvd τ hτ b c k => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := NeZero.ne _
  have hle : N₀ ≤ M ^ 2 := by
    have h1 := Nat.le_of_dvd hM hdvd
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
    omega
  obtain ⟨P, hP⟩ := theta_ratio_polynomial_representation hτ b
    (hN₀ (M ^ 2) (M ^ 2) hle hle τ hτ _ (theta_functional_equation_gaussian_theta_transformations_2 hτ k b c))
  refine ⟨P, fun w hw => ?_⟩
  have hw' : (M : ℂ) • ((M : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ combined_geometry_hyp, one_smul]
  have h := hP ((M : ℂ)⁻¹ • w) (by rwa [hw'])
  simp only [hw'] at h
  rw [fderiv_division_rule ((theta_differentiable_gaussian_theta_transformations_2 hτ c) w)
    ((theta_differentiable_gaussian_theta_transformations_2 hτ b) w) hw]
  have hW : theta_series_with_shift_gaussian_theta_transformations_3 M τ w b * fderiv ℂ (fun x => theta_series_with_shift_gaussian_theta_transformations_3 M τ x c) w (Pi.single k 1) -
      theta_series_with_shift_gaussian_theta_transformations_3 M τ w c * fderiv ℂ (fun x => theta_series_with_shift_gaussian_theta_transformations_3 M τ x b) w (Pi.single k 1) =
        wronskian_like_expression_gaussian_theta_transformations M τ k b c w := rfl
  rw [hW, h]
  field_simp

end bounded_height_framework_2.gaussian_theta_transformations
