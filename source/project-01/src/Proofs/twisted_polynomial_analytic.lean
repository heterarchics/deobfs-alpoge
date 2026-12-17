module
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem eval2_hom_decomposition {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (derivation_rank_kernel_structure g M) L →+* ℂ => φ P) h).symm

private theorem analytic_on_univ_of_eval_map (hAn : extended_ideal_properties) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    AnalyticOnNhd ℂ (twisted_polynomial_eval s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : twisted_polynomial_eval s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [twisted_polynomial_eval]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : twisted_polynomial_eval s τ σ ε (p + q) =
        fun z => twisted_polynomial_eval s τ σ ε p z + twisted_polynomial_eval s τ σ ε q z := by
      funext z; simp [twisted_polynomial_eval]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : twisted_polynomial_eval s τ σ ε (p * X c) =
        fun z => twisted_polynomial_eval s τ σ ε p z * (ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) := by
      funext z; simp [twisted_polynomial_eval]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem eval_map_respects_kernel {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M}
    {ε : derivation_rank_kernel_structure g M → ℂ} (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε P z = twisted_polynomial_eval s τ σ ε Q z := by
  have hmem : P - Q ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε := by
    rw [← existence_of_differentiable_determinant_function, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [eval2_hom_decomposition, eval2_hom_decomposition, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem custom_eval_nonzero_ae (hAn : extended_ideal_properties) (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M}
    {ε : derivation_rank_kernel_structure g M → ℂ} (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, twisted_polynomial_eval s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, twisted_polynomial_eval s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) Q = 0
      funext z
      rw [← eval2_hom_decomposition]
      exact hcon z
    rw [← existence_of_differentiable_determinant_function, RingHom.mem_ker] at hmem
    exact hmem
  have h_ideal_membership_6 := h_zero_monomial g _ (analytic_on_univ_of_eval_map hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using h_ideal_membership_6)

private theorem eval_map_of_one_is_one_ae (hAn : extended_ideal_properties) (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) :
    ∀ᵐ z, twisted_rational_eval s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [custom_eval_nonzero_ae hAn h_zero_monomial hτ existence_of_differentiable_determinant_function hQ] with z hz
  rw [twisted_rational_eval, dite_eq_left_of_eq_true (eq_true hex),
    eval_map_respects_kernel existence_of_differentiable_determinant_function hPQ' z, div_self hz]

theorem main_implication_conjecture_gaussian_theta_transformations_2 : main_implication_conjecture_gaussian_theta_transformations_3 := by
  intro hAn h_zero_monomial g M hM hRI hAlg τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hcone s τ' σ ε hτ' hε existence_of_differentiable_determinant_function k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := eval_map_of_one_is_one_ae hAn h_zero_monomial ρ s hτ' σ ε existence_of_differentiable_determinant_function
  obtain ⟨e, he, kernel_nonzero, hsum⟩ := hRI τ hτ L i y hy h_ih_result_6 F ρ hcone s τ' σ ε hτ' hε existence_of_differentiable_determinant_function 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz h_relation_section; simp [Fin.sum_univ_two, hz, h_relation_section])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have h_coeff_eq_13 : e 1 = 0 := by simpa [h0] using hsum
    exact kernel_nonzero (funext (Fin.forall_fin_two.2 ⟨h0, h_coeff_eq_13⟩))
  have nat_degree_le_k : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [nat_degree_le_k, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy h_ih_result_6 hζ F ρ hcone k halg

end bounded_height_framework_2.gaussian_theta_transformations
