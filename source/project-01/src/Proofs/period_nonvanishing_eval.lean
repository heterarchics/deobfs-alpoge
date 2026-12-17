module
public import Proofs.kahler_wedge_period_integral
public import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem element_as_fraction_of_polynomials {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (k : intermediate_field_from_ratio hM ρ) :
    ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : intermediate_field_from_ratio hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  have hrange : Algebra.adjoin L (Set.range ρ) = ρ.range := by
    rw [← AlgHom.coe_range, Algebra.adjoin_eq]
  obtain ⟨r, hr, s, hs, hk⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle k.2)
  rw [hrange] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : ρ Q = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hk, hQ]
  · exact ⟨(P, Q), hQ, hk⟩

private theorem eval2_hom_eq_specialized_form {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P z =
      twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [twisted_polynomial_eval, Equiv.refl_apply, one_mul]
  rfl

private theorem continuous_polynomial_evaluation {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    Continuous (twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : derivation_rank_kernel_structure g M => (1 : ℂ) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (gaussian_integral_analysis.differentiability_of_complex_matrix_function hτ.2 c).continuous
  have h : twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem period_nonvanishing_injection_instance : period_nonvanishing_injection := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := element_as_fraction_of_polynomials hM ρ k
  obtain ⟨hQ, choose_spec_2⟩ := hex.choose_spec
  simp only [twisted_rational_eval, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) P z *
      twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (continuous_polynomial_evaluation i hτ P).mul (continuous_polynomial_evaluation i hτ Q)
  have hae : (fun z => twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) P z *
      twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have house_zero_eq_zero_house_function_and_theta_polynomials := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ extended_vanishing_ideal L i τ M := by
    rw [extended_vanishing_ideal, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, eval2_hom_eq_specialized_form,
      eval2_hom_eq_specialized_form]
    exact congrFun house_zero_eq_zero_house_function_and_theta_polynomials z
  rw [kernel_equals_evaluation_ideal] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [choose_spec_2, hP, zero_div]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations
