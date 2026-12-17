import Proofs.polynomial_evaluation_homomorphism

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation

namespace polynomial_formal_derivative

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def pderiv_polynomial (j : Fin n) (S : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  S.sum fun m a => Polynomial.monomial m (pderiv j a)

theorem pderiv_polynomial_add (j : Fin n) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    pderiv_polynomial j (S + T) = pderiv_polynomial j S + pderiv_polynomial j T :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by simp

theorem formal_derivative_monomial_polynomial_formal_derivative (j : Fin n) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    pderiv_polynomial j (Polynomial.monomial m a) = Polynomial.monomial m (pderiv j a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem eval_poly_additive (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    eval_mv_poly_at_transcendence_basis ξ t (S + T) = eval_mv_poly_at_transcendence_basis ξ t S + eval_mv_poly_at_transcendence_basis ξ t T := by
  simp [← eval_poly_over_mv_poly_eq_alt]

theorem eval_poly_monomial (ξ : Fin n → K) (t : K) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    eval_mv_poly_at_transcendence_basis ξ t (Polynomial.monomial m a) = aeval ξ a * t ^ m := by
  simp [eval_mv_poly_at_transcendence_basis]

theorem derivation_of_aeval_pderiv {ξ : Fin n → K} (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (a : MvPolynomial (Fin n) k) :
    D (aeval ξ a) = aeval ξ (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hD, pderiv_X, map_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

theorem derivation_eval_poly_chain_rule {ξ : Fin n → K} (t : K) (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (eval_mv_poly_at_transcendence_basis ξ t S) =
      eval_mv_poly_at_transcendence_basis ξ t (pderiv_polynomial j S) + eval_mv_poly_at_transcendence_basis ξ t (Polynomial.derivative S) * D t := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    simp only [eval_poly_additive, map_add, pderiv_polynomial_add, hS, hT]
    ring
  | monomial m a =>
    simp only [eval_poly_monomial, formal_derivative_monomial_polynomial_formal_derivative, Polynomial.derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, derivation_of_aeval_pderiv D hD, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

variable [Algebra k ℂ]

theorem complex_eval_poly_monomial (p : complex_vector_main_multivariable_approximation n × ℂ) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    eval_complex_poly_over_mv_poly p (Polynomial.monomial m a) = aeval p.1 a * p.2 ^ m := by
  simp [eval_complex_poly_over_mv_poly]

theorem complex_eval_poly_constant (p : complex_vector_main_multivariable_approximation n × ℂ) (a : MvPolynomial (Fin n) k) :
    eval_complex_poly_over_mv_poly p (Polynomial.C a) = aeval p.1 a := by
  simp [eval_complex_poly_over_mv_poly]

theorem aeval_has_fderiv (j : Fin n) (a : MvPolynomial (Fin n) k) (y : complex_vector_main_multivariable_approximation n) :
    ∃ L : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ, HasFDerivAt (fun z : complex_vector_main_multivariable_approximation n => aeval z a) L y ∧
      L (standard_basis_vector_main_multivariable_approximation j) = aeval y (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const (algebraMap k ℂ c) y, by simp⟩
  | add p q hp hq =>
    obtain ⟨L₁, h₁, e₁⟩ := hp
    obtain ⟨L₂, h₂, e₂⟩ := hq
    refine ⟨L₁ + L₂, ?_, by simp [e₁, e₂]⟩
    simp only [map_add]
    exact h₁.add h₂
  | mul_X p i hp =>
    obtain ⟨L, h, e⟩ := hp
    have hX : HasFDerivAt (fun z : complex_vector_main_multivariable_approximation n => z i)
        (ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ) y :=
      hasFDerivAt_apply i y
    refine ⟨aeval y p • ContinuousLinearMap.proj i + y i • L, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact h.mul hX
    · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij
        simp [standard_basis_vector_main_multivariable_approximation]
      · simp [standard_basis_vector_main_multivariable_approximation, hij]

theorem eval_poly_composed_has_fderiv (j : Fin n) {g : complex_vector_main_multivariable_approximation n → ℂ} {g' : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ} {y : complex_vector_main_multivariable_approximation n}
    (hg : HasFDerivAt g g' y) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ∃ L : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ, HasFDerivAt (fun z : complex_vector_main_multivariable_approximation n => eval_complex_poly_over_mv_poly (z, g z) S) L y ∧
      L (standard_basis_vector_main_multivariable_approximation j) = eval_complex_poly_over_mv_poly (y, g y) (pderiv_polynomial j S) +
        eval_complex_poly_over_mv_poly (y, g y) (Polynomial.derivative S) * g' (standard_basis_vector_main_multivariable_approximation j) := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    obtain ⟨L₁, h₁, e₁⟩ := hS
    obtain ⟨L₂, h₂, e₂⟩ := hT
    refine ⟨L₁ + L₂, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [add_apply, e₁, e₂, pderiv_polynomial_add, map_add]
      ring
  | monomial m a =>
    obtain ⟨L, h, e⟩ := aeval_has_fderiv j a y
    refine ⟨aeval y a • ((m • g y ^ (m - 1)) • g') + g y ^ m • L, ?_, ?_⟩
    · simp only [complex_eval_poly_monomial]
      exact h.mul (hg.pow m)
    · simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, e, formal_derivative_monomial_polynomial_formal_derivative,
        Polynomial.derivative_monomial, complex_eval_poly_monomial, map_mul, map_natCast]
      ring

end polynomial_formal_derivative

open polynomial_formal_derivative in
theorem derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_2 : derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3 := by
  intro k K _ _ _ _ n ξ t Δ Z D j s S S' morphism_evaluation_at_points hD hS hS' U τ hU y hy
  obtain ⟨hdisc, ⟨P, hP, ⟨a, b, hab⟩, hdvd⟩, -⟩ := id morphism_evaluation_at_points
  have hp : (y, τ y) ∈ Z.cone_set := hU.2.2 y hy
  have hτ : HasFDerivAt τ (fderiv ℂ τ y) y :=
    (hU.2.1.differentiableAt (hU.1.mem_nhds hy)).hasFDerivAt
  have eval_eq_aeval : ∀ z : complex_vector_main_multivariable_approximation n, eval z Z.abbrev_polynomial_in_X = aeval z Δ := fun z => by
    rw [hdisc, eval_map, aeval_def]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ U, eval_complex_poly_over_mv_poly (z, τ z) P = 0 := fun z hz => by
    rw [complex_eval_eq_map_then_eval, ← hP]
    exact (hU.2.2 z hz).1
  have hPK : eval_mv_poly_at_transcendence_basis ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_divisor_2 := derivation_eval_poly_chain_rule t D hD P
  rw [hPK, map_zero] at h_divisor_2
  have e₁ : D (aeval ξ Δ * s) = D (eval_mv_poly_at_transcendence_basis ξ t S) := by rw [hS]
  rw [Derivation.leibniz, derivation_eval_poly_chain_rule t D hD S, derivation_of_aeval_pderiv D hD, smul_eq_mul,
    smul_eq_mul] at e₁
  have key : eval_poly_over_mv_poly ξ t (Polynomial.C Δ * Polynomial.derivative P * S') =
      eval_poly_over_mv_poly ξ t (Polynomial.C Δ * Polynomial.derivative P * pderiv_polynomial j S -
        Polynomial.C Δ * Polynomial.derivative S * pderiv_polynomial j P -
        S * Polynomial.derivative P * Polynomial.C (pderiv j Δ)) := by
    simp only [map_mul, map_sub, eval_poly_over_mv_poly_eq_alt, eval_poly_over_mv_poly_on_C, hS', hS]
    linear_combination (aeval ξ Δ * eval_mv_poly_at_transcendence_basis ξ t (Polynomial.derivative P)) * e₁ -
      (aeval ξ Δ * eval_mv_poly_at_transcendence_basis ξ t (Polynomial.derivative S)) * h_divisor_2
  have existence_special_eigenvector := morphism_evaluation_at_points.equal_evals_imply_equal_complex_evals key hp
  simp only [map_mul, map_sub, complex_eval_poly_constant] at existence_special_eigenvector
  have h_aeval_ne_zero_6 : aeval y Δ ≠ 0 := by
    rw [← eval_eq_aeval]
    exact hp.2
  have term_actjxz : eval_complex_poly_over_mv_poly (y, τ y) (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have := congrArg (eval_complex_poly_over_mv_poly (k := k) (y, τ y)) hab
    simp only [map_add, map_mul, complex_eval_poly_constant, house_zero_eq_zero_house_function_and_theta_polynomials y hy, h0, mul_zero, add_zero] at this
    exact h_aeval_ne_zero_6 this.symm
  obtain ⟨direct_sum_preserves_structure, hLP, has_fderiv⟩ := eval_poly_composed_has_fderiv j hτ P
  have direct_sum_zero : direct_sum_preserves_structure = 0 := by
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z : complex_vector_main_multivariable_approximation n => eval_complex_poly_over_mv_poly (z, τ z) P) =ᶠ[nhds y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.1.mem_nhds hy) house_zero_eq_zero_house_function_and_theta_polynomials
    exact (hLP.congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2.symm).unique (hasFDerivAt_const 0 y)
  rw [direct_sum_zero, zero_apply] at has_fderiv
  obtain ⟨finite_rel_sublattice, h_finrank_le_s, h_fderiv_bound⟩ := eval_poly_composed_has_fderiv j hτ S
  obtain ⟨h_aeval_fderiv, h_fderiv, h_has_fderiv_2⟩ := aeval_has_fderiv j Δ y
  have h_sum_elim_eq : (fun z => ring_hom_from_pq (map_polynomial_to_complex S) (z, τ z) / eval z Z.abbrev_polynomial_in_X) =
      fun z => eval_complex_poly_over_mv_poly (z, τ z) S * (aeval z Δ)⁻¹ := by
    funext z
    rw [← complex_eval_eq_map_then_eval, eval_eq_aeval, div_eq_mul_inv]
  have hinv := (hasFDerivAt_inv h_aeval_ne_zero_6).comp y h_fderiv
  have hq : HasFDerivAt (fun z => eval_complex_poly_over_mv_poly (z, τ z) S * (aeval z Δ)⁻¹) _ y := h_finrank_le_s.mul hinv
  rw [h_sum_elim_eq, hq.fderiv, ← complex_eval_eq_map_then_eval, eval_eq_aeval]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, h_fderiv_bound, h_has_fderiv_2]
  have h₂ : eval_complex_poly_over_mv_poly (y, τ y) S' * aeval y Δ = (eval_complex_poly_over_mv_poly (y, τ y) (pderiv_polynomial j S) +
      eval_complex_poly_over_mv_poly (y, τ y) (Polynomial.derivative S) * fderiv ℂ τ y (standard_basis_vector_main_multivariable_approximation j)) * aeval y Δ -
      eval_complex_poly_over_mv_poly (y, τ y) S * aeval y (pderiv j Δ) := by
    apply mul_right_cancel₀ term_actjxz
    linear_combination existence_special_eigenvector + aeval y Δ * eval_complex_poly_over_mv_poly (y, τ y) (Polynomial.derivative S) * has_fderiv
  field_simp
  linear_combination -h₂

end bounded_height_framework.main_multivariable_approximation
