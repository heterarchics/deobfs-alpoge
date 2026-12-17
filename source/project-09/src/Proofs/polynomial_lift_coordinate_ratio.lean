import Proofs.polynomial_evaluation_homomorphism
import Proofs.algebraic_valuation_bound

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.frame_polynomial_evaluation

open bounded_height_framework.main_multivariable_approximation

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n : ℕ}
  {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {ι : Type}
  {s : ι → K} {S : ι → Polynomial (MvPolynomial (Fin n) k)}

def coordinate_ratio (Δ : MvPolynomial (Fin n) k) (S : ι → Polynomial (MvPolynomial (Fin n) k)) (p :
    complex_vector_main_multivariable_approximation n × ℂ) :
    ι → ℂ :=
  fun i => eval_complex_poly_over_mv_poly p (S i) / eval_complex_poly_over_mv_poly p (Polynomial.C Δ)

theorem polynomial_lift_with_degree (hS : ∀ i, eval_mv_poly_at_transcendence_basis ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)), eval_mv_poly_at_transcendence_basis ξ t P = aeval ξ Δ ^ d * aeval s G ∧
      ∀ p : complex_vector_main_multivariable_approximation n × ℂ, eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ≠ 0 →
        eval_complex_poly_over_mv_poly p P = eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ^ d * aeval (coordinate_ratio Δ S p) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, fun p _ => ?_⟩
    · simp [eval_mv_poly_at_transcendence_basis]
    · simp [eval_complex_poly_over_mv_poly]
  | add G H hG hH =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    obtain ⟨e, Q, hQ, hQ'⟩ := hH
    refine ⟨d + e, Polynomial.C Δ ^ e * P + Polynomial.C Δ ^ d * Q, ?_, fun p hp => ?_⟩
    · rw [← eval_poly_over_mv_poly_eq_alt] at hP hQ ⊢
      simp only [map_add, map_mul, map_pow, hP, hQ, eval_poly_over_mv_poly_eq_alt, eval_poly_over_mv_poly_on_C]
      ring
    · simp only [map_add, map_mul, map_pow, hP' p hp, hQ' p hp]
      ring
  | mul_X G i hG =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    refine ⟨d + 1, P * S i, ?_, fun p hp => ?_⟩
    · rw [← eval_poly_over_mv_poly_eq_alt] at hP ⊢
      rw [map_mul, hP, eval_poly_over_mv_poly_eq_alt, hS, map_mul, aeval_X]
      ring
    · have h : eval_complex_poly_over_mv_poly p (S i) = eval_complex_poly_over_mv_poly p (Polynomial.C Δ) * coordinate_ratio Δ S p i := by
        simp only [coordinate_ratio, mul_div_cancel₀ _ hp]
      rw [map_mul, hP' p hp, map_mul, aeval_X, h]
      ring

theorem polynomial_lift_arbitrary_degree (hS : ∀ i, eval_mv_poly_at_transcendence_basis ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ d : ℕ, ∀ d' ≥ d, ∃ P : Polynomial (MvPolynomial (Fin n) k), eval_mv_poly_at_transcendence_basis ξ t P = aeval ξ Δ ^ d'
        * aeval s G ∧
      ∀ p : complex_vector_main_multivariable_approximation n × ℂ, eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ≠ 0 →
        eval_complex_poly_over_mv_poly p P = eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ^ d' * aeval (coordinate_ratio Δ S p) G := by
  obtain ⟨d, P, hP, hP'⟩ := polynomial_lift_with_degree hS G
  refine ⟨d, fun d' hd => ⟨Polynomial.C Δ ^ (d' - d) * P, ?_, fun p hp => ?_⟩⟩
  · rw [← eval_poly_over_mv_poly_eq_alt] at hP ⊢
    rw [map_mul, map_pow, hP, eval_poly_over_mv_poly_eq_alt, eval_poly_over_mv_poly_on_C, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hd]
  · rw [map_mul, map_pow, hP' p hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

theorem delta_nonvanishing_on_zariski {Z : implicit_function_data_main_multivariable_approximation n} (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈
    Z.cone_set) :
    eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ≠ 0 := by
  rw [morphism_evaluation_at_points.complex_eval_of_constant_delta]
  exact hp.2

theorem vanishing_transfer_frame_polynomial_evaluation {Z : implicit_function_data_main_multivariable_approximation n} (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z)
    (hS : ∀ i, eval_mv_poly_at_transcendence_basis ξ t (S i) = aeval ξ Δ * s i) {G : MvPolynomial ι k} (hG : aeval s G = 0)
    {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.cone_set) : aeval (coordinate_ratio Δ S p) G = 0 := by
  obtain ⟨d, P, hP, hP'⟩ := polynomial_lift_with_degree hS G
  have h0 := morphism_evaluation_at_points.vanishing_preserved_at_complex_points (S := P) (by rw [eval_poly_over_mv_poly_eq_alt, hP, hG, mul_zero]) hp
  rw [hP' p (delta_nonvanishing_on_zariski morphism_evaluation_at_points hp)] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (delta_nonvanishing_on_zariski morphism_evaluation_at_points hp))

theorem scaled_norm_squared {κ : Type} [Fintype κ] (c : ℂ) (v : κ → ℂ) : squared_norm_sum_main_multivariable_approximation (fun j => c * v j) = ‖c‖ ^
    2 * squared_norm_sum_main_multivariable_approximation v := by
  simp [squared_norm_sum_main_multivariable_approximation, mul_pow, Finset.mul_sum]

theorem inverse_bounded {Z : implicit_function_data_main_multivariable_approximation n} (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (hB : bounded_ratio_of_polynomial_evaluations)
    (hS : ∀ i, eval_mv_poly_at_transcendence_basis ξ t (S i) = aeval ξ Δ * s i) {κ : Type} [Fintype κ] (F : MvPolynomial ι k)
    (G : κ → MvPolynomial ι k) (hd : valuation_dominance_condition_main_multivariable_approximation k (fun j => aeval s (G j)) (aeval s F)) :
    ∃ B : ℝ, ∀ p ∈ Z.cone_set, ‖aeval (coordinate_ratio Δ S p) F‖ ^ 2 ≤ B * squared_norm_sum_main_multivariable_approximation fun j => aeval (coordinate_ratio Δ S
        p) (G j) := by
  obtain ⟨d₀, hF⟩ := polynomial_lift_arbitrary_degree hS F
  choose d hG using fun j => polynomial_lift_arbitrary_degree hS (G j)
  obtain ⟨P, hP, hP'⟩ := hF (d₀ + ∑ j, d j) (Nat.le_add_right _ _)
  choose Q hQ hQ' using fun j => hG j (d₀ + ∑ j, d j)
    (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  have hdom : valuation_dominance_condition_main_multivariable_approximation k (fun j => eval_mv_poly_at_transcendence_basis ξ t (Q j)) (eval_mv_poly_at_transcendence_basis ξ t P) := by
    simp only [hP, hQ]
    exact hd.le_mul_left_mono _
  obtain ⟨B, hB'⟩ := hB k K κ n ξ t Δ Z P Q morphism_evaluation_at_points hdom
  refine ⟨B, fun p hp => ?_⟩
  have hΔ := delta_nonvanishing_on_zariski morphism_evaluation_at_points hp
  have h1 := hB' p hp
  simp only [← complex_eval_eq_map_then_eval, hP' p hΔ, hQ' _ p hΔ, scaled_norm_squared, norm_mul, mul_pow] at h1
  have hc : 0 < ‖eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ^ (d₀ + ∑ j, d j)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (pow_ne_zero _ hΔ)) 2
  nlinarith

end bounded_height_framework.main_multivariable_approximation.frame_polynomial_evaluation
