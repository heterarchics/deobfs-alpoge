import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def eval_poly_over_mv_poly (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem eval_poly_over_mv_poly_eq_alt (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_over_mv_poly ξ t S = eval_mv_poly_at_transcendence_basis ξ t S := rfl

theorem eval_poly_over_mv_poly_on_C (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    eval_mv_poly_at_transcendence_basis ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def eval_complex_poly_over_mv_poly (p : complex_vector_main_multivariable_approximation n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem complex_eval_eq_map_then_eval (p : complex_vector_main_multivariable_approximation n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_complex_poly_over_mv_poly p S = ring_hom_from_pq (map_polynomial_to_complex S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [ring_hom_from_pq, map_polynomial_to_complex, Polynomial.eval₂_map, hcomp]
  rfl

theorem complex_eval_on_C_eq_eval_map (p : complex_vector_main_multivariable_approximation n × ℂ) (h : MvPolynomial (Fin n) k) :
    eval_complex_poly_over_mv_poly p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [eval_complex_poly_over_mv_poly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}

theorem complex_analytic_data_condition.vanishing_preserved_at_complex_points (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : eval_poly_over_mv_poly ξ t S = 0) {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.cone_set) : eval_complex_poly_over_mv_poly p S = 0 := by
  obtain ⟨P, hP, -, existence_of_differentiable_determinant_function⟩ := morphism_evaluation_at_points.2.1
  obtain ⟨Q, rfl⟩ := (existence_of_differentiable_determinant_function S).1 hS
  have hPp : eval_complex_poly_over_mv_poly p P = 0 := by
    rw [complex_eval_eq_map_then_eval, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem complex_analytic_data_condition.equal_evals_imply_equal_complex_evals (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : eval_poly_over_mv_poly ξ t S = eval_poly_over_mv_poly ξ t S') {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.cone_set) : eval_complex_poly_over_mv_poly p S = eval_complex_poly_over_mv_poly p S' := by
  have hdiff := morphism_evaluation_at_points.vanishing_preserved_at_complex_points (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem complex_analytic_data_condition.complex_eval_of_constant_delta (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (p : complex_vector_main_multivariable_approximation n × ℂ) :
    eval_complex_poly_over_mv_poly p (Polynomial.C Δ) = eval p.1 Z.abbrev_polynomial_in_X := by
  rw [morphism_evaluation_at_points.1]
  exact complex_eval_on_C_eq_eval_map p Δ

end bounded_height_framework.main_multivariable_approximation
