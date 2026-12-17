import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def eval_chart_hom (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem eval_poly_over_mv_poly_eq_alt (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_chart_hom ξ t S = eval_poly_at_point_lift_preservation_main_theorems ξ t S := rfl

theorem eval_poly_over_mv_poly_on_C (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def algHom_from_sequence (p : lifting_data_valuation_ring_axioms n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem complex_eval_eq_map_then_eval (p : lifting_data_valuation_ring_axioms n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    algHom_from_sequence p S = ring_hom_from_pq (map_polynomial_to_complex S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [ring_hom_from_pq, map_polynomial_to_complex, Polynomial.eval₂_map, hcomp]
  rfl

theorem complex_eval_on_C_eq_eval_map (p : lifting_data_valuation_ring_axioms n × ℂ) (h : MvPolynomial (Fin n) k) :
    algHom_from_sequence p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [algHom_from_sequence, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : abelian_data n}

theorem complex_analytic_data_condition.evaluation_vanishing_on_zero_set (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z)
    {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : eval_chart_hom ξ t S = 0) {p : lifting_data_valuation_ring_axioms n × ℂ} (hp : p ∈ Z.adjoin_element_of_sequence) : algHom_from_sequence p S = 0 := by
  obtain ⟨P, hP, -, existence_of_differentiable_determinant_function⟩ := morphism_evaluation_at_points.2.1
  obtain ⟨Q, rfl⟩ := (existence_of_differentiable_determinant_function S).1 hS
  have hPp : algHom_from_sequence p P = 0 := by
    rw [complex_eval_eq_map_then_eval, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem complex_analytic_data_condition.evaluation_well_defined_on_equivalence_main_multivariable_approximation (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : eval_chart_hom ξ t S = eval_chart_hom ξ t S') {p : lifting_data_valuation_ring_axioms n × ℂ}
    (hp : p ∈ Z.adjoin_element_of_sequence) : algHom_from_sequence p S = algHom_from_sequence p S' := by
  have hdiff := morphism_evaluation_at_points.evaluation_vanishing_on_zero_set (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem complex_analytic_data_condition.complex_eval_of_constant_delta (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (p : lifting_data_valuation_ring_axioms n × ℂ) :
    algHom_from_sequence p (Polynomial.C Δ) = eval p.1 Z.affine_ratio_map := by
  rw [morphism_evaluation_at_points.1]
  exact complex_eval_on_C_eq_eval_map p Δ

end bounded_height_framework.main_multivariable_approximation
