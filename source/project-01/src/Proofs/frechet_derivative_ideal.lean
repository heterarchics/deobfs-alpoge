import Mathlib
import Proofs.gamma_transform_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.frechet_derivative_ideal_properties

open MvPolynomial

noncomputable section

theorem evaluation_at_basis_element {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    abc_analytic_foundation.I.shift_deriv ξ (X k) = abc_analytic_foundation.I.to_mv_polynomial_single_var (ξ k) k := by
  simp [abc_analytic_foundation.I.shift_deriv, mkDerivation_X]

theorem evaluation_of_shifted_argument {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    abc_analytic_foundation.I.shift_deriv ξ (abc_analytic_foundation.I.to_mv_polynomial_single_var p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * abc_analytic_foundation.I.to_mv_polynomial_single_var (ξ k) k := by
  simp only [abc_analytic_foundation.I.to_mv_polynomial_single_var, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, evaluation_at_basis_element, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem evaluation_map_additivity {σ : Type} (ξ index_map_x : σ → Fin 3 → ℚ) :
    abc_analytic_foundation.I.shift_deriv (ξ + index_map_x) = abc_analytic_foundation.I.shift_deriv ξ + abc_analytic_foundation.I.shift_deriv index_map_x := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, evaluation_at_basis_element, abc_analytic_foundation.I.to_mv_polynomial_single_var, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem evaluation_map_scalar_compatibility {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    abc_analytic_foundation.I.shift_deriv (q • ξ) = (q : ℂ) • abc_analytic_foundation.I.shift_deriv ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, evaluation_at_basis_element, abc_analytic_foundation.I.to_mv_polynomial_single_var, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem evaluation_map_zero {σ : Type} : abc_analytic_foundation.I.shift_deriv (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [evaluation_at_basis_element, abc_analytic_foundation.I.to_mv_polynomial_single_var]

theorem zero_in_ideal {n : ℕ} (α0 : abc_analytic_foundation.analytic_data_structure n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0 :=
  fun u _ => by simp

theorem ideal_closed_under_addition_frechet_derivative_ideal_properties {n : ℕ} {α0 : abc_analytic_foundation.analytic_data_structure n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0) (h' : Q' ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0) : Q + Q' ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem ideal_sub_closed {n : ℕ} {α0 : abc_analytic_foundation.analytic_data_structure n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0) (h' : Q' ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0) : Q - Q' ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem ideal_smul_closed {n : ℕ} {α0 : abc_analytic_foundation.analytic_data_structure n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0) : c • Q ∈ abc_analytic_foundation.I.ideal_of_variety α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end abc_analytic_foundation.I.frechet_derivative_ideal_properties

namespace abc_analytic_foundation.I

open MvPolynomial

theorem ideal_is_proper_or_trivial : abc_analytic_foundation.I.bracket_homomorphism_property := by
  intro σ ξ index_map_x
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [frechet_derivative_ideal_properties.evaluation_at_basis_element]
  simp only [frechet_derivative_ideal_properties.evaluation_of_shifted_argument]
  simp only [abc_analytic_foundation.I.pointwise_cross_product_derivation_bracket_main_results, abc_analytic_foundation.I.single_element, abc_analytic_foundation.I.to_mv_polynomial_single_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem ideal_property : abc_analytic_foundation.I.subalgebra_closure_property := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [frechet_derivative_ideal_properties.evaluation_map_zero]
    exact frechet_derivative_ideal_properties.zero_in_ideal α0 S0
  · intro ξ hξ index_map_x neg_varpi_le_xi Q hQ
    rw [frechet_derivative_ideal_properties.evaluation_map_additivity, Derivation.add_apply]
    exact frechet_derivative_ideal_properties.ideal_closed_under_addition_frechet_derivative_ideal_properties (hξ Q hQ) (neg_varpi_le_xi Q hQ)
  · intro q ξ hξ Q hQ
    rw [frechet_derivative_ideal_properties.evaluation_map_scalar_compatibility, Derivation.smul_apply]
    exact frechet_derivative_ideal_properties.ideal_smul_closed _ (hξ Q hQ)
  · intro ξ hξ index_map_x neg_varpi_le_xi Q hQ
    rw [abc_analytic_foundation.I.ideal_is_proper_or_trivial, Derivation.commutator_apply]
    exact frechet_derivative_ideal_properties.ideal_sub_closed (hξ _ (neg_varpi_le_xi Q hQ)) (neg_varpi_le_xi _ (hξ Q hQ))

end abc_analytic_foundation.I
