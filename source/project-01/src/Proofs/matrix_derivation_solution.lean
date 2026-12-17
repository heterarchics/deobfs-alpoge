import Mathlib
import Proofs.adic_height_inequality
import Proofs.sl3_derivation_taylor_series
import Proofs.fin_prefix_degree_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M

open MvPolynomial elliptic_torsion_conjecture.E elliptic_torsion_conjecture.G

noncomputable section

def iterated_matrix_recurrence_vanishing : Prop := ∀ (k : Fin 3) (j : ℕ), (iterated_matrix_recurrence j).map (V ℚ k) = 0

def derivation_compatibility_matrix_derivation_solution : Prop := ∀ b : mv_poly_fin5 ℚ,
  apply_derivation_to_power_series (D ℚ) (taylor_series_of_element b) = PowerSeries.derivative (R := mv_poly_fin5 ℚ) (taylor_series_of_element b) ∧
    PowerSeries.derivative (R := mv_poly_fin5 ℚ) (taylor_series_of_element b) = taylor_series_of_element (D ℚ b)

def matrix_wronskian_derivative_identity : Prop :=
  ∀ (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K] (exponent_phase : Derivation sum_lo_sq_times K K) (l l' : K)
    (n n' : Fin 3 → K), (three_row_matrix_from_sequence exponent_phase l n).det ≠ 0 →
    (three_row_matrix_from_sequence exponent_phase l n).det • modified_derivative_sequence exponent_phase l' (modified_derivative_sequence exponent_phase l' (modified_derivative_sequence exponent_phase l' n')) =
      (three_row_matrix_from_sequence exponent_phase l' n').mulVec ((three_row_matrix_from_sequence exponent_phase l n).adjugate.mulVec (modified_derivative_sequence exponent_phase l (modified_derivative_sequence exponent_phase l (modified_derivative_sequence exponent_phase l n)))) →
    (three_row_matrix_from_sequence exponent_phase l' n' * (three_row_matrix_from_sequence exponent_phase l n)⁻¹).map exponent_phase =
      exponent_phase l' • (matrix_from_element_and_half l' * (three_row_matrix_from_sequence exponent_phase l' n' * (three_row_matrix_from_sequence exponent_phase l n)⁻¹)) -
        exponent_phase l • ((three_row_matrix_from_sequence exponent_phase l' n' * (three_row_matrix_from_sequence exponent_phase l n)⁻¹) * matrix_from_element_and_half l)

def unique_solution_existence_for_derivation_system : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (second_deriv_exists_at ℤ) ≠ 0 → ∃! n : Fin 3 → K, derivation_evaluation_identity_matrix_derivation_solution d y n

def derivative_solution_membership_in_set : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (slash_automatic_continuation_factor : Type) [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]
    (η : Fin 10 → slash_automatic_continuation_factor) (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (i : Fin 10),
    1024 ≤ δ → full_solution_conditions x z δ ξ lam mu m → global_witt_condition z δ ξ m η → psi_alpha z lam m η ≠ 0 →
    i.val < z → integer_symplectic_pairing z η d i →
      (∀ n : Fin 3 → slash_automatic_continuation_factor, derivation_evaluation_identity_matrix_derivation_solution d (evaluate_lam_first_half lam η) n → ∀ k, n k ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1) ∧
        ∀ n' : Fin 3 → slash_automatic_continuation_factor, derivation_evaluation_identity_matrix_derivation_solution d (evaluate_lam_second_half lam η) n' → ∀ k, n' k ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1

def valuation_integral_closure_convergence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), good_basis_data y → good_basis_data q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ (slash_automatic_continuation_factor : Type) [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (η : Fin 10 → slash_automatic_continuation_factor) (d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor),
    global_witt_condition z δ ξ m η → aeval (evaluate_lam_first_half lam η) (poly_f ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → integer_symplectic_pairing z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (evaluate_lam_first_half lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → derivation_evaluation_identity_matrix_derivation_solution (d i) (evaluate_lam_first_half lam η) 0) →
      elliptic_torsion_conjecture.Core.skew_product_data y (δ ^ 14)

def transfer_structure_and_integral_closure : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), good_basis_data y → good_basis_data q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ (slash_automatic_continuation_factor : Type) [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (η : Fin 10 → slash_automatic_continuation_factor) (d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor),
    global_witt_condition z δ ξ m η → aeval (evaluate_lam_first_half lam η) (poly_f ℤ) = 0 ∧ aeval (evaluate_lam_second_half lam η) (poly_f ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → integer_symplectic_pairing z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (evaluate_lam_first_half lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → slash_automatic_continuation_factor,
    derivation_evaluation_identity_matrix_derivation_solution (d i) (evaluate_lam_first_half lam η) n → derivation_evaluation_identity_matrix_derivation_solution (d i) (evaluate_lam_second_half lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
    0 < nu (difference_of_lam_evaluations lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (weighted_mv_polynomial (delta_pow_28 δ) i')) / ((delta_pow_28 δ).factorial : slash_automatic_continuation_factor)) ≤
          (((delta_pow_28 δ : ℕ) : ℤ) : WithTop ℤ)

end

end elliptic_torsion_conjecture.M
