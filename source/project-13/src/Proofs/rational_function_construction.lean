import Proofs.witt_vector_filtration_4
import Proofs.elimination_polynomial

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V
open bounded_height_framework.V.number_field_p_adic_transfer (specialize)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.finsupp_degree_bounds (height_variable_polynomial_height_bounds_3 height_sub_bound_finsupp_degree_bounds)
open bounded_height_framework.V.algebraic_independence_bounding.size_parameter_class.companion_matrix_and_content_bounds (grade_additivity_sum valuation_mul_mem height_le_mono)
open bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.coefficient_sum_height_bounds (height_rename_preserves)
open bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat (specialize_rename_commutes)
open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.polynomial_specialization_ball (degree_one_is_any)

variable {γ α β κ : Type}

def rational_function_construction_witt_vector_valuation_filtration_3 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem specialize_commutes_with_construction {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i) =
      extended_polynomial_system (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have bound_add_diophantine_approximation_bounds_7 : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have house_one_le_one_house_function_and_theta_polynomials : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [rational_function_construction_witt_vector_valuation_filtration_3, extended_polynomial_system, hsub, bound_add_diophantine_approximation_bounds_7, hmul, house_one_le_one_house_function_and_theta_polynomials, hX, specialize_rename_commutes]
  · simp only [rational_function_construction_witt_vector_valuation_filtration_3, extended_polynomial_system, hsub, hmul, hX, specialize_rename_commutes]
  · simp only [rational_function_construction_witt_vector_valuation_filtration_3, extended_polynomial_system, specialize_rename_commutes]

theorem construction_degree_bound_witt_vector_valuation_filtration_3 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : main_estimates_and_descent g den) (hnum : ∀ l, main_estimates_and_descent g (num l))
    (hρ : ∀ i, main_estimates_and_descent g (ρ i)) (i : Option (β ⊕ κ)) :
        main_estimates_and_descent (2 * g + 4) (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i) := by
  rcases i with _ | l | i
  · simp only [rational_function_construction_witt_vector_valuation_filtration_3]
    have h1 := valuation_mul_mem (height_variable_polynomial_height_bounds_3 (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (height_rename_preserves (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := grade_additivity_sum (height_le_mono (Nat.zero_le (1 + g)) degree_one_is_any) h1
    exact height_le_mono (by omega) (height_sub_bound_finsupp_degree_bounds
        (height_le_mono (by omega : 1 ≤ 1 + g + 1) (height_variable_polynomial_height_bounds_3 _)) h2)
  · simp only [rational_function_construction_witt_vector_valuation_filtration_3]
    exact height_le_mono (by omega) (height_sub_bound_finsupp_degree_bounds (valuation_mul_mem (height_rename_preserves _ hden) (height_variable_polynomial_height_bounds_3 _))
      (height_le_mono (by omega) (height_rename_preserves _ (hnum l))))
  · simp only [rational_function_construction_witt_vector_valuation_filtration_3]
    exact height_le_mono (by omega) (height_rename_preserves _ (hρ i))

theorem construction_vanishes_under_conditions {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (extended_polynomial_system den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [extended_polynomial_system, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [extended_polynomial_system, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [extended_polynomial_system, hr, hρ]

end bounded_height_framework.witt_vector_valuation_filtration
