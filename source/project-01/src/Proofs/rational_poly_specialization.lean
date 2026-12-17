import Proofs.witt_vector_filtration_6
import Proofs.auxiliary_polynomial_specialization

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)
open bounded_height_framework_2.V.primcodable_structure.matrix_word_data.finsupp_degree_bounds (coeff_bound_variable_coefficient_bound_shift difference_increases_degree_bound)
open bounded_height_framework_2.V.primcodable_structure.size_bound_class.algebraic_sum_product_matrix (degree_add_height_degree_bounds_2 coeff_bound_mul_coefficient_bound_shift poly_degree_monotone_algebraic_independence_bounding)
open bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.auxiliary_singularity_bound (height_rename_height_degree_bounds_2)
open bounded_height_framework_2.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat (specialize_rename_commutes)
open bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure.polynomial_specialization_ball (one_has_property)

variable {γ α β κ : Type}

def rational_function_to_poly (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem specialize_commutes_rational_poly {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R) (i : Option (β ⊕ κ)) :
    specialize c (rational_function_to_poly den num ρ i) =
      extended_polynomial_system (specialize c den) (fun l => specialize c (num l)) (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have height_sum_bound_root_of_unity_height : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have house_one_le_one_house_function_and_theta_polynomials : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [rational_function_to_poly, extended_polynomial_system, hsub, height_sum_bound_root_of_unity_height, hmul, house_one_le_one_house_function_and_theta_polynomials, hX, specialize_rename_commutes]
  · simp only [rational_function_to_poly, extended_polynomial_system, hsub, hmul, hX, specialize_rename_commutes]
  · simp only [rational_function_to_poly, extended_polynomial_system, specialize_rename_commutes]

theorem degree_bound_rational_poly (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : bounded_height_number_field_conditions g den) (hnum : ∀ l, bounded_height_number_field_conditions g (num l))
    (hρ : ∀ i, bounded_height_number_field_conditions g (ρ i)) (i : Option (β ⊕ κ)) : bounded_height_number_field_conditions (2 * g + 4) (rational_function_to_poly den num ρ i) := by
  rcases i with _ | l | i
  · simp only [rational_function_to_poly]
    have h1 := coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (height_rename_height_degree_bounds_2 (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (Nat.zero_le (1 + g)) one_has_property) h1
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 ≤ 1 + g + 1) (coeff_bound_variable_coefficient_bound_shift _)) h2)
  · simp only [rational_function_to_poly]
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 _ hden) (coeff_bound_variable_coefficient_bound_shift _))
      (poly_degree_monotone_algebraic_independence_bounding (by omega) (height_rename_height_degree_bounds_2 _ (hnum l))))
  · simp only [rational_function_to_poly]
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) (height_rename_height_degree_bounds_2 _ (hρ i))

theorem vanishing_under_rational_conditions {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) = eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den) (i : Option (β ⊕ κ)) :
    eval x (extended_polynomial_system den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) = eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [extended_polynomial_system, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [extended_polynomial_system, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [extended_polynomial_system, hr, hρ]

end bounded_height_framework_2.witt_vector_valuation_filtration
