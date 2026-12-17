import Proofs.fast_growing_iterate_bounds
import Proofs.poly_specialize_rename
import Proofs.polynomial_grade_additivity
import Proofs.polynomial_coefficient_height

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat
open size_parameter_class.companion_matrix_and_content_bounds (grade_additivity_sum valuation_mul_mem height_le_mono)
open height_bound_implication_chain.coefficient_sum_height_bounds (height_rename_preserves height_bound_neg)

namespace finsupp_degree_bounds

abbrev finsupp_degree_eq (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (finsupp_degree_eq σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (finsupp_degree_eq σ κ) :=
    Fintype.ofFinite _

theorem finsupp_degree_eq_card_bound (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (finsupp_degree_eq σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : finsupp_degree_eq σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem monomial_algebraic_independence_bounding_3 {τ : Type} (s : τ →₀ ℕ) : main_estimates_and_descent s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem height_variable_polynomial_height_bounds_3 {τ : Type} (i : τ) : main_estimates_and_descent 1 (X i : MvPolynomial τ ℤ) := by
  have h := monomial_algebraic_independence_bounding_3 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem height_sub_bound_finsupp_degree_bounds {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact grade_additivity_sum hP (height_bound_neg hQ)

theorem elimination_polynomial_degree_bound {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : main_estimates_and_descent g den)
    (hnum : ∀ l, main_estimates_and_descent g (num l)) (ha : a ≤ g) (hE : E ≤ g) (h_nat_degree_bound : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : main_estimates_and_descent (2 * g + 4) (construct_specialized_polynomials den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [construct_specialized_polynomials]
    exact height_le_mono (by omega) (height_sub_bound_finsupp_degree_bounds (valuation_mul_mem (height_rename_preserves _ hden) (height_variable_polynomial_height_bounds_3 _))
      (height_le_mono (by omega) (height_rename_preserves _ (hnum l))))
  · cases b
    · simp only [construct_specialized_polynomials]
      exact height_le_mono (by omega) (height_sub_bound_finsupp_degree_bounds (height_le_mono (by omega : 1 ≤ 1 + g) (height_variable_polynomial_height_bounds_3 _))
        (valuation_mul_mem (height_variable_polynomial_height_bounds_3 _) (height_rename_preserves _ hden)))
    · simp only [construct_specialized_polynomials]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := monomial_algebraic_independence_bounding_3 ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact height_le_mono (by omega) (height_sub_bound_finsupp_degree_bounds
          (height_le_mono (by omega : 1 ≤ 2 * g + 3) (height_variable_polynomial_height_bounds_3 _))
        (height_le_mono (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [construct_specialized_polynomials]
    have h1 := valuation_mul_mem (height_variable_polynomial_height_bounds_3 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (height_rename_preserves (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial_algebraic_independence_bounding_3 (mon i)))
    have h2 := valuation_mul_mem (height_variable_polynomial_height_bounds_3 (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (height_variable_polynomial_height_bounds_3 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
    have h3 := grade_additivity_sum (height_le_mono (by have := h_nat_degree_bound i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (height_le_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact height_le_mono (by omega) (height_sub_bound_finsupp_degree_bounds
        (height_le_mono (by omega : 1 ≤ g + 1 + 1) (height_variable_polynomial_height_bounds_3 _)) h3)

section step_finite_decomposition
variable {G : ℕ → ℕ} {b i j x y : ℕ}

end step_finite_decomposition

end finsupp_degree_bounds

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
