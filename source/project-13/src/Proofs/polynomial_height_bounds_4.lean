import Proofs.poly_variable_generators

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

namespace polynomial_height_bounds_2_2

lemma mono (hB : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hB σ σ g g' P P).1 h hP

lemma height_of_variable_polynomial_height_bounds_4 (hB : polynomial_l1_norm_height) {σ : Type} (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i

lemma height_mul_bound_polynomial_height_bounds_4 (hB : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

lemma height_pderiv_bound (hB : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) (i : σ) : main_estimates_and_descent (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

lemma height_rename_bound (hB : polynomial_l1_norm_height) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) (f : σ → τ) : main_estimates_and_descent g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

lemma height_sum_bound_polynomial_height_bounds_4 (hB : polynomial_l1_norm_height) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

lemma linear_cubic_inequality (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end polynomial_height_bounds_2_2

open polynomial_height_bounds_2_2 in
theorem height_predicate_bundle : polynomial_height_bounds_2_2 := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := linear_cubic_inequality g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (height_rename_bound hB (hρ i) _)
  · simp only [pair_option_polynomial, Option.elim]
    refine mono hB ?_ (height_sum_bound_polynomial_height_bounds_4 hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      height_mul_bound_polynomial_height_bounds_4 hB (height_rename_bound hB (height_pderiv_bound hB (hρ i) _) _)
        (height_mul_bound_polynomial_height_bounds_4 hB (height_of_variable_polynomial_height_bounds_4 hB _) (height_of_variable_polynomial_height_bounds_4 hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
