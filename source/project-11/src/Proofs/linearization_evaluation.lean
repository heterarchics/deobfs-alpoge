import Proofs.dual_number_product_coeff
import Proofs.successor_growth_iterate

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace lift_transfer_condition

theorem height_bound_monotonicity_resultant_height_bounds_2 (f_is_additive : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (f_is_additive σ σ g g' P P).1 h hP

def linearization_polynomial {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem linearization_degree_bound (f_is_additive : polynomial_l1_norm_height) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, main_estimates_and_descent g (x p)) :
    main_estimates_and_descent (g + 1 + card σ) (linearization_polynomial x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      main_estimates_and_descent (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_4, -⟩ :=
        f_is_additive (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := f_is_additive (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (h_aeval_eq_4 (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    f_is_additive (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem aeval_int_poly_ring_hom_commute {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem evaluation_map_commutes_with_hom {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    vandermonde_main_results.fst_divisor_height (f ∘ z) = f ∘ vandermonde_main_results.fst_divisor_height z := by
  funext i
  simp only [vandermonde_main_results.fst_divisor_height, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem aeval_sum_elim_decomposition {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem linearization_aeval_expansion {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ vandermonde_main_results.fst_divisor_height z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (linearization_polynomial x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [linearization_polynomial, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, aeval_int_poly_ring_hom_commute]

theorem lift_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.lift_one_step h₀) (by norm_num)

end lift_transfer_condition

open lift_transfer_condition in
theorem alias_linearization_module_main : vandermonde_main_results.lift_transfer_condition := by
  intro f_is_additive G G' hG maps g d σ _ x hd hx
  have hH : main_estimates_and_descent (2 * g + 1) (linearization_polynomial x) :=
    height_bound_monotonicity_resultant_height_bounds_2 f_is_additive (by omega) (linearization_degree_bound f_is_additive x hx)
  obtain ⟨R, hR, complex_sign_to_zmod2⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (linearization_polynomial x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, co_intertwining, -⟩ :=
      f_is_additive σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact height_bound_monotonicity_resultant_height_bounds_2 f_is_additive (lift_bound hG g) (co_intertwining R hR α)
  · have hy : (Sum.elim X (C ∘ vandermonde_main_results.fst_divisor_height z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      vandermonde_main_results.fst_divisor_height (C ∘ z) := by
      rw [evaluation_map_commutes_with_hom]; rfl
    have h := complex_sign_to_zmod2 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ vandermonde_main_results.fst_divisor_height z)) hy
    rw [aeval_sum_elim_decomposition] at h
    simp only [linearization_aeval_expansion] at h
    rw [← h, coeff_map]
    rfl

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
