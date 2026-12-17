import Proofs.dual_number_product_coeff

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
namespace aeval_perturbation_formulas
open MvPolynomial TrivSqZeroExt

theorem aeval_split_sum_product {ι A : Type} [CommRing A] [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ) :
    aeval (vandermonde_main_results.global_map y v) f = inl (aeval y f) + inr (edge_point y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [edge_point]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [edge_point, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : edge_point y v (f * X i) = edge_point y v f * y i + v i * aeval y f := by
      have hx : ∀ x, v x * aeval y (pderiv x (f * X i)) =
          v x * aeval y (pderiv x f) * y i + if x = i then v i * aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : x = i
        · subst h
          simp
          try ring
        · simp [Ne.symm h, h]
          try ring
      unfold edge_point
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_mul]
      simp
    rw [map_mul, hf, aeval_X]
    ext <;> simp [hs, vandermonde_main_results.global_map] <;> ring

theorem prod_perturbation_formula {ι R : Type} [CommRing R] [DecidableEq ι] (e : R)
    (he : e * e = 0) (p q : ι → R)
    (s : Finset ι) : ∏ a ∈ s, (p a + e * q a) = ∏ a ∈ s, p a + e * ∑ b ∈ s,
        q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
        Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a = p c *
        (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb), Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

theorem commutation_of_operations_on_pair {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) :
    vandermonde_main_results.fst_divisor_height (vandermonde_main_results.global_map z β) = vandermonde_main_results.global_map (vandermonde_main_results.fst_divisor_height z) (vandermonde_main_results.dual_product_coeff z β) := by
  set e : Polynomial (DualNumber A) := Polynomial.C (inr 1) with e_def
  have he : e * e = 0 := by rw [e_def, ← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map
      (inlHom A A) = ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod, Polynomial.map_sum, Finset.sum_neg_distrib]
  have key : ∏ a, (Polynomial.X - Polynomial.C (vandermonde_main_results.global_map z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) + e *
        (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z a))).map
          (inlHom A A) := by
    rw [h1, h2, ← prod_perturbation_formula e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : vandermonde_main_results.global_map z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, e_def, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (vandermonde_main_results.global_map z β a))).coeff i = inl (vandermonde_main_results.fst_divisor_height z i) + inr
      (vandermonde_main_results.dual_product_coeff z β i)
  rw [key, Polynomial.coeff_add, e_def, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_map]
  ext <;> simp [vandermonde_main_results.fst_divisor_height, vandermonde_main_results.dual_product_coeff]

end aeval_perturbation_formulas

theorem restatement_of_main_property : vandermonde_main_results.aeval_perturbation_formulas := fun _ _ =>
  ⟨fun _ _ y v f => aeval_perturbation_formulas.aeval_split_sum_product y v f, fun _ z β => aeval_perturbation_formulas.commutation_of_operations_on_pair z β⟩

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
