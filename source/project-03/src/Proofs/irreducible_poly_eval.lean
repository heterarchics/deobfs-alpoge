module
public import Proofs.irreducible_poly_conjecture
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

theorem eval_mvpoly_coeff_extraction {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (homogenize_polynomial_diophantine_approximation_bounds_3 d f)) = (f.coeff d : ℚ) := by
  rw [homogenize_map_to_Q, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi fiber_product_construction
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) fiber_product_construction
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']

theorem eval_at_zero_one_gives_constant_term (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (homogenize_polynomial_diophantine_approximation_bounds_3 d f)) = (f.coeff 0 : ℚ) := by
  rw [homogenize_map_to_Q, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    simp [zero_pow kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]

theorem eval_zero_when_variable_is_zero {i : Fin 2} {v : Fin 2 → ℚ} (boolean_component_weight : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [boolean_component_weight]

theorem irreducible_poly_constant_term_nonzero {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (modular_difference_expression_derivative : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have total_coeff_degree := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree rational_in_zmultiples_implies_zero, hd] at total_coeff_degree
  have h1 : d = 1 := by exact_mod_cast total_coeff_degree.symm
  omega

theorem irreducible_poly_conjecture_instance : irreducible_poly_conjecture := by
  intro d f hd modular_difference_expression_derivative hirr
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast irreducible_poly_constant_term_nonzero hd modular_difference_expression_derivative hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((homogenize_isHomogeneous hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (homogenize_polynomial_diophantine_approximation_bounds_3 d f) with hG
    have is_unit_preserved_under_ring_map : MvPolynomial.map (Int.castRingHom ℚ) (multivar_poly_from_degree_poly d f) = G * X 0 * X 1 := by
      simp [multivar_poly_from_degree_poly, hG]
    rw [is_unit_preserved_under_ring_map]
    have h_log_height_nonneg_4 : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have h_min_spec : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := eval_zero_when_variable_is_zero (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, eval_at_zero_one_gives_constant_term] at this
      exact hc0 this
    have wronskian_valuation_bounds_2 : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := eval_zero_when_variable_is_zero (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, eval_mvpoly_coeff_extraction hd.le] at this
        exact hlead this
      · have := eval_zero_when_variable_is_zero (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have growth_lower_bound_2 : Squarefree G := homogenize_squarefree hd hirr
    have h_sqrt_pos : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(h_log_height_nonneg_4.irreducible.isRelPrime_iff_not_dvd.mpr h_min_spec).symm, growth_lower_bound_2, h_log_height_nonneg_4.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr wronskian_valuation_bounds_2).symm, h_sqrt_pos, hX1.squarefree⟩
  · have h := homogenize_natDegree d f
    unfold continuity_law_structure at h ⊢
    unfold multivar_poly_from_degree_poly
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h

end bounded_height_framework.diophantine_approximation_bounds_2
