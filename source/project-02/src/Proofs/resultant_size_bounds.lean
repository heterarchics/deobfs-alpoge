module
public import Proofs.poly_div_mod_expansion
public import Proofs.bivariate_poly_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace subadditive_monotone_functional

section Level
variable {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem sylvester_size_bound (hp : ν.product_ball.size p ≤ G^[i] b) (hq : ν.product_ball.size q ≤ G^[i] b)
    (k l : Fin (m + n)) : ν.size (sylvester p q m n k l) ≤ G^[i + 1] b := by
  induction l using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    exact ν.size_ite_le_iterated_bound hG (ν.coeff_bound_via_house hG hq _) (ν.size_zero_le_iterated_bound hG)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    exact ν.size_ite_le_iterated_bound hG (ν.coeff_bound_via_house hG hp _) (ν.size_zero_le_iterated_bound hG)

private theorem poly_coefficient_size_bound {N j : ℕ} (f : R[X]_N) (hN : N ≤ G^[j] b)
    (hf : ∀ k, ν.size ((degreeLT.basis R N).repr f k) ≤ G^[j] b) : ν.product_ball.size (f : R[X]) ≤ G^[j + 1] b := by
  have total_coeff_degree : (f : R[X]).degree < N := mem_degreeLT.1 f.2
  refine ν.poly_size_bound_from_degree_and_coeffs hG ?_ fun k => ?_
  · exact (natDegree_le_of_degree_le total_coeff_degree.le).trans hN
  · by_cases hk : k < N
    · simpa using hf ⟨k, hk⟩
    · rw [coeff_eq_zero_of_degree_lt (total_coeff_degree.trans_le (by exact_mod_cast not_lt.1 hk))]
      exact ν.size_zero_le_iterated_bound hG

theorem resultant_size_bound_monomial_size_bound_group (hp : ν.product_ball.size p ≤ G^[i] b) (hq : ν.product_ball.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) : ν.size (resultant p q m n) ≤ G^[i + 5] b := by
  have h := ν.det_valuation_bound_product hG (hG.fin_card_le_iterated_growth (hG.c_plus_8_le_C hm hn)) (ν.sylvester_size_bound hG hp hq)
  exact hG.up h (by omega)

theorem resultant_bezout_coefficients_bound (hp : ν.product_ball.size p ≤ G^[i] b) (hq : ν.product_ball.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (pm_intertwining : p.natDegree ≤ m) (ext_implies_cohomological_dimension_growth_bound : q.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0) :
    ∃ u v : R[X], u.degree < n ∧ v.degree < m ∧ p * u + q * v = C (resultant p q m n) ∧
      ν.product_ball.size u ≤ G^[i + 9] b ∧ ν.product_ball.size v ≤ G^[i + 9] b := by
  have h1 : (1 : R[X]) ∈ degreeLT R (m + n) := by
    rw [mem_degreeLT]
    refine degree_one_le.trans_lt ?_
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w := adjSylvester (m := m) (n := n) p q ⟨1, h1⟩ with hw
  have heq : ((sylvesterMap p q pm_intertwining ext_implies_cohomological_dimension_growth_bound w)).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester p q pm_intertwining ext_implies_cohomological_dimension_growth_bound) ⟨1, h1⟩).1)
  have hsum : p * (w.2 : R[X]) + q * (w.1 : R[X]) = C (resultant p q m n) := by
    simpa [Algebra.smul_def] using heq
  have hcard : Nat.card (Fin (m + n)) ≤ G^[i + 4] b :=
    hG.fin_card_le_iterated_growth (hG.up (hG.c_plus_8_le_C hm hn) (by omega))
  have hrep : ∀ j, ν.size ((((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv).repr w j)
      ≤ G^[i + 6] b := by
    intro j
    rw [hw, adjSylvester, Matrix.repr_toLin]
    refine ν.mulVec_size_bound hG hcard (fun k l => ?_) (fun l => ?_) j
    · exact ν.bounded_adjugate_entry hG (hG.fin_card_le_iterated_growth (hG.c_plus_8_le_C hm hn)) (ν.sylvester_size_bound hG hp hq) k l
    · rw [degreeLT.basis_repr, coeff_one]
      exact ν.size_ite_le_iterated_bound hG (ν.lam_ge_1 hG) (ν.size_zero_le_iterated_bound hG)
  refine ⟨w.2, w.1, mem_degreeLT.1 w.2.2, mem_degreeLT.1 w.1.2, hsum, ?_, ?_⟩
  · refine hG.up (ν.poly_coefficient_size_bound hG w.2 (hG.up (j := i + 6) hn (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inr k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr] at this
  · refine hG.up (ν.poly_coefficient_size_bound hG w.1 (hG.up (j := i + 6) hm (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inl k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl] at this

theorem charpoly_size_bound {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.product_ball.size M.charpoly ≤ G^[i + 6] b := by
  have h_p_divides : ∀ k l, ν.product_ball.size (M.charmatrix k l) ≤ G^[i + 2] b := by
    intro k l
    rw [Matrix.charmatrix_apply]
    refine ν.product_ball.height_bound_sub hG ?_ (hG.up (ν.constant_poly_size_bound hG (hM k l)) (by omega))
    rw [Matrix.diagonal_apply]
    exact ν.product_ball.size_ite_le_iterated_bound hG (ν.indeterminate_size_bound hG) (ν.product_ball.size_zero_le_iterated_bound hG)
  exact hG.up (ν.product_ball.det_valuation_bound_product hG (hG.up hα (by omega)) h_p_divides) (by omega)

theorem bivariate_poly_size_bound_monomial_size_bound_group {E : R[X][Y]} (hn : n ≤ G^[i] b) (hE : ν.half_module.size E ≤ G^[i] b) :
    ν.product_ball.size (discriminant_resultant_linear_recurrence_and_polynomial_bounds n E) ≤ G^[i + 9] b := by
  have hd : ν.product_ball.product_ball.size (derivative E) ≤ G^[i + 4] b := ν.product_ball.derivative_size_bound hG hE
  have h := ν.product_ball.resultant_size_bound_monomial_size_bound_group hG (hG.up hE (by omega)) hd (hG.up hn (by omega))
    (hG.height_bound_sub (y := 1) (hG.up hn (by omega)))
  simpa [discriminant_resultant_linear_recurrence_and_polynomial_bounds] using h

theorem rational_coefficient_poly_size_bound [Algebra ℚ R] (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (hn : n ≤ G^[i] b)
    (hp : ν.product_ball.size p ≤ G^[i] b) : ν.product_ball.size (charpoly_modular_matrix n p) ≤ G^[i + 22] b := by
  have hc : ν.size (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) ≤ G^[i + 1] b := by
    have := hν (n + 1)
    push_cast at this
    exact this.trans (hG.iterate_succ_strict_growth hn)
  have gauss_valuation_on_polynomials : ν.product_ball.size (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p) ≤ G^[i + 5] b :=
    ν.product_ball.entropy_subadditive hG (hG.up (ν.constant_poly_size_bound hG hc) (by omega)) (ν.derivative_size_bound hG hp)
  have h_p_divides : ∀ k l : Fin n, ν.size (((p * X ^ (l : ℕ)) %ₘ
      (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p)).coeff k) ≤ G^[i + 14] b := by
    intro k l
    have hX : ν.product_ball.size ((X : R[X]) ^ (l : ℕ)) ≤ G^[i + 2] b :=
      ν.product_ball.two_pow_q_le_C hG (ν.indeterminate_size_bound hG) (hG.up (l.2.le.trans hn) (by omega))
    have hmul : ν.product_ball.size (p * X ^ (l : ℕ)) ≤ G^[i + 3] b :=
      ν.product_ball.entropy_subadditive hG (hG.up hp (by omega)) hX
    exact ν.coeff_bound_via_house hG (ν.valuation_bound_poly_mod_iterated hG (hG.up hmul (by omega)) gauss_valuation_on_polynomials) k
  have h := ν.charpoly_size_bound hG (hG.fin_card_le_iterated_growth (hG.up hn (by omega))) h_p_divides
  exact hG.up h (by omega)

end Level

private theorem iterated_construction_size_bound {R : Type} [CommRing R] [Algebra ℚ R] (ν : subadditive_monotone_functional R) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (r : ℕ) :
    ∀ (i b : ℕ) (p : R[X]), r ≤ G^[i] b → ν.product_ball.size p ≤ G^[i] b →
      ν.product_ball.size (iterated_composition r p) ≤ G^[26 * r + i + 1] b ∧
        ∀ a, ν.size (iterated_eval_sequence r p a) ≤ G^[26 * r + i + 1] b := by
  induction r with
  | zero =>
    intro i b p _ _
    refine ⟨?_, fun a => a.elim0⟩
    simpa [iterated_composition] using ν.indeterminate_size_bound hG (i := i) (b := b)
  | succ r ih =>
    intro i b p hr hp
    have hs := ν.rational_coefficient_poly_size_bound hG hν ((Nat.le_succ r).trans hr) hp
    obtain ⟨h₁, h₂⟩ := ih (i + 22) b (charpoly_modular_matrix r p) (hG.up ((Nat.le_succ r).trans hr) (by omega)) hs
    have h_pos_zero_two : 26 * r + (i + 22) + 1 ≤ 26 * (r + 1) + i + 1 - 4 := by omega
    have hp' : ν.product_ball.size p ≤ G^[26 * (r + 1) + i + 1 - 4] b := hG.up hp (by omega)
    have h₁' := hG.up h₁ h_pos_zero_two
    refine ⟨?_, fun a => ?_⟩
    · have := ν.comp_size_bound hG h₁' hp'
      simp only [iterated_composition]
      exact hG.up this (by omega)
    · refine Fin.cases ?_ (fun a => ?_) a
      · have := ν.polynomial_eval_norm_bound hG h₁' (ν.size_zero_le_iterated_bound hG)
        simp only [iterated_eval_sequence, Fin.cons_zero]
        exact hG.up this (by omega)
      · simp only [iterated_eval_sequence, Fin.cons_succ]
        exact hG.up (h₂ a) (by omega)

theorem iterated_construction_uniform_bound {R : Type} [CommRing R] [Algebra ℚ R] (ν : subadditive_monotone_functional R) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) {b r : ℕ} {p : R[X]} (hr : r ≤ b)
    (hp : ν.product_ball.size p ≤ b) :
    ν.product_ball.size (iterated_composition r p) ≤ iterated_99_composition G b ∧ ∀ a, ν.size (iterated_eval_sequence r p a) ≤ iterated_99_composition G b := by
  obtain ⟨h₁, h₂⟩ := iterated_construction_size_bound ν hG hν r 0 b p hr hp
  have hle : 26 * r + 0 + 1 ≤ G^[99] b :=
    hG.up (hG.iterate_succ_strict_growth (hG.entropy_subadditive (hG.iterate_bound_1000 (i := 0) (x := 26) (by norm_num)) (hG.weight_dominate 2 hr))) (by norm_num)
  exact ⟨h₁.trans (hG.iterate_le_bounded_iterate hle), fun a => (h₂ a).trans (hG.iterate_le_bounded_iterate hle)⟩

end subadditive_monotone_functional

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
