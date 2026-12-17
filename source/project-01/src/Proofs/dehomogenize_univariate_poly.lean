import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework_2.height_bound_framework
open MvPolynomial

namespace reversal_coefficient_formula

theorem to_univariate_in_x1 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    dehomogenize_mvpoly G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [dehomogenize_mvpoly, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem to_univariate_coeff_dehomogenize_mvpoly_fundamental {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (dehomogenize_mvpoly G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [to_univariate_in_x1, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem finsupp_decomposition_total_q {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem to_univariate_commutes_with_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    dehomogenize_mvpoly (map f G) = (dehomogenize_mvpoly G).map f := by
  rw [dehomogenize_mvpoly, dehomogenize_mvpoly, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom, hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end reversal_coefficient_formula

open reversal_coefficient_formula in
theorem reversal_coefficient_formula_holds : reversal_coefficient_formula := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => to_univariate_commutes_with_map f G⟩
  have total_coeff_degree : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [to_univariate_coeff_dehomogenize_mvpoly_fundamental]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [finsupp_decomposition_total_q m (total_coeff_degree m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := total_coeff_degree m hm
    simp [show m 1 ≠ i by omega]

end bounded_height_framework_2.height_bound_framework
