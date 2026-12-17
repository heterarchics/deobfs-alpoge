import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

private lemma aeval_swap_eq_conjugate {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = dehomogenize_mvpoly G := by
  rw [dehomogenize_mvpoly, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma swap_swap_id {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have fiber_product_construction : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [fiber_product_construction, rename_id_apply]

private lemma homogenize_swap_homogeneous {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (dehomogenize_mvpoly G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aeval_swap_eq_conjugate G)

private lemma eval_homogenize_at_zero_height_bound_framework_4 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ exists_compatible_beta kernel_nonzero
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem reversal_degree_separability_holds : reversal_degree_separability := by
  intro K _ _ q G hG hsq height_zero_one_bound_2
  have hH := homogenize_swap_homogeneous hG
  have hc : (dehomogenize_mvpoly G).coeff q ≠ 0 := by
    rw [← eval_homogenize_at_zero_height_bound_framework_4, hH]
    rw [eval_two_var_poly, ← swap_swap_id G, eval_rename] at height_zero_one_bound_2
    convert height_zero_one_bound_2 using 3
    funext i
    fin_cases i <;> simp
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    simp [eval_two_var_poly] at height_zero_one_bound_2
  have hle : (dehomogenize_mvpoly G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree h_min_spec).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [dehomogenize_mvpoly] using h
  have total_coeff_degree : (dehomogenize_mvpoly G).natDegree = q := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨total_coeff_degree, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have rational_in_zmultiples_implies_zero : dehomogenize_mvpoly G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← total_coeff_degree, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0, Polynomial.natDegree_mul hp0 hp0]
  have H_product_rule : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      swap_swap_id]
  have hunit := (hsq _ ⟨_, H_product_rule⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [swap_swap_id] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map (aeval ![Polynomial.X, (1 : Polynomial K)])

end bounded_height_framework.height_bound_framework
