module
public import Proofs.witt_product_decomposition_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def mv_polynomial_two_to_univariate_eval (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem homogenize_of_homogeneous_is_identity {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mv_polynomial_two_to_univariate_eval R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem homogeneous_support_degree_sum_diophantine_approximation_bounds_3_2 {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem dehomogenize_coeff_diophantine_approximation_bounds_3 (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mv_polynomial_two_to_univariate_eval R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [mv_polynomial_two_to_univariate_eval, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem dehomogenize_homogeneous_coeff {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (mv_polynomial_two_to_univariate_eval R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (mv_polynomial_two_to_univariate_eval R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [homogenize_of_homogeneous_is_identity hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem dehomogenize_homogeneous_natDegree_le {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mv_polynomial_two_to_univariate_eval R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [dehomogenize_coeff_diophantine_approximation_bounds_3]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := homogeneous_support_degree_sum_diophantine_approximation_bounds_3_2 hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem dehomogenize_homogeneous_injective {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : mv_polynomial_two_to_univariate_eval R F = mv_polynomial_two_to_univariate_eval R G) : F = G := by
  rw [← homogenize_of_homogeneous_is_identity hF, ← homogenize_of_homogeneous_is_identity hG, h]

theorem dehomogenize_surjective_onto_homogeneous (g : Polynomial R) {n : ℕ} (hn : g.natDegree ≤ n) :
    ∃ G : MvPolynomial (Fin 2) R, G.IsHomogeneous n ∧ mv_polynomial_two_to_univariate_eval R G = g :=
  ⟨g.homogenize n, Polynomial.isHomogeneous_homogenize g, Polynomial.aeval_homogenize_X_one g hn⟩

theorem dehomogenize_eval_at_one_zero {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm kernel_nonzero
    have h := homogeneous_support_degree_sum_diophantine_approximation_bounds_3_2 hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply kernel_nonzero
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem dehomogenize_commutes_with_map {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    mv_polynomial_two_to_univariate_eval S (MvPolynomial.map φ F) = (mv_polynomial_two_to_univariate_eval R F).map φ := by
  have h : (mv_polynomial_two_to_univariate_eval S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (mv_polynomial_two_to_univariate_eval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mv_polynomial_two_to_univariate_eval]
    · intro i
      fin_cases i <;> simp [mv_polynomial_two_to_univariate_eval]
  exact RingHom.congr_fun h F

theorem dehomogenize_preserves_squarefree {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (mv_polynomial_two_to_univariate_eval K F) := by
  have hF' := homogenize_of_homogeneous_is_identity hF
  have rational_in_zmultiples_implies_zero : mv_polynomial_two_to_univariate_eval K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by simpa using hgh)
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by simpa using hgh)
  have total_coeff_degree : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := dehomogenize_homogeneous_natDegree_le hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) height_bound_with_discriminant_height_and_lattice_definitions,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have H_product_rule : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, H_product_rule⟩).map (mv_polynomial_two_to_univariate_eval K)
  rwa [show mv_polynomial_two_to_univariate_eval K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end bounded_height_framework.diophantine_approximation_bounds_2
