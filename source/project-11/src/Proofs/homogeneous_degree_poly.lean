import Proofs.homogeneous_height_lift

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

private def nnreal_weighted_index (n : ℕ) (P : (analytic_growth_bounds F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem zero_poly_is_homogeneous_degree (n : ℕ) : nnreal_weighted_index n (0 : (analytic_growth_bounds F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem sum_of_homogeneous_degree_polys {n : ℕ} {P Q : (analytic_growth_bounds F)[X]} (hP : nnreal_weighted_index n P) (hQ : nnreal_weighted_index n Q) : nnreal_weighted_index n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem scalar_mul_homogeneous_degree_poly {n : ℕ} {P : (analytic_growth_bounds F)[X]} (c : analytic_growth_bounds F) (hc : c.IsHomogeneous 0) (hP : nnreal_weighted_index n P) :
    nnreal_weighted_index n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem wt_scaled_weight_shift {m n : ℕ} {P Q : (analytic_growth_bounds F)[X]} (hP : nnreal_weighted_index m P) (hQ : nnreal_weighted_index n Q) :
    nnreal_weighted_index (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem one_is_homogeneous_degree_zero : nnreal_weighted_index 0 (1 : (analytic_growth_bounds F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem power_of_homogeneous_degree_poly {n : ℕ} {P : (analytic_growth_bounds F)[X]} (hP : nnreal_weighted_index n P) (k : ℕ) : nnreal_weighted_index (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact one_is_homogeneous_degree_zero
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact wt_scaled_weight_shift ih hP

private theorem X_is_homogeneous_degree_one : nnreal_weighted_index 1 (Polynomial.X : (analytic_growth_bounds F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem linear_poly_homogeneous_degree_one (A c : analytic_growth_bounds F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    nnreal_weighted_index 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem degree_bound_linear_x0 (u : F) : nnreal_weighted_index 1
    (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  linear_poly_homogeneous_degree_one _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem degree_bound_linear_x1 (v : F) : nnreal_weighted_index 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C
    (MvPolynomial.C v) * Polynomial.X) :=
  linear_poly_homogeneous_degree_one _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem monomial_substitution_formula (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    adjoin_subalgebra u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s
          0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s
            2) := by
  rw [adjoin_subalgebra, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem monomial_image_degree_bound_root_height_and_homogeneous_degree (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    nnreal_weighted_index (s 0 + s 1 + s 2) (adjoin_subalgebra u v (MvPolynomial.monomial s c)) := by
  rw [monomial_substitution_formula]
  refine scalar_mul_homogeneous_degree_poly _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := wt_scaled_weight_shift (wt_scaled_weight_shift (power_of_homogeneous_degree_poly (degree_bound_linear_x0 u) (s 0)) (power_of_homogeneous_degree_poly X_is_homogeneous_degree_one (s 1)))
    (power_of_homogeneous_degree_poly (degree_bound_linear_x1 v) (s 2))
  simpa only [mul_one] using h

private theorem monomial_substitution_top_coeff (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (adjoin_subalgebra u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (power_of_homogeneous_degree_poly (degree_bound_linear_x0 u) (s 0)).1
  have h1 := (power_of_homogeneous_degree_poly (X_is_homogeneous_degree_one (F := F)) (s 1)).1
  have h2 := (power_of_homogeneous_degree_poly (degree_bound_linear_x1 v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (degree_bound_linear_x0 u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (degree_bound_linear_x1 v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [monomial_substitution_formula, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
      mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem homogeneous_poly_degree_divisibility {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : monic_homogeneous_degree_condition 1 N (normalized_aeval G u v) := by
  classical
  have hsum : adjoin_subalgebra u v G = ∑ s ∈ G.support, adjoin_subalgebra u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have total_coeff_degree : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : nnreal_weighted_index N (adjoin_subalgebra u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (nnreal_weighted_index N) (fun _ _ => sum_of_homogeneous_degree_polys) (zero_poly_is_homogeneous_degree N) fun s hs => ?_
    rw [← total_coeff_degree s hs]
    exact monomial_image_degree_bound_root_height_and_homogeneous_degree u v s _
  have hlead : (adjoin_subalgebra u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← total_coeff_degree s hs, monomial_substitution_top_coeff]
  have hM : nnreal_weighted_index N (normalized_aeval G u v) := scalar_mul_homogeneous_degree_poly _ (MvPolynomial.isHomogeneous_C _ _) hW
  have house_one_le_one_house_function_and_theta_polynomials : (normalized_aeval G u v).coeff N = 1 := by
    rw [normalized_aeval, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have logHeight_nat_bound : (normalized_aeval G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [house_one_le_one_house_function_and_theta_polynomials]; exact one_ne_zero)
  refine ⟨?_, logHeight_nat_bound, fun i hi => ?_⟩
  · show (normalized_aeval G u v).leadingCoeff = 1
    rw [leadingCoeff, logHeight_nat_bound, house_one_le_one_house_function_and_theta_polynomials]
  · rw [one_mul]
    exact hM.2 i hi

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
