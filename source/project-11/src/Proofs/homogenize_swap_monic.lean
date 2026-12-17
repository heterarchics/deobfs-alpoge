import Proofs.smooth_homogeneous_poly

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework
open Polynomial D

section monic_homogeneous_degree_condition
variable {F : Type} [Field F]

def homogenize_swap (f : F[X]) (n : ℕ) : analytic_growth_bounds F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def monic_poly_from_homogenize (f : F[X]) (n N : ℕ) : (analytic_growth_bounds F)[X] := X ^ N - C (homogenize_swap f n)

theorem homogenize_swap_is_homogeneous (f : F[X]) (n : ℕ) : (homogenize_swap f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem homogenize_swap_eval {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (homogenize_swap f n) = f.eval t := by
  rw [homogenize_swap, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem leading_coeff_nonzero_counting_degree_bounds {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    homogenize_swap f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [homogenize_swap] using h

theorem monic_poly_is_monic_diophantine_height_bounds_3 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (monic_poly_from_homogenize f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem monic_poly_nat_degree_diophantine_height_bounds_3 (f : F[X]) (n N : ℕ) : (monic_poly_from_homogenize f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem aux_poly_is_monic (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : monic_homogeneous_degree_condition a N (monic_poly_from_homogenize f (a * N) N) where
  monic := monic_poly_is_monic_diophantine_height_bounds_3 f _ hN
  deg := monic_poly_nat_degree_diophantine_height_bounds_3 f _ N
  hom i hi := by
    rw [monic_poly_from_homogenize, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (homogenize_swap_is_homogeneous               f _).neg
    · by_cases epsilon_bound_v2 : i = N
      · subst epsilon_bound_v2
        simp only [ite_true, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [epsilon_bound_v2, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem aux_poly_eval_identity {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (monic_poly_from_homogenize f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [monic_poly_from_homogenize, eval₂_sub, homogenize_swap_eval hn]

end monic_homogeneous_degree_condition

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

private theorem height_neg_eq_diophantine_height_bounds_3 (x : F) : diophantine_approximation_height_bounds.ht (-x) = diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht; rw [Height.logHeight₁_neg]

private theorem height_nonneg_diophantine_height_bounds_3_2 (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem val_of_construction_eq_val_diophantine_height_bounds_3 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : height_of_mv_polynomial (homogenize_swap f n) = height_of_univariate_polynomial f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold height_of_mv_polynomial height_of_univariate_polynomial homogenize_swap
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem aux_poly_val_bound {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    height_of_poly_over_poly (monic_poly_from_homogenize f n N) ≤ height_of_univariate_polynomial f := by
  classical
  have hnn : ∀ P : analytic_growth_bounds F, 0 ≤ height_of_mv_polynomial P := fun P => Finset.sum_nonneg fun _ _ => height_nonneg_diophantine_height_bounds_3_2 _
  have hsub : (monic_poly_from_homogenize f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, monic_poly_from_homogenize, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold height_of_poly_over_poly
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have h_radius_ineq : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair h_radius_ineq]
  have hc0 : (monic_poly_from_homogenize f n N).coeff 0 = -homogenize_swap f n := by
    simp [monic_poly_from_homogenize, coeff_X_pow, h_radius_ineq]
  have pow_le_house_pow : (monic_poly_from_homogenize f n N).coeff N = 1 := by
    simp [monic_poly_from_homogenize, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero h_radius_ineq.symm).ne']
  have hneg : height_of_mv_polynomial (-homogenize_swap f n) = height_of_mv_polynomial (homogenize_swap f n) := by
    unfold height_of_mv_polynomial
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, height_neg_eq_diophantine_height_bounds_3]
  have house_one_le_one_house_function_and_theta_polynomials : height_of_mv_polynomial (1 : analytic_growth_bounds F) = 0 := by
    unfold height_of_mv_polynomial
    rw [MvPolynomial.support_one]
    simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_one]
  rw [hc0, pow_le_house_pow, hneg, house_one_le_one_house_function_and_theta_polynomials, val_of_construction_eq_val_diophantine_height_bounds_3 hn, add_zero]

end measure_minkowski_constructions

end multivariate_polynomial_homogeneous.counting_degree_bounds
