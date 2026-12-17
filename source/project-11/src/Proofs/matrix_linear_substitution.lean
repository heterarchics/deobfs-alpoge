import Proofs.diophantine_auxiliary_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 MvPolynomial

def linear_substitution_2var (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def matrix_polynomials_int (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def matrix_polynomials_rat (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def adjugate_scaled_polynomials (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem linear_substitution_equals_aeval (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    linear_substitution_2var a b c e F = aeval (matrix_polynomials_int a b c e) F := rfl

private theorem eval_aeval_commute_diophantine_approximation_bounds_3 (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem matrix_substitution_eval_commutes (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    eval_two_var (linear_substitution_2var a b c e F) x y = eval_two_var F (a * x + b * y) (c * x + e * y) := by
  unfold eval_two_var
  have boolean_component_weight : (fun l => eval ![x, y] (matrix_polynomials_int a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [matrix_polynomials_int]
  rw [linear_substitution_equals_aeval, eval_aeval_commute_diophantine_approximation_bounds_3, boolean_component_weight]

private theorem squarefree_preserved_under_ring_equiv_liouville_witt_cardinality {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem substitution_commutes_with_rational_cast (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (linear_substitution_2var a b c e F) = aeval (matrix_polynomials_rat a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (matrix_polynomials_int a b c e i) = matrix_polynomials_rat a b c e i := by
    intro i
    fin_cases i <;> simp [matrix_polynomials_int, matrix_polynomials_rat]
  rw [linear_substitution_equals_aeval]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem unimodular_substitution_preserves_property {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (det_bound_divisibility : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : height_bound_framework d F) : height_bound_framework d (linear_substitution_2var a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have boolean_component_weight : ∀ i, (matrix_polynomials_int a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (matrix_polynomials_int a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) boolean_component_weight
    rw [one_mul] at h
    rw [linear_substitution_equals_aeval, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases det_bound_divisibility with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (matrix_polynomials_rat a b c e) (aeval (adjugate_scaled_polynomials a b c e) p) = p := by
      have h : (aeval (matrix_polynomials_rat a b c e)).comp (aeval (adjugate_scaled_polynomials a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (matrix_polynomials_rat a b c e) (aeval (adjugate_scaled_polynomials a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [matrix_polynomials_rat, adjugate_scaled_polynomials, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (matrix_polynomials_rat a b c e) (aeval (adjugate_scaled_polynomials a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [matrix_polynomials_rat, adjugate_scaled_polynomials, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (adjugate_scaled_polynomials a b c e) (aeval (matrix_polynomials_rat a b c e) p) = p := by
      have h : (aeval (adjugate_scaled_polynomials a b c e)).comp (aeval (matrix_polynomials_rat a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (adjugate_scaled_polynomials a b c e) (aeval (matrix_polynomials_rat a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [matrix_polynomials_rat, adjugate_scaled_polynomials, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (adjugate_scaled_polynomials a b c e) (aeval (matrix_polynomials_rat a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [matrix_polynomials_rat, adjugate_scaled_polynomials, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [substitution_commutes_with_rational_cast]
    exact squarefree_preserved_under_ring_equiv_liouville_witt_cardinality (aeval (matrix_polynomials_rat a b c e)) (aeval (adjugate_scaled_polynomials a b c e))
      e1 e2 hF.2

private theorem norm_nonneg_diophantine_approximation_bounds_3 (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ poly_coefficient_norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem norm_eq_sum_abs_coeff {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : poly_coefficient_norm p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold poly_coefficient_norm
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem norm_triangle_ineq_diophantine_approximation_bounds_3 (p q : MvPolynomial (Fin 2) ℤ) : poly_coefficient_norm (p + q) ≤ poly_coefficient_norm p + poly_coefficient_norm q := by
  rw [norm_eq_sum_abs_coeff (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    norm_eq_sum_abs_coeff (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    norm_eq_sum_abs_coeff (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem norm_sum_triangle_ineq {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    poly_coefficient_norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, poly_coefficient_norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poly_coefficient_norm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (norm_triangle_ineq_diophantine_approximation_bounds_3 _ _).trans (add_le_add le_rfl ih)

private theorem norm_monomial_bound_diophantine_approximation_bounds_3_2 (s : Fin 2 →₀ ℕ) (c : ℤ) : poly_coefficient_norm (monomial s c) ≤ |(c : ℝ)| := by
  rw [norm_eq_sum_abs_coeff MvPolynomial.support_monomial_subset]
  simp

private theorem height_submultiplicative_liouville_witt_cardinality (p q : MvPolynomial (Fin 2) ℤ) : poly_coefficient_norm (p * q) ≤ poly_coefficient_norm p * poly_coefficient_norm q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc poly_coefficient_norm (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, poly_coefficient_norm (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (norm_sum_triangle_ineq _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_triangle_ineq _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (norm_monomial_bound_diophantine_approximation_bounds_3_2 _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = poly_coefficient_norm p * poly_coefficient_norm q := by simp only [poly_coefficient_norm, Finset.sum_mul_sum]

private theorem norm_one_le_one_diophantine_approximation_bounds_3 : poly_coefficient_norm (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (norm_monomial_bound_diophantine_approximation_bounds_3_2 _ _).trans (by simp)

private theorem norm_pow_le_pow_diophantine_approximation_bounds_3 (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : poly_coefficient_norm (p ^ k) ≤ poly_coefficient_norm p ^ k := by
  induction k with
  | zero => simpa using norm_one_le_one_diophantine_approximation_bounds_3
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (height_submultiplicative_liouville_witt_cardinality _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg_diophantine_approximation_bounds_3 _))

private theorem norm_prod_le_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    poly_coefficient_norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, poly_coefficient_norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using norm_one_le_one_diophantine_approximation_bounds_3
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (height_submultiplicative_liouville_witt_cardinality _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg_diophantine_approximation_bounds_3 _))

private theorem height_scalar_mult_bound (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : poly_coefficient_norm (C c * p) ≤ |(c : ℝ)| * poly_coefficient_norm p
    :=
  (height_submultiplicative_liouville_witt_cardinality _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact norm_monomial_bound_diophantine_approximation_bounds_3_2 _ _)
      (norm_nonneg_diophantine_approximation_bounds_3 _))

private theorem norm_linear_form_bound (a b : ℤ) :
    poly_coefficient_norm (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (norm_triangle_ineq_diophantine_approximation_bounds_3 _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact norm_monomial_bound_diophantine_approximation_bounds_3_2 _ _

theorem height_substitution_bound {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    poly_coefficient_norm (linear_substitution_2var a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * poly_coefficient_norm F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have boolean_component_weight : ∀ i, poly_coefficient_norm (matrix_polynomials_int a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (norm_linear_form_bound a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (norm_linear_form_bound c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : linear_substitution_2var a b c e F =
      ∑ m ∈ F.support, aeval (matrix_polynomials_int a b c e) (monomial m (F.coeff m)) := by
    rw [linear_substitution_equals_aeval]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (norm_sum_triangle_ineq _ _).trans ?_
  rw [poly_coefficient_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have total_coeff_degree : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have H_product_rule : poly_coefficient_norm (m.prod fun i k => matrix_polynomials_int a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (norm_prod_le_prod _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg_diophantine_approximation_bounds_3 _)
      (fun i _ => (norm_pow_le_pow_diophantine_approximation_bounds_3 _ _).trans (pow_le_pow_left₀ (norm_nonneg_diophantine_approximation_bounds_3 _) (boolean_component_weight i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (height_scalar_mult_bound _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left H_product_rule (abs_nonneg _)

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
