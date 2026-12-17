module
public import Proofs.integral_point_height_bounds
public import Proofs.elliptic_integral_point_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data

def integral_polynomials : Fin 4 → MvPolynomial (Fin 5 ⊕ Unit ⊕ Fin 4) ℤ :=
  ![MvPolynomial.X (.inr (.inr 0)) ^ 2 - MvPolynomial.X (.inr (.inl ())) ^ 3 -
      MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) - MvPolynomial.X (.inl 1),
    2 * MvPolynomial.X (.inr (.inr 1)) - 3 * MvPolynomial.X (.inr (.inl ())) ^ 2 - MvPolynomial.X (.inl 0),
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 3)) ^ 2 - 2 * MvPolynomial.X (.inr (.inr 3)) + 1 -
      MvPolynomial.X (.inr (.inl ())) ^ 3 - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) -
      MvPolynomial.X (.inl 1)]

variable {F : Type} [Field F]

def integral_discriminant_tuple (a b c : F) : Fin 5 → F := ![a, b, c, 6, 4 * a ^ 3 + 27 * b ^ 2]

def integral_x_coords (a x y : F) : Unit ⊕ Fin 4 → F :=
  Sum.elim (fun _ => x) ![y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def integral_denominators (a x y : F) : Unit → Unit ⊕ Fin 4 → F :=
  fun _ => Sum.elim (fun _ => 1) ![(3 * x ^ 2 + a) / (2 * y), 3 * x, 1, (3 * x ^ 2 + a) / (2 * y)]

def integral_index_map : Fin 5 → Unit ⊕ Fin 4 := ![.inl (), .inr 0, .inr 1, .inr 2, .inr 3]

theorem x_coords_via_index_map (a x y : F) (i : Fin 5) :
    integral_x_coords a x y (integral_index_map i) = integral_step_vector a x y i := by
  fin_cases i <;> simp [integral_x_coords, integral_index_map, integral_step_vector]

theorem denominators_via_index_map (a x y : F) (i : Fin 5) :
    cauchy_determinant (integral_x_coords a x y) (integral_denominators a x y) (fun _ => integral_index_map i) = integral_step_denominator a x y i := by
  rw [cauchy_determinant, Matrix.det_unique]
  fin_cases i <;> simp [integral_x_coords, integral_index_map, integral_denominators, integral_step_denominator]
  · rw [div_div]; ring
  · rw [div_div_eq_mul_div]; ring
  · rw [div_div]

private def bounded_poly_def {σ : Type} (d s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ d ∧ ∑ m ∈ P.support, (P.coeff m).natAbs ≤ s

private lemma coeff_sum_subadditive_integral_point_heights {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  have hP : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hQ : ∑ m ∈ Q.support, (Q.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hPQ : ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs =
      ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma bounded_poly_def.add {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_poly_def d s P)
    (hQ : bounded_poly_def d t Q) : bounded_poly_def d (s + t) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1 hQ.1),
    (coeff_sum_subadditive_integral_point_heights P Q).trans (Nat.add_le_add hP.2 hQ.2)⟩

private lemma bounded_poly_def.int_neg_primrec {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_poly_def d s P) :
    bounded_poly_def d s (-P) := by
  refine ⟨(MvPolynomial.totalDegree_neg P).le.trans hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

private lemma bounded_poly_def.sub_2 {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_poly_def d s P)
    (hQ : bounded_poly_def d t Q) : bounded_poly_def d (s + t) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.int_neg_primrec

private lemma monomial_support_natAbs_sum {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    ∑ n ∈ (MvPolynomial.monomial m c).support, ((MvPolynomial.monomial m c).coeff n).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma power_of_X_is_height_bounded {σ : Type} {d n : ℕ} (hn : n ≤ d) (i : σ) :
    bounded_poly_def d 1 (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_X_pow i n).le.trans hn, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, monomial_support_natAbs_sum]; rfl

private lemma X_is_height_bounded {σ : Type} {d : ℕ} (hd : 1 ≤ d) (i : σ) :
    bounded_poly_def d 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simpa using power_of_X_is_height_bounded hd i

private lemma product_of_Xs_is_height_bounded {σ : Type} {d : ℕ} (hd : 2 ≤ d) (i j : σ) :
    bounded_poly_def d 1 (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, monomial_support_natAbs_sum]; rfl

private lemma one_is_height_bounded {σ : Type} (d : ℕ) : bounded_poly_def d 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, monomial_support_natAbs_sum]; rfl

private lemma bounded_poly_def.height_bounded_mul_two {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_poly_def d s P) :
    bounded_poly_def d (s + s) (2 * P) := by
  rw [_root_.two_mul]; exact hP.add hP

private lemma bounded_poly_def.height_bounded_mul_three {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_poly_def d s P) :
    bounded_poly_def d (s + s + s) (3 * P) := by
  rw [show (3 : MvPolynomial σ ℤ) * P = P + P + P by ring]; exact (hP.add hP).add hP

theorem specific_values_satisfy_predicate {g : ℕ} (hg : 3 ≤ g) (i : Fin 4) : main_estimates_and_descent g (integral_polynomials i) := by
  have z_sub_x_ne_zero : 8 ≤ 2 ^ g := (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right two_pos hg)
  suffices h : ∃ s ≤ 8, bounded_poly_def 3 s (integral_polynomials i) from
    let ⟨s, hs, h⟩ := h; ⟨h.1.trans hg, h.2.trans (hs.trans z_sub_x_ne_zero)⟩
  fin_cases i <;> simp only [integral_polynomials]
  · exact ⟨_, by norm_num, (((power_of_X_is_height_bounded (by norm_num) _).sub_2 (power_of_X_is_height_bounded (by norm_num) _)).sub_2
      (product_of_Xs_is_height_bounded (by norm_num) _ _)).sub_2 (X_is_height_bounded (by norm_num) _)⟩
  · exact ⟨_, by norm_num, (((X_is_height_bounded (by norm_num) _).height_bounded_mul_two).sub_2
      ((power_of_X_is_height_bounded (by norm_num) _).height_bounded_mul_three)).sub_2 (X_is_height_bounded (by norm_num) _)⟩
  · exact ⟨_, by norm_num, ((X_is_height_bounded (by norm_num) _).sub_2 (X_is_height_bounded (by norm_num) _)).sub_2 (one_is_height_bounded _)⟩
  · exact ⟨_, by norm_num, (((((power_of_X_is_height_bounded (by norm_num) _).sub_2 (X_is_height_bounded (by norm_num) _).height_bounded_mul_two).add
      (one_is_height_bounded _)).sub_2 (power_of_X_is_height_bounded (by norm_num) _)).sub_2 (product_of_Xs_is_height_bounded (by norm_num) _ _)).sub_2
      (X_is_height_bounded (by norm_num) _)⟩

private lemma pderiv_of_nat_is_zero {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ ℤ) = 0 := by
  rw [← map_ofNat MvPolynomial.C n, MvPolynomial.pderiv_C]

theorem elliptic_curve_height_bound_integral_point_heights [CharZero F] {a b x y : F} (c : F) (h_separation_3 : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) : pair_relation_alg_closed integral_polynomials (integral_discriminant_tuple a b c) (integral_x_coords a x y) (integral_denominators a x y) := by
  unfold pair_relation_alg_closed
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · fin_cases i <;> simp [integral_polynomials, integral_discriminant_tuple, integral_x_coords]
    all_goals first | linear_combination h_separation_3 | ring
  · have hM : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim (integral_discriminant_tuple a b c) (integral_x_coords a x y))
        (MvPolynomial.pderiv (.inr (.inr j)) (integral_polynomials i))) = Matrix.diagonal ![2 * y, 2, 1, 2 * y] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [integral_polynomials, integral_discriminant_tuple, integral_x_coords, MvPolynomial.pderiv_X, pderiv_of_nat_is_zero]
      ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hy]
  · simp [integral_denominators]
  · fin_cases i <;>
      simp [integral_polynomials, integral_discriminant_tuple, integral_x_coords, integral_denominators, Fintype.sum_sum_type, Fin.sum_univ_four,
        MvPolynomial.pderiv_X, Pi.single_apply, pderiv_of_nat_is_zero] <;>
      field_simp <;> ring

end valuation_height_bounds_3.Integral
