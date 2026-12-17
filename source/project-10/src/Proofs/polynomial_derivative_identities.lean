import Proofs.adjoin_root_matrix_norm
import Proofs.homogenize_dehomogenize_poly
import Proofs.graded_polynomial_condition

noncomputable section
namespace bounded_height_framework.D
open Polynomial

variable {K : Type} [Field K]

theorem coeff_derivative_univariate (u : K[X][X]) (i : ℕ) : (coeff_derivative_sum u).coeff i = derivative (u.coeff i) := by
  simp only [coeff_derivative_sum, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem derivative_add_root_height_bounds_3_3 (u v : K[X][X]) : coeff_derivative_sum (u + v) = coeff_derivative_sum u + coeff_derivative_sum v := by
  ext1 i; simp [coeff_derivative_univariate]

theorem derivative_const_root_height_bounds_3 (c : K[X]) : coeff_derivative_sum (C c) = C (derivative c) := by
  ext1 i; rw [coeff_derivative_univariate, coeff_C, coeff_C]; split_ifs <;> simp

theorem derivative_mul_X_root_height_bounds_3 (u : K[X][X]) : coeff_derivative_sum (u * X) = coeff_derivative_sum u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeff_derivative_univariate]

theorem derivative_mul_C (u : K[X][X]) (c : K[X]) : coeff_derivative_sum (u * C c) = coeff_derivative_sum u * C c + u * C (derivative c) := by
  ext1 i; simp [coeff_derivative_univariate, coeff_mul_C, derivative_mul]

theorem derivative_of_eval_monic_poly_x1 (F : analytic_growth_bounds K) : derivative (aeval_to_polynomial F) = aeval_to_polynomial (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [aeval_to_polynomial]
  | add P Q hP hQ => simp only [aeval_to_polynomial, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aeval_to_polynomial, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem derivative_of_eval_trivariate_x1 (P : MvPolynomial (Fin 3) K) : derivative (aeval_to_iterated_polynomial P) = aeval_to_iterated_polynomial (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [aeval_to_iterated_polynomial]
  | add P Q hP hQ => simp only [aeval_to_iterated_polynomial, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aeval_to_iterated_polynomial, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem of_eval_trivariate_x1 (P : MvPolynomial (Fin 3) K) : coeff_derivative_sum (aeval_to_iterated_polynomial P) = aeval_to_iterated_polynomial (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [aeval_to_iterated_polynomial, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, derivative_const_root_height_bounds_3]
  | add P Q hP hQ => simp only [aeval_to_iterated_polynomial, map_add, derivative_add_root_height_bounds_3_3] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aeval_to_iterated_polynomial, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, derivative_mul_X_root_height_bounds_3, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, derivative_mul_C, hP]; ring

theorem coeff_pderiv_univariate (i : Fin 2) (G : (analytic_growth_bounds K)[X]) (n : ℕ) : (monomial_weight i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [monomial_weight, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem derivative_commutes_with_eval_x0 (G : (analytic_growth_bounds K)[X]) : derivative (map_aeval_to_polynomial G) = map_aeval_to_polynomial (derivative G) := by
  simp only [map_aeval_to_polynomial, derivative_map]

theorem eval_x1_commutes_with (G : (analytic_growth_bounds K)[X]) : map_aeval_to_polynomial (monomial_weight 1 G) = coeff_derivative_sum (map_aeval_to_polynomial G) := by
  ext1 n; rw [coeff_extraction_via_alg_hom, coeff_derivative_univariate, coeff_extraction_via_alg_hom, coeff_pderiv_univariate, derivative_of_eval_monic_poly_x1]

theorem coeff_x_mul_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem euler_relation_bivariate_root_height_bounds_3 {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    C (MvPolynomial.X 0) * monomial_weight 0 G + C (MvPolynomial.X 1) * monomial_weight 1 G + C (a : analytic_growth_bounds K) * (X * derivative G) =
      C ((a * N : ℕ) : analytic_growth_bounds K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_pderiv_univariate, coeff_x_mul_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : analytic_growth_bounds K) + (a : analytic_growth_bounds K) * n = ((a * N : ℕ) : analytic_growth_bounds K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem euler_relation_after_eval {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    map_aeval_to_polynomial (monomial_weight 0 G) + C X * coeff_derivative_sum (map_aeval_to_polynomial G) + C (a : K[X]) * (X * derivative (map_aeval_to_polynomial G)) =
      C ((a * N : ℕ) : K[X]) * map_aeval_to_polynomial G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (euler_relation_bivariate_root_height_bounds_3 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← eval_x1_commutes_with]
  simpa [map_aeval_to_polynomial] using e

private theorem map_commutes_with_eval_x0 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (eval_substitute_x1 G) = eval_substitute_x1 (G.map (MvPolynomial.map f)) := by
  simp only [eval_substitute_x1, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem eval_x1_of_eval_x0_eq_eval_x0_of_pderiv (G : (analytic_growth_bounds K)[X]) : aeval_to_iterated_polynomial (eval_substitute_x1 G) = map_aeval_to_polynomial G := by
  rw [aeval_to_iterated_polynomial, eval_substitute_x1, map_aeval_to_polynomial, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem zero_polynomial_root_height_bounds_3 (a : ℕ) (n : ℤ) : nnreal_weighted_index a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem wt_indicator_computation (a : ℕ) : nnreal_weighted_index a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem iff_coefficient_bound {a : ℕ} {n : ℤ} {u : K[X][X]} :
    nnreal_weighted_index a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem mul_constant {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (c : K[X]) : nnreal_weighted_index a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem wt_sum_additivity (h0 : valuation_axioms_root_height_bounds_3) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, nnreal_weighted_index a n (f i)) : nnreal_weighted_index a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (nnreal_weighted_index a n) (fun u v hu boolean_component_weight => ((h0 K a).2.1 n u v hu boolean_component_weight).1) (zero_polynomial_root_height_bounds_3 a n) hf

theorem weighted_homogeneous_pow_root_height_bounds_3 (h0 : valuation_axioms_root_height_bounds_3) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (k : ℕ) : nnreal_weighted_index a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using wt_indicator_computation (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem weighted_homogeneous_eval_root_height_bounds_3 {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) : nnreal_weighted_index a (a * N) (map_aeval_to_polynomial G) := by
  intro i hi
  rw [coeff_extraction_via_alg_hom] at hi ⊢
  by_cases epsilon_bound_v2 : i ≤ N
  · have h1 := dehomogenize_degree_bound (hG.hom i epsilon_bound_v2)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2]
    have h3 : ((aeval_to_polynomial (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [aeval_to_polynomial])).elim

theorem mv_poly_three_var_decomp (P : MvPolynomial (Fin 3) K) :
    aeval_to_iterated_polynomial P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [aeval_to_iterated_polynomial, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem weighted_homogeneous_decomp_root_height_bounds_3 {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) e) :
    nnreal_weighted_index a e (aeval_to_iterated_polynomial P) := by
  rw [iff_coefficient_bound]
  intro i j hij
  rw [mv_poly_three_var_decomp, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, weight_vector_root_height_bounds_3_3] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def resultant_correction_poly (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem resultant_divisibility_root_height_bounds_3 (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - resultant_correction_poly G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_charpoly_eval : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have total_coeff_degree : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, total_coeff_degree, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at h_charpoly_eval
  have hb : AdjoinRoot.mk G (resultant_correction_poly G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [resultant_correction_poly, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_charpoly_eval

theorem correction_poly_weighted_homogeneous (h0 : valuation_axioms_root_height_bounds_3) (k_nonneg : charpoly_coeff_degree_bound) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (total_coeff_degree : G.natDegree = N)
    (hN : 1 ≤ N) (hw : nnreal_weighted_index a (a * N) G) : nnreal_weighted_index a (a * (N - 1) * (N - 1)) (resultant_correction_poly G hG) := by
  have hw' : nnreal_weighted_index a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : nnreal_weighted_index a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine wt_sum_additivity h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, total_coeff_degree] at hk
  have hc := mul_constant (weighted_homogeneous_pow_root_height_bounds_3 h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := k_nonneg K a N (a * (N - 1)) G (derivative G) hG total_coeff_degree hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem nat_cast_plus_one_homogeneous (n : ℕ) : ((n : analytic_growth_bounds K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem derivative_coeff_homogeneous {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (nat_cast_plus_one_homogeneous (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_vanishes_high {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem linear_operator_coeff_formula_root_height_bounds_3 (G : (analytic_growth_bounds K)[X]) (α β : K) (lam : analytic_growth_bounds K) (i : ℕ) :
    (weighted_derivative_combination G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : analytic_growth_bounds K) + 1)) := by
  simp [weighted_derivative_combination, coeff_pderiv_univariate, coeff_derivative]

theorem linear_op_coeff_vanishes_high {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) (α β : K) (lam : analytic_growth_bounds K) {i : ℕ}
    (hi : N ≤ i) : (weighted_derivative_combination G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [linear_operator_coeff_formula_root_height_bounds_3, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem linear_op_coeff_homogeneous {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) (ha : 1 ≤ a) (α β : K)
    {lam : analytic_growth_bounds K} (is_homogeneous_2 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((weighted_derivative_combination G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have eval_rename_sum_inr_eq_aeval_map : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 eval_rename_sum_inr_eq_aeval_map
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := is_homogeneous_2.mul ((hG.hom (i + 1) hi).mul (nat_cast_plus_one_homogeneous (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at bound_on_bind_one_pow_lie_lattice_entry_bounds
    rw [linear_operator_coeff_formula_root_height_bounds_3]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at bound_on_bind_one_pow_lie_lattice_entry_bounds
    exact (t1.add t2).add bound_on_bind_one_pow_lie_lattice_entry_bounds
  · rw [linear_op_coeff_vanishes_high hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem linear_op_coeff_vanishes_above_bound {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) (ha : 1 ≤ a) (α β : K) (lam : analytic_growth_bounds K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (weighted_derivative_combination G α β lam).coeff i = 0 := by
  refine linear_op_coeff_vanishes_high hG α β lam (not_lt.mp fun h => ?_)
  have eval_rename_sum_inr_eq_aeval_map : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at eval_rename_sum_inr_eq_aeval_map
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem linear_op_eval_identity (G : (analytic_growth_bounds K)[X]) (α β : K) (lam : analytic_growth_bounds K) :
    map_aeval_to_polynomial (weighted_derivative_combination G α β lam) = C (C α) * map_aeval_to_polynomial (monomial_weight 0 G) + C (C β) * coeff_derivative_sum (map_aeval_to_polynomial G) + C (aeval_to_polynomial lam) * derivative (map_aeval_to_polynomial G) := by
  rw [← eval_x1_commutes_with, derivative_commutes_with_eval_x0]
  simp [weighted_derivative_combination, map_aeval_to_polynomial, aeval_to_polynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem main_resultant_theorem_root_height_bounds_3 (h0 : valuation_axioms_root_height_bounds_3) (k_nonneg : charpoly_coeff_degree_bound)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (analytic_growth_bounds K)[X]}, monic_homogeneous_degree_condition a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (project_x G H).IsHomogeneous (N * w)) : lift_implies_solution_existence := by
  intro p _ K _ _ _ a N index_type_a_index_type_construction C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := dehomogenization_monic hF
  have total_coeff_degree := dehomogenization_nat_degree hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (derivative_coeff_homogeneous hF) (fun i hi => derivative_coeff_vanishes_high hF hi)
  have hΦ := hres hF (linear_op_coeff_homogeneous hF ha α β hd.is_homogeneous_2) (fun i hi => linear_op_coeff_vanishes_above_bound hF ha α β lam hi)
  have hnorm : aeval_to_polynomial (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))
        (derivative (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))) := by
    rw [derivative_commutes_with_eval_x0]; exact norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_degree_bound_24 : (aeval_to_polynomial (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))).natDegree =
      a * N * (N - 1) := by
    rw [dehomogenize_degree_exact hD hL.derivative_nonzero]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨resultant_correction_poly _ hm, ?_⟩
  refine ⟨ha, hN2, hm, total_coeff_degree, weighted_homogeneous_eval_root_height_bounds_3 hF, dehomogenization_preserves_irreducibility hF hd.irreducible_of_monic_mod_maximal, hnorm, h_degree_bound_24,
    correction_poly_weighted_homogeneous h0 k_nonneg hm total_coeff_degree (by omega) (weighted_homogeneous_eval_root_height_bounds_3 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact resultant_divisibility_root_height_bounds_3 _ hm
  · have := weighted_homogeneous_decomp_root_height_bounds_3 hL.hom
    convert this using 1; push_cast; ring
  · have h1 : aeval_to_iterated_polynomial (MvPolynomial.pderiv 1 (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) =
        derivative (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) := by rw [← derivative_of_eval_trivariate_x1, eval_x1_of_eval_x0_eq_eval_x0_of_pderiv]
    have h2 := eval_x1_of_eval_x0_eq_eval_x0_of_pderiv (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))
    have h3 : aeval_to_iterated_polynomial (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [aeval_to_iterated_polynomial]
    rw [derivative_of_eval_trivariate_x1, hL.discriminant_of_z 1, map_commutes_with_eval_x0]
    simp only [aeval_to_iterated_polynomial] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : aeval_to_iterated_polynomial (MvPolynomial.pderiv 2 (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) =
        coeff_derivative_sum (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) := by rw [← of_eval_trivariate_x1, eval_x1_of_eval_x0_eq_eval_x0_of_pderiv]
    have h2 := eval_x1_of_eval_x0_eq_eval_x0_of_pderiv (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))
    have h3 : aeval_to_iterated_polynomial (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [aeval_to_iterated_polynomial]
    rw [of_eval_trivariate_x1, hL.discriminant_of_z 2, map_commutes_with_eval_x0]
    simp only [aeval_to_iterated_polynomial] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, constant_x_pow_p_minus_1]
  · refine ⟨C (aeval_to_polynomial lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ diagonalize_cover_result => ?_⟩
    have key : AdjoinRoot.mk (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))
        ((C (aeval_to_polynomial lam) - C (C ((a : K) * α)) * X) * derivative (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) +
          C (C β - C α * X) * coeff_derivative_sum (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) =
        AdjoinRoot.mk (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) (map_aeval_to_polynomial (weighted_derivative_combination (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := euler_relation_after_eval hF
      rw [linear_op_eval_identity]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : aeval_to_polynomial (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (weighted_derivative_combination (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))
          (map_aeval_to_polynomial (weighted_derivative_combination (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) α β lam))) :=
      norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at diagonalize_cover_result
    have hD0 : aeval_to_polynomial (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at h_degree_bound_24; omega
    have k_nonneg : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (map_field_element h.natDegree h) (homogeneous_divisibility_by_homogenization hD hΔ) (homogeneous_divisibility_by_homogenization hΦ diagonalize_cover_result)
    rwa [homogenization_total_degree_eq_nat_degree k_nonneg] at this

theorem theorem_kernel_rational_solvability (h0 : valuation_axioms_root_height_bounds_3) (k_nonneg : charpoly_coeff_degree_bound) : lift_implies_solution_existence :=
  main_resultant_theorem_root_height_bounds_3 h0 k_nonneg fun hG hH h_apply_3 => resultant_is_homogeneous_root_height_bounds_3 hG hH h_apply_3

end bounded_height_framework.D
