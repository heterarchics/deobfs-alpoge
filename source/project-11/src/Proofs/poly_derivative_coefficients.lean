import Proofs.polynomial_homogenization_2
import Proofs.poly_valuation_division
import Proofs.valuation_derivative_bounds
import Proofs.charpoly_degree_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

variable {K : Type} [Field K]

theorem derivative_coeff_eq (u : K[X][X]) (i : ℕ) : (formal_derivative_x u).coeff i = derivative (u.coeff i) := by
  simp only [formal_derivative_x, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem derivative_additive_root_height_bound_homogenization (u v : K[X][X]) : formal_derivative_x (u + v) = formal_derivative_x u + formal_derivative_x v := by
  ext1 i; simp [derivative_coeff_eq]

private theorem derivative_of_C (c : K[X]) : formal_derivative_x (C c) = C (derivative c) := by
  ext1 i; rw [derivative_coeff_eq, coeff_C, coeff_C]; split_ifs <;> simp

private theorem mul_X_root_height_bound_homogenization (u : K[X][X]) : formal_derivative_x (u * X) = formal_derivative_x u * X := by
  ext1 i; rcases i with _ | i <;> simp [derivative_coeff_eq]

private theorem mul_C (u : K[X][X]) (c : K[X]) :
    formal_derivative_x (u * C c) = formal_derivative_x u * C c + u * C (derivative c) := by
  ext1 i; simp [derivative_coeff_eq, coeff_mul_C, derivative_mul]

private theorem derivative_eq_pderiv1 (F : bounded_height_framework.D.analytic_growth_bounds K) :
    derivative (aeval_delta_to_polynomial F) = aeval_delta_to_polynomial (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [aeval_delta_to_polynomial]
  | add P Q hP hQ => simp only [aeval_delta_to_polynomial, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aeval_delta_to_polynomial, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem derivative_trivariate_eq_pderiv1 (P : MvPolynomial (Fin 3) K) :
    derivative (aeval_C0_to_bivariate P) = aeval_C0_to_bivariate (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [aeval_C0_to_bivariate]
  | add P Q hP hQ => simp only [aeval_C0_to_bivariate, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aeval_C0_to_bivariate, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem eq_pderiv2 (P : MvPolynomial (Fin 3) K) :
    formal_derivative_x (aeval_C0_to_bivariate P) = aeval_C0_to_bivariate (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [aeval_C0_to_bivariate, Polynomial.algebraMap_apply, derivative_of_C]
  | add P Q hP hQ => simp only [aeval_C0_to_bivariate, map_add, derivative_additive_root_height_bound_homogenization] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aeval_C0_to_bivariate, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, mul_X_root_height_bound_homogenization, hP]; ring
    · simp [MvPolynomial.pderiv_X, mul_C, hP]; ring

theorem coeff_eq_pderiv (i : Fin 2) (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) (n : ℕ) : (bounded_height_framework.D.monomial_weight i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [bounded_height_framework.D.monomial_weight, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem derivative_commutes_root_height_bound_homogenization (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) :
    derivative (alg_hom_option_elim G) = alg_hom_option_elim (derivative G) := by
  simp only [alg_hom_option_elim, derivative_map]

private theorem pderiv1_eq (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) :
    alg_hom_option_elim (bounded_height_framework.D.monomial_weight 1 G) = formal_derivative_x (alg_hom_option_elim G) := by
  ext1 n
  rw [poly_coeff_dehomogenize, derivative_coeff_eq, poly_coeff_dehomogenize, coeff_eq_pderiv,
    derivative_eq_pderiv1]

private theorem coeff_mul_X_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem euler_relation_bivariate_root_height_bound_homogenization {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]} (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) :
    C (MvPolynomial.X 0) * bounded_height_framework.D.monomial_weight 0 G + C (MvPolynomial.X 1) * bounded_height_framework.D.monomial_weight 1 G +
      C (a : bounded_height_framework.D.analytic_growth_bounds K) * (X * derivative G) = C ((a * N : ℕ) : bounded_height_framework.D.analytic_growth_bounds K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_eq_pderiv, coeff_mul_X_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : bounded_height_framework.D.analytic_growth_bounds K) + (a : bounded_height_framework.D.analytic_growth_bounds K) * n = ((a * N : ℕ) :
        bounded_height_framework.D.analytic_growth_bounds K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem euler_relation_mapped {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) :
    alg_hom_option_elim (bounded_height_framework.D.monomial_weight 0 G) + C X * formal_derivative_x (alg_hom_option_elim G) +
      C (a : K[X]) * (X * derivative (alg_hom_option_elim G)) =
      C ((a * N : ℕ) : K[X]) * alg_hom_option_elim G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (euler_relation_bivariate_root_height_bound_homogenization hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← pderiv1_eq]
  simpa [alg_hom_option_elim] using e

private theorem map_commutes_root_height_bound_homogenization {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (eval_G_at_X1 G) = eval_G_at_X1 (G.map (MvPolynomial.map f)) := by
  simp only [eval_G_at_X1, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem eq_root_height_bound_homogenization (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) :
    aeval_C0_to_bivariate (eval_G_at_X1 G) = alg_hom_option_elim G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [alg_hom_option_elim, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem weighted_degree_bound_iff {a : ℕ} {n : ℤ} {u : K[X][X]} :
    weighted_degree_bound_root_height_bound_homogenization_3 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem weighted_degree_mul_C {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) (c : K[X]) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using weighted_degree_bound_root_height_bound_homogenization_3.zero_2 (K := K) (a := a) _
  · exact (weighted_degree_bound_root_height_bound_homogenization_3.valuation_const_mul_iff_valuation_properties_3 hc).mpr hu

private theorem weighted_degree_sum_root_height_bound_homogenization {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, weighted_degree_bound_root_height_bound_homogenization_3 a n (f i)) : weighted_degree_bound_root_height_bound_homogenization_3 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (weighted_degree_bound_root_height_bound_homogenization_3 a n) (fun _ _ => weighted_degree_bound_root_height_bound_homogenization_3.add) (weighted_degree_bound_root_height_bound_homogenization_3.zero_2 n) hf

private theorem height_multiplicativity_power {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) (k : ℕ) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using weighted_degree_bound_root_height_bound_homogenization_3.valuation_monomial_valuation_properties_3 (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem weighted_homogeneous_eval_root_height_bound_homogenization {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) (alg_hom_option_elim G) := by
  intro i hi
  rw [poly_coeff_dehomogenize] at hi ⊢
  by_cases epsilon_bound_v2 : i ≤ N
  · have h1 := homogeneous_dehomogenize_natDegree_le (hG.hom i epsilon_bound_v2)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2]
    have h3 : ((aeval_delta_to_polynomial (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [aeval_delta_to_polynomial])).elim

private theorem eval_three_var_decomposition (P : MvPolynomial (Fin 3) K) :
    aeval_C0_to_bivariate P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [aeval_C0_to_bivariate, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem weighted_homogeneous_eval_three_var {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) e) : weighted_degree_bound_root_height_bound_homogenization_3 a e (aeval_C0_to_bivariate P) := by
  rw [weighted_degree_bound_iff]
  intro i j hij
  rw [eval_three_var_decomposition, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, weight_vector_a_root_height_bound_homogenization]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def subresultant_correction_term (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem norm_minus_correction_div_by_G (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      subresultant_correction_term G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_charpoly_eval : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have total_coeff_degree : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, total_coeff_degree, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at h_charpoly_eval
  have hb : AdjoinRoot.mk G (subresultant_correction_term G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [subresultant_correction_term, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_charpoly_eval

private theorem correction_term_weighted_homogeneous {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (total_coeff_degree : G.natDegree = N) (hN : 1 ≤ N) (hw : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (a * (N - 1) * (N - 1)) (subresultant_correction_term G hG) := by
  have hw' : weighted_degree_bound_root_height_bound_homogenization_3 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : weighted_degree_bound_root_height_bound_homogenization_3 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.valuation_derivative_shifted using 1; push_cast [Nat.cast_sub hN]; ring
  refine weighted_degree_sum_root_height_bound_homogenization _ _ fun k hk => ?_
  rw [Finset.mem_range, total_coeff_degree] at hk
  refine weighted_degree_bound_root_height_bound_homogenization_3.mono ?_ (weighted_degree_mul_C (height_multiplicativity_power hd k) _)
  have h1 := charpoly_coeff_natDegree_bound hG total_coeff_degree hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem nat_cast_plus_one_homogeneous_zero (n : ℕ) :
    ((n : bounded_height_framework.D.analytic_growth_bounds K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem derivative_coeff_weighted_homogeneous {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (nat_cast_plus_one_homogeneous_zero (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_vanishes_high_degree {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]} (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem linear_operator_coeff_formula_root_height_bound_homogenization (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) (α β : K) (lam : bounded_height_framework.D.analytic_growth_bounds K) (i : ℕ) :
    (bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : bounded_height_framework.D.analytic_growth_bounds K) + 1)) := by
  simp [bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3, coeff_eq_pderiv, coeff_derivative]

private theorem linear_operator_coeff_vanishes {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) (α β : K) (lam : bounded_height_framework.D.analytic_growth_bounds K) {i : ℕ} (hi : N ≤ i) :
    (bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [linear_operator_coeff_formula_root_height_bound_homogenization, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem linear_operator_coeff_weighted_homogeneous {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) (ha : 1 ≤ a) (α β : K) {lam : bounded_height_framework.D.analytic_growth_bounds K}
    (is_homogeneous_2 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have eval_rename_sum_inr_eq_aeval_map : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 eval_rename_sum_inr_eq_aeval_map
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := is_homogeneous_2.mul ((hG.hom (i + 1) hi).mul
      (nat_cast_plus_one_homogeneous_zero (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at bound_on_bind_one_pow_lie_lattice_entry_bounds
    rw [linear_operator_coeff_formula_root_height_bound_homogenization]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at bound_on_bind_one_pow_lie_lattice_entry_bounds
    exact (t1.add t2).add bound_on_bind_one_pow_lie_lattice_entry_bounds
  · rw [linear_operator_coeff_vanishes hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem linear_operator_coeff_vanishes_high_degree {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) (ha : 1 ≤ a) (α β : K) (lam : bounded_height_framework.D.analytic_growth_bounds K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam).coeff i = 0 := by
  refine linear_operator_coeff_vanishes hG α β lam (not_lt.mp fun h => ?_)
  have eval_rename_sum_inr_eq_aeval_map : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at eval_rename_sum_inr_eq_aeval_map
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem eval_of_linear_operator (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) (α β : K)
    (lam : bounded_height_framework.D.analytic_growth_bounds K) :
    alg_hom_option_elim (bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam) = C (C α) * alg_hom_option_elim (bounded_height_framework.D.monomial_weight 0 G) +
      C (C β) * formal_derivative_x (alg_hom_option_elim G) +
        C (aeval_delta_to_polynomial lam) * derivative (alg_hom_option_elim G) := by
  rw [← pderiv1_eq, derivative_commutes_root_height_bound_homogenization]
  simp [bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3, alg_hom_option_elim, aeval_delta_to_polynomial, Polynomial.map_add, Polynomial.map_mul]

theorem witt_vector_to_polynomial_lift {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : main_hypothesis_structure_root_height_bound_homogenization p K a N index_type_a_index_type_construction C0) :
    ∃ b : K[X][X], setup_conditions_root_height_bound_homogenization p a N (alg_hom_option_elim (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))) b
      (aeval_C0_to_bivariate C0)
      (aeval_delta_to_polynomial (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))
        (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.h_frobenius_lift
  set G := index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom) with h_zero
  have hF := hd.monic_homog_deg_cond
  have hm := dehomogenize_monic hF
  have total_coeff_degree := dehomogenize_natDegree_eq_root_height_bound_homogenization hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := resultant_homogeneous hF (derivative_coeff_weighted_homogeneous hF)
    fun i hi => derivative_coeff_vanishes_high_degree hF hi
  have hΦ := resultant_homogeneous hF
    (linear_operator_coeff_weighted_homogeneous hF ha α β hd.homogeneous_bound)
    fun i hi => linear_operator_coeff_vanishes_high_degree hF ha α β lam hi
  have hnorm : aeval_delta_to_polynomial (bounded_height_framework.D.project_x G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (alg_hom_option_elim G) (derivative (alg_hom_option_elim G))) := by
    rw [derivative_commutes_root_height_bound_homogenization]
    exact norm_commutes_with_ring_hom_multivariate_polynomial_homogeneous (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_degree_bound_22 : (aeval_delta_to_polynomial (bounded_height_framework.D.project_x G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [homogeneous_dehomogenize_natDegree_eq hD hL.eval_lift_zmod_approx]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨subresultant_correction_term _ hm, ha, hN2, hm, total_coeff_degree, weighted_homogeneous_eval_root_height_bound_homogenization hF,
    irreducible_of_hG_condition hF hd.irreducible, hnorm, h_degree_bound_22,
    correction_term_weighted_homogeneous hm total_coeff_degree (by omega) (weighted_homogeneous_eval_root_height_bound_homogenization hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact norm_minus_correction_div_by_G _ hm
  · convert weighted_homogeneous_eval_three_var hL.mem_implies_is_weighted_homogeneous using 1; push_cast; ring
  · have h1 : aeval_C0_to_bivariate (MvPolynomial.pderiv 1 (eval_G_at_X1 G)) =
        derivative (alg_hom_option_elim G) := by
      rw [← derivative_trivariate_eq_pderiv1, eq_root_height_bound_homogenization]
    have h2 := eq_root_height_bound_homogenization G
    have h3 : aeval_C0_to_bivariate (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [aeval_C0_to_bivariate]
    rw [derivative_trivariate_eq_pderiv1, hL.pderiv_j_c0 1, map_commutes_root_height_bound_homogenization, ← h_zero]
    simp only [aeval_C0_to_bivariate] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : aeval_C0_to_bivariate (MvPolynomial.pderiv 2 (eval_G_at_X1 G)) =
        formal_derivative_x (alg_hom_option_elim G) := by
      rw [← eq_pderiv2, eq_root_height_bound_homogenization]
    have h2 := eq_root_height_bound_homogenization G
    have h3 : aeval_C0_to_bivariate (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [aeval_C0_to_bivariate]
    rw [eq_pderiv2, hL.pderiv_j_c0 2, map_commutes_root_height_bound_homogenization, ← h_zero]
    simp only [aeval_C0_to_bivariate] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, c_x_pow_p_minus_one]
  · refine ⟨C (aeval_delta_to_polynomial lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ diagonalize_cover_result => ?_⟩
    have key : AdjoinRoot.mk (alg_hom_option_elim G)
        ((C (aeval_delta_to_polynomial lam) - C (C ((a : K) * α)) * X) * derivative (alg_hom_option_elim G) +
          C (C β - C α * X) * formal_derivative_x (alg_hom_option_elim G)) =
        AdjoinRoot.mk (alg_hom_option_elim G) (alg_hom_option_elim (bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := euler_relation_mapped hF
      rw [eval_of_linear_operator]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : aeval_delta_to_polynomial (bounded_height_framework.D.project_x G (bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (alg_hom_option_elim G)
          (alg_hom_option_elim (bounded_height_framework.D.linear_combination_derivatives_root_height_bounds_3 G α β lam))) :=
      norm_commutes_with_ring_hom_multivariate_polynomial_homogeneous (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at diagonalize_cover_result
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at h_degree_bound_22
      omega
    have := hd.factorization_bound (homogenize_polynomial_root_height_bound_homogenization h.natDegree h) (divisibility_homogenize hD hΔ)
      (divisibility_homogenize hΦ diagonalize_cover_result)
    rwa [homogenize_totalDegree_eq_natDegree h0] at this

end multivariate_polynomial_homogeneous.heights_valuations_kahler
