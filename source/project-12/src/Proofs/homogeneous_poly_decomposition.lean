import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace shifted_polynomial_homogenization

def matrix_for_polynomial_substitution (al x0 x1 : ℤ) : Fin 4 → Fin 3 → ℤ :=
  ![![1, -al, x0], ![0, 1, x1], ![0, 0, 1], ![-1, al - 1, -(x0 + x1 + 1)]]

def eval_via_matrix_substitution (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (fun j : Fin 3 => linear_2 (matrix_for_polynomial_substitution al x0 x1) 1 (X 0) (X 1) j.castSucc) G

def parameter_q_positive {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem homogeneous_eval_scaling_rational {σ : Type} (G : MvPolynomial σ ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (r : ℚ) (v : σ → ℚ) : aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at total_coeff_degree
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← total_coeff_degree, Finsupp.sum]

theorem homogeneous_eval_scaling_general {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (r : K) (v : σ → K) :
    aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at total_coeff_degree
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← total_coeff_degree, Finsupp.sum]

theorem eval_int_cast_eq_aeval_homogeneous_poly_coefficient_bounds {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : K) = aeval (fun j => (r j : K)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem aeval_map_int_cast_id {σ K : Type} [Field K] [CharZero K] (G : MvPolynomial σ ℤ) (v : σ → K) :
    aeval v (map (Int.castRingHom ℚ) G) = aeval v G := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem homogeneous_poly_solution_decomposition {K : Type} [Field K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (al x0 x1 : ℤ) (s : Fin 4 → K) (hs : good_four_tuple s)
    (hsG : aeval (Fin.init s) G = 0) (hb : s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0) :
    (∀ j, ∑ i, matrix_for_polynomial_substitution al x0 x1 i j = 0) ∧
      (∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = linear_2 (matrix_for_polynomial_substitution al x0 x1) z x y) ∧
      (∀ i, s i = (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)) * linear_2 (matrix_for_polynomial_substitution al x0 x1) 1
        ((s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)))
        (s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))) i) ∧
      aeval ![(s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
        s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))] (eval_via_matrix_substitution G al x0 x1) = 0 := by
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  obtain ⟨A, hA⟩ : ∃ A, A = s 1 - x1 * s 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s 0 - x0 * s 2 + al * A := ⟨_, rfl⟩
  rw [← hA, ← hB] at hb ⊢
  have h0 : s 0 = B - al * A + x0 * s 2 := by rw [hB]; ring
  have h1 : s 1 = A + x1 * s 2 := by rw [hA]; ring
  have h3 : s 3 = -B + (al - 1) * A - (x0 + x1 + 1) * s 2 := by
    rw [hB, hA]; linear_combination hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [matrix_for_polynomial_substitution, Fin.sum_univ_four]
  · intro v boolean_component_weight
    have hv' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight
    refine ⟨v 0 - x0 * v 2 + al * (v 1 - x1 * v 2), v 1 - x1 * v 2, v 2, ?_⟩
    funext i
    fin_cases i <;> simp [linear_2, matrix_for_polynomial_substitution]
    linarith
  · intro i
    fin_cases i <;> simp only [linear_2, matrix_for_polynomial_substitution] <;> simp <;> field_simp <;>
      simp only [h0, h1, h3] <;> ring
  · unfold eval_via_matrix_substitution
    rw [aeval_eq_bind₁, aeval_bind₁]
    have existence_special_eigenvector : (fun j : Fin 3 => aeval ![A / B, s 2 / B]
        (linear_2 (matrix_for_polynomial_substitution al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc)) =
        fun j => B⁻¹ * Fin.init s j := by
      funext j
      fin_cases j <;> simp [linear_2, matrix_for_polynomial_substitution, Fin.init] <;> field_simp <;> simp only [h0, h1] <;> ring
    rw [existence_special_eigenvector, homogeneous_eval_scaling_general G e he, hsG, mul_zero]

theorem aeval_total_degree_bound_homogeneous_poly_coefficient_bounds {σ τ : Type} (G : MvPolynomial σ ℤ) (g : σ → MvPolynomial τ ℤ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) : (aeval g G).totalDegree ≤ G.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (d i) (hg i))

theorem eval_int_cast_eq_aeval_rat {σ : Type} (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : ℚ) = aeval (fun j => (r j : ℚ)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem restriction_nonzero_on_homogeneous (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0)
    (he : G.IsHomogeneous e) : (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  intro hD0
  apply hG
  have hF : (G * X 2).IsHomogeneous (e + 1) := he.mul (isHomogeneous_X _ _)
  have h0 : G * X 2 = 0 := by
    refine hF.eq_zero_of_forall_eval_eq_zero fun r => ?_
    rw [eval_mul, eval_X]
    by_cases hr : r 2 = 0
    · simp [hr]
    apply mul_eq_zero_of_left
    have hrq : (r 2 : ℚ) ≠ 0 := by exact_mod_cast hr
    have key : ((eval r G : ℤ) : ℚ) = (r 2 : ℚ) ^ e *
        aeval ![(r 0 : ℚ) / r 2, (r 1 : ℚ) / r 2]
          (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) := by
      rw [eval_int_cast_eq_aeval_rat, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁, ← homogeneous_eval_scaling_rational G e he]
      refine congrArg (fun f => aeval f G) ?_
      funext j
      fin_cases j <;> simp <;> field_simp
    rw [hD0, map_zero, mul_zero] at key
    exact_mod_cast key
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem sequence_term (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0) (he : G.IsHomogeneous e) :
    ∃ x0 x1 : ℤ, 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e ∧ eval ![x0, x1, 1] G ≠ 0 := by
  set D : MvPolynomial (Fin 2) ℤ := aeval ![X 0, X 1, 1] G with hd_def
  have hD : D ≠ 0 := restriction_nonzero_on_homogeneous G e hG he
  have h_sigma_eval_sub : D.totalDegree ≤ e := by
    refine (aeval_total_degree_bound_homogeneous_poly_coefficient_bounds G _ fun i => ?_).trans (by rw [he.totalDegree hG])
    fin_cases i <;> simp [totalDegree_X]
  obtain ⟨t, ht, htd⟩ := Finset.exists_mem_eq_sup D.support (support_nonempty.mpr hD)
    fun s => s.sum fun _ e => e
  have h_sum_bound_5 : D.totalDegree = Finsupp.degree t := htd
  obtain ⟨p, hpS, hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero D t
    (mem_support_iff.mp ht) h_sum_bound_5 (fun _ => Finset.Icc (0 : ℤ) e) fun i => by
      have h1 : t i ≤ D.totalDegree :=
        (monomial_le_degreeOf i ht).trans (degreeOf_le_totalDegree _ _)
      simp only [Int.card_Icc]
      omega
  refine ⟨p 0, p 1, (Finset.mem_Icc.mp (hpS 0)).1, (Finset.mem_Icc.mp (hpS 0)).2,
    (Finset.mem_Icc.mp (hpS 1)).1, (Finset.mem_Icc.mp (hpS 1)).2, ?_⟩
  have : eval p D = eval ![p 0, p 1, 1] G := by
    simp only [← aeval_eq_eval]
    rw [hd_def, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁]
    refine congrArg (fun f => aeval f G) ?_
    funext j
    fin_cases j <;> simp
  rwa [← this]

theorem nat_abs_coeff_sum_formula {σ : Type} (P : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : P.support ⊆ S) : parameter_q_positive P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem nat_abs_coeff_sum_triangle_ineq_homogeneous_poly_coefficient_bounds {σ : Type} (P Q : MvPolynomial σ ℤ) : parameter_q_positive (P + Q) ≤ parameter_q_positive P + parameter_q_positive Q := by
  classical
  rw [nat_abs_coeff_sum_formula (P + Q) (P.support ∪ Q.support) support_add,
    nat_abs_coeff_sum_formula P _ Finset.subset_union_left, nat_abs_coeff_sum_formula Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]; exact Int.natAbs_add_le _ _

theorem nat_abs_coeff_sum_finset_sum_ineq {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    parameter_q_positive (∑ i ∈ s, f i) ≤ ∑ i ∈ s, parameter_q_positive (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [parameter_q_positive]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_coeff_sum_triangle_ineq_homogeneous_poly_coefficient_bounds _ _).trans (by omega)

theorem nat_abs_coeff_sum_monomial_homogeneous_poly_coefficient_bounds {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : parameter_q_positive (monomial d a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [parameter_q_positive, ha]
  · simp [parameter_q_positive, support_monomial, ha]

theorem nat_abs_coeff_sum_mul_ineq {σ : Type} (P Q : MvPolynomial σ ℤ) : parameter_q_positive (P * Q) ≤ parameter_q_positive P * parameter_q_positive Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h, show parameter_q_positive P * parameter_q_positive Q =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs by
        rw [parameter_q_positive, parameter_q_positive, Finset.sum_mul_sum]]
  refine (nat_abs_coeff_sum_finset_sum_ineq _ _).trans (Finset.sum_le_sum fun a _ => (nat_abs_coeff_sum_finset_sum_ineq _ _).trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun b _ => by rw [nat_abs_coeff_sum_monomial_homogeneous_poly_coefficient_bounds, Int.natAbs_mul]

theorem nat_abs_coeff_sum_one_homogeneous_poly_coefficient_bounds {σ : Type} : parameter_q_positive (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', nat_abs_coeff_sum_monomial_homogeneous_poly_coefficient_bounds]; rfl

theorem nat_abs_coeff_sum_pow_ineq {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) : parameter_q_positive (P ^ n) ≤ parameter_q_positive P ^ n := by
  induction n with
  | zero => simp [nat_abs_coeff_sum_one_homogeneous_poly_coefficient_bounds]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (nat_abs_coeff_sum_mul_ineq _ _).trans (Nat.mul_le_mul_right _ ih)

theorem nat_abs_coeff_sum_finset_prod_ineq {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    parameter_q_positive (∏ i ∈ s, f i) ≤ ∏ i ∈ s, parameter_q_positive (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nat_abs_coeff_sum_one_homogeneous_poly_coefficient_bounds]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (nat_abs_coeff_sum_mul_ineq _ _).trans (Nat.mul_le_mul_left _ ih)

theorem aeval_coeff_sum_bound {σ τ : Type} (G : MvPolynomial σ ℤ) (e M : ℕ) (hG : G.totalDegree ≤ e)
    (hM : 1 ≤ M) (g : σ → MvPolynomial τ ℤ) (hg : ∀ i, parameter_q_positive (g i) ≤ M) :
    parameter_q_positive (aeval g G) ≤ parameter_q_positive G * M ^ e := by
  rw [aeval_def, eval₂_eq]
  refine (nat_abs_coeff_sum_finset_sum_ineq _ _).trans ?_
  rw [parameter_q_positive, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  refine (nat_abs_coeff_sum_mul_ineq _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [algebraMap_eq, ← monomial_zero', nat_abs_coeff_sum_monomial_homogeneous_poly_coefficient_bounds]
  · refine (nat_abs_coeff_sum_finset_prod_ineq _ _).trans ?_
    calc ∏ i ∈ d.support, parameter_q_positive (g i ^ d i) ≤ ∏ i ∈ d.support, M ^ d i :=
          Finset.prod_le_prod fun i _ => (nat_abs_coeff_sum_pow_ineq _ _).trans (Nat.pow_le_pow_left (hg i) _)
      _ = M ^ (d.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      _ ≤ M ^ e := Nat.pow_le_pow_right hM ((le_totalDegree hd).trans hG)

theorem poly_exp_bound_homogeneous_poly_coefficient_bounds (m : ℕ) : 3 * (m + 1) ^ 2 + 2 * m + 1 ≤ 2 ^ (2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by ring, pow_add]
    nlinarith

theorem int_mvpoly_total_degree {σ : Type} (n : ℤ) : ((n : MvPolynomial σ ℤ)).totalDegree = 0 := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, totalDegree_C]

theorem int_mvpoly_coeff_norm {σ : Type} (n : ℤ) : parameter_q_positive (n : MvPolynomial σ ℤ) = n.natAbs := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, ← monomial_zero', nat_abs_coeff_sum_monomial_homogeneous_poly_coefficient_bounds]

theorem var_mvpoly_coeff_norm {σ : Type} (i : σ) : parameter_q_positive (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, nat_abs_coeff_sum_monomial_homogeneous_poly_coefficient_bounds]; rfl

theorem linear_comb_degree_bound (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (linear_2 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).totalDegree ≤ 1 := by
  unfold linear_2
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [mul_one, int_mvpoly_total_degree]; omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [int_mvpoly_total_degree, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [int_mvpoly_total_degree, totalDegree_X]

theorem linear_comb_coeff_norm_bound (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    parameter_q_positive (linear_2 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i) ≤
      (c i 0).natAbs + (c i 1).natAbs + (c i 2).natAbs := by
  unfold linear_2
  refine (nat_abs_coeff_sum_triangle_ineq_homogeneous_poly_coefficient_bounds _ _).trans (Nat.add_le_add ((nat_abs_coeff_sum_triangle_ineq_homogeneous_poly_coefficient_bounds _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · rw [mul_one, int_mvpoly_coeff_norm]
  · refine (nat_abs_coeff_sum_mul_ineq _ _).trans ?_
    rw [int_mvpoly_coeff_norm, var_mvpoly_coeff_norm, mul_one]
  · refine (nat_abs_coeff_sum_mul_ineq _ _).trans ?_
    rw [int_mvpoly_coeff_norm, var_mvpoly_coeff_norm, mul_one]

theorem coefficient_sum_bound_homogeneous_poly_coefficient_bounds (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 4)
    (j : Fin 3) :
    |matrix_for_polynomial_substitution al x0 x1 i j| ≤ al + x0 + x1 + 1 := by
  fin_cases i <;> fin_cases j <;> simp [matrix_for_polynomial_substitution]
  all_goals first
    | linarith
    | (rw [abs_le]; constructor <;> linarith)

theorem coeff_norm_of_matrix_poly_bound (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 3) :
    ((parameter_q_positive (linear_2 (matrix_for_polynomial_substitution al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) : ℕ) : ℤ) ≤
      al + x0 + x1 + 1 := by
  refine (Nat.cast_le.mpr (linear_comb_coeff_norm_bound _ _)).trans ?_
  push_cast
  fin_cases i <;> simp [matrix_for_polynomial_substitution, abs_of_nonneg ha, abs_of_nonneg h0, abs_of_nonneg h1] <;> linarith

theorem size (m e : ℕ) (G : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e) (hem : e ≤ m)
    (hG : parameter_q_positive G ≤ 2 ^ (m * (m + 3))) (al x0 x1 : ℤ) (implies_hecke_eigenvec_and_sl2_triple_3 : 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2)
    (hx : 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e) :
    main_estimates_and_descent ((m + 3) ^ 3) (eval_via_matrix_substitution G al x0 x1) ∧
      ∀ i j, (matrix_for_polynomial_substitution al x0 x1 i j).natAbs ≤ 2 ^ ((m + 3) ^ 3) := by
  obtain ⟨ha0, imaginary_part_inequality⟩ := implies_hecke_eigenvec_and_sl2_triple_3
  obtain ⟨h0, h_result_5, h1, h_aeval_invariance⟩ := hx
  set M : ℕ := 3 * (m + 1) ^ 2 + 2 * m + 1 with matrix_def_proof
  have hsum : al + x0 + x1 + 1 ≤ (M : ℤ) := by
    have hr1_witness : (e : ℤ) ≤ m := by exact_mod_cast hem
    have hsq : ((e : ℤ) + 1) ^ 2 ≤ ((m : ℤ) + 1) ^ 2 := by nlinarith
    simp only [matrix_def_proof]
    push_cast
    linarith
  have hM2 : M ≤ 2 ^ (2 * m + 3) := poly_exp_bound_homogeneous_poly_coefficient_bounds m
  have hmono : 2 * m + 3 ≤ (m + 3) ^ 3 := by nlinarith
  have hM3 : M ≤ 2 ^ ((m + 3) ^ 3) := hM2.trans (Nat.pow_le_pow_right (by norm_num) hmono)
  have derivation_valuation_transfer_from_hypotheses : ∀ i j, (matrix_for_polynomial_substitution al x0 x1 i j).natAbs ≤ M := fun i j => by
    have := (coefficient_sum_bound_homogeneous_poly_coefficient_bounds al x0 x1 ha0 h0 h1 i j).trans hsum
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have find_spec_prop : G.totalDegree ≤ e := by
    by_cases h_min_spec : G = 0
    · simp [h_min_spec]
    · rw [he.totalDegree h_min_spec]
  have total_coeff_degree : (eval_via_matrix_substitution G al x0 x1).totalDegree ≤ e :=
    (aeval_total_degree_bound_homogeneous_poly_coefficient_bounds G _ fun i => linear_comb_degree_bound _ _).trans find_spec_prop
  refine ⟨⟨total_coeff_degree.trans (hem.trans (by nlinarith)), ?_⟩, fun i j => (derivation_valuation_transfer_from_hypotheses i j).trans hM3⟩
  change parameter_q_positive (eval_via_matrix_substitution G al x0 x1) ≤ _
  have height_bound_bilinear : ∀ i : Fin 3,
      parameter_q_positive (linear_2 (matrix_for_polynomial_substitution al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) ≤ M :=
    fun i => by exact_mod_cast (coeff_norm_of_matrix_poly_bound al x0 x1 ha0 h0 h1 i).trans hsum
  refine (aeval_coeff_sum_bound G e M find_spec_prop (by omega) _ height_bound_bilinear).trans ?_
  calc parameter_q_positive G * M ^ e ≤ 2 ^ (m * (m + 3)) * (2 ^ (2 * m + 3)) ^ m :=
        Nat.mul_le_mul hG ((Nat.pow_le_pow_right (by omega) hem).trans (Nat.pow_le_pow_left hM2 m))
    _ = 2 ^ (m * (m + 3) + (2 * m + 3) * m) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((m + 3) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def graded_to_univariate (σ R : Type) [CommRing R] :
    MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X

theorem graded_to_univariate_monomial {σ R : Type} [CommRing R] (u : σ →₀ ℕ) (a : R) :
    graded_to_univariate σ R (monomial u a) = Polynomial.monomial u.degree (monomial u a) := by
  rw [graded_to_univariate, aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq]
  simp only [mul_pow, Finsupp.prod_mul, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_mul, map_prod]
  simp only [map_pow]
  rw [Finsupp.degree_apply]
  ring

theorem graded_to_univariate_coeff {σ R : Type} [CommRing R] (F : MvPolynomial σ R) (m : ℕ) :
    (graded_to_univariate σ R F).coeff m = homogeneousComponent m F := by
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [graded_to_univariate_monomial, Polynomial.coeff_monomial]
    ext d
    rw [coeff_homogeneousComponent, coeff_monomial]
    by_cases hud : u = d
    · subst hud
      by_cases h : u.degree = m <;> simp [h]
    · by_cases h : u.degree = m <;> simp [h, hud, coeff_monomial]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

theorem divisor_of_homogeneous_is_homogeneous {σ R : Type} [CommRing R] [IsDomain R] {P H : MvPolynomial σ R}
    {n : ℕ} (hH : H ≠ 0) (hn : H.IsHomogeneous n) (hP : P ∣ H) : ∃ d, P.IsHomogeneous d := by
  obtain ⟨Q, rfl⟩ := hP
  have hfg : graded_to_univariate σ R P * graded_to_univariate σ R Q =
      Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    ext m : 1
    rw [graded_to_univariate_coeff, Polynomial.coeff_monomial, homogeneousComponent_of_mem hn]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  have hf : graded_to_univariate σ R P ≠ 0 := by
    intro h
    rw [h, zero_mul] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have hg : graded_to_univariate σ R Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have h1 := Polynomial.natDegree_mul hf hg
  rw [hfg, Polynomial.natDegree_monomial_eq _ hH] at h1
  have h2 := Polynomial.natTrailingDegree_mul hf hg
  rw [hfg, Polynomial.natTrailingDegree_monomial hH] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree (graded_to_univariate σ R P)
  have h4 := Polynomial.natTrailingDegree_le_natDegree (graded_to_univariate σ R Q)
  refine ⟨(graded_to_univariate σ R P).natDegree, fun u hu => ?_⟩
  have hc : (homogeneousComponent u.degree P).coeff u ≠ 0 := by
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact hu
  rw [← graded_to_univariate_coeff] at hc
  rw [show (Finsupp.weight 1) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
  · exact hc (by
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := graded_to_univariate σ R P)
        (by omega)]
      simp)
  · exact hc (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp)

theorem eval_int_to_rat_commute {σ : Type} (v : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (v i : ℚ)) (map (Int.castRingHom ℚ) P) = (eval v P : ℚ) := by
  rw [eval_map, eval, coe_eval₂Hom]
  have := eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) v P
  simp only [eq_intCast, RingHom.comp_id] at this
  exact this.symm

theorem rat_poly_with_int_coeffs_lifts {σ : Type} (P : MvPolynomial σ ℚ) (hP : ∀ a, ∃ z : ℤ, P.coeff a = z) :
    ∃ G : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) G = P := by
  have : P ∈ Set.range (map (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨a, -, rfl⟩ := hc
    obtain ⟨z, hz⟩ := hP a
    exact ⟨z, by simp [hz]⟩
  exact this

theorem irreducible_factor_of_homogeneous_vanishing {K : Type} [Field K] [CharZero K] (k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (boolean_component_weight : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ k ∧ aeval v G = 0 ∧
      (∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p) ∧
      map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H := by
  classical
  have hinj : Function.Injective (map (σ := Fin 3) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int _)
  set bounded_rational_scaling := map (Int.castRingHom ℚ) H with h_bounded_scaling_eq
  have h_scaling_ne_zero : bounded_rational_scaling ≠ 0 := fun h => hH (hinj (by rw [← h_bounded_scaling_eq, h, map_zero]))
  have h_is_homogeneous : bounded_rational_scaling.IsHomogeneous k := hk.map _
  have h_val_pos : aeval v bounded_rational_scaling = 0 := by
    rw [h_bounded_scaling_eq, aeval_map_int_cast_id, boolean_component_weight]
  obtain ⟨F, h_weight_le, h_f⟩ : ∃ F ∈ UniqueFactorizationMonoid.factors bounded_rational_scaling, aeval v F = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h_scaling_ne_zero
    have h := congrArg (aeval v) hu
    rw [map_mul, h_val_pos, map_multiset_prod] at h
    have hu0 : aeval v (u : MvPolynomial (Fin 3) ℚ) ≠ 0 := (u.isUnit.map (aeval v)).ne_zero
    have h' := (mul_eq_zero.mp h).resolve_right hu0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h'
    obtain ⟨F, hF, hF0⟩ := h'
    exact ⟨F, hF, hF0⟩
  have h_irreducible_ef := UniqueFactorizationMonoid.irreducible_of_factor F h_weight_le
  have h_dvd := UniqueFactorizationMonoid.dvd_of_mem_factors h_weight_le
  have hF0 : F ≠ 0 := h_irreducible_ef.ne_zero
  obtain ⟨e, factorization_eq_3⟩ := divisor_of_homogeneous_is_homogeneous h_scaling_ne_zero h_is_homogeneous h_dvd
  have h_div_le : e ≤ k := by
    obtain ⟨Q, hQ⟩ := h_dvd
    have h_log_height_nonneg_2 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact h_scaling_ne_zero hQ
    have := totalDegree_mul_of_isDomain hF0 h_log_height_nonneg_2
    rw [← hQ, h_is_homogeneous.totalDegree h_scaling_ne_zero, factorization_eq_3.totalDegree hF0] at this
    omega
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have htd : F.totalDegree = 0 := by rw [factorization_eq_3.totalDegree hF0, he0]
    rw [totalDegree_eq_zero_iff_eq_C] at htd
    rw [htd, aeval_C] at h_f
    have hc0 : F.coeff 0 = 0 := (algebraMap ℚ K).injective (h_f.trans (map_zero _).symm)
    rw [hc0, C_0] at htd
    exact hF0 htd
  set D : ℕ := ∏ a ∈ F.support, (F.coeff a).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD, Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => (F.coeff a).den_nz
  obtain ⟨quaternion_complex_linear_matrix, h_min_spec⟩ := rat_poly_with_int_coeffs_lifts (C (D : ℚ) * F) (fun a => by
    rw [coeff_C_mul]
    by_cases haF : a ∈ F.support
    · obtain ⟨t, ht⟩ : (F.coeff a).den ∣ D := Finset.dvd_prod_of_mem _ haF
      refine ⟨(F.coeff a).num * t, ?_⟩
      rw [ht]
      push_cast
      rw [← Rat.mul_den_eq_num (F.coeff a)]
      ring
    · rw [notMem_support_iff.mp haF, mul_zero]
      exact ⟨0, by simp⟩)
  have h_g0_ne_zero : quaternion_complex_linear_matrix ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_min_spec
    exact mul_ne_zero ((isUnit_iff_ne_zero.mpr hD0).map C).ne_zero hF0 h_min_spec.symm
  set g : ℤ := quaternion_complex_linear_matrix.support.gcd quaternion_complex_linear_matrix.coeff with g_def_2
  have hg : ∀ a, g ∣ quaternion_complex_linear_matrix.coeff a := by
    intro a
    by_cases ha : a ∈ quaternion_complex_linear_matrix.support
    · exact Finset.gcd_dvd ha
    · rw [notMem_support_iff.mp ha]
      exact dvd_zero _
  have hg0 : g ≠ 0 := by
    rw [g_def_2, Ne, Finset.gcd_eq_zero_iff]
    intro h
    apply h_g0_ne_zero
    ext a
    by_cases ha : a ∈ quaternion_complex_linear_matrix.support
    · simpa using h a ha
    · simpa using notMem_support_iff.mp ha
  obtain ⟨G, hG⟩ := rat_poly_with_int_coeffs_lifts (C ((g : ℚ)⁻¹) * map (Int.castRingHom ℚ) quaternion_complex_linear_matrix) (fun a => by
    obtain ⟨t, ht⟩ := hg a
    refine ⟨t, ?_⟩
    rw [coeff_C_mul, coeff_map, ht]
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    simp only [eq_intCast, Int.cast_mul]
    field_simp)
  have h_continuous_on_2 : ∀ a, quaternion_complex_linear_matrix.coeff a = g * G.coeff a := by
    intro a
    have h := congrArg (fun P => P.coeff a) hG
    simp only [coeff_map, coeff_C_mul, eq_intCast] at h
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    have h2 : ((quaternion_complex_linear_matrix.coeff a : ℤ) : ℚ) = (g * G.coeff a : ℤ) := by
      push_cast
      rw [h]
      field_simp
    exact_mod_cast h2
  set c : ℚ := (g : ℚ)⁻¹ * D with hc
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero (by exact_mod_cast hg0)) hD0
  have h_option_equiv_eq : map (Int.castRingHom ℚ) G = C c * F := by
    rw [hG, h_min_spec, ← mul_assoc, ← C_mul]
  have h_unit_cofactor : IsUnit (C c : MvPolynomial (Fin 3) ℚ) := (isUnit_iff_ne_zero.mpr hc0).map C
  refine ⟨G, e, ?_, ?_, he1, h_div_le, ?_, ?_, ?_⟩
  · rw [h_option_equiv_eq, irreducible_isUnit_mul h_unit_cofactor]
    exact h_irreducible_ef
  · apply IsHomogeneous.of_map (RingHom.injective_int (Int.castRingHom ℚ))
    rw [h_option_equiv_eq]
    exact factorization_eq_3.C_mul c
  · rw [← aeval_map_int_cast_id, h_option_equiv_eq, map_mul, h_f, mul_zero]
  · intro p hp
    have hpg : p * g ∣ g := by
      rw [g_def_2]
      refine Finset.dvd_gcd fun a _ => ?_
      rw [h_continuous_on_2 a, mul_comm p g]
      exact mul_dvd_mul_left g (hp a)
    have : p ∣ 1 := by
      rw [← mul_dvd_mul_iff_right hg0, one_mul]
      exact hpg
    exact isUnit_of_dvd_one this
  · rw [h_option_equiv_eq]
    exact h_unit_cofactor.mul_left_dvd.mpr h_dvd

theorem natAbs_coeff_eq_norm_complex_coeff (p : Polynomial ℤ) (i : ℕ) :
    ((p.coeff i).natAbs : ℝ) = ‖(p.map (Int.castRingHom ℂ)).coeff i‖ := by
  rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

theorem mahler_measure_le_coeff_sum (h : Polynomial ℤ) :
    (h.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ∑ i ∈ h.support, ((h.coeff i).natAbs : ℝ) := by
  refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans_eq ?_
  rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ (RingHom.injective_int _)]
  exact Finset.sum_congr rfl fun i _ => (natAbs_coeff_eq_norm_complex_coeff h i).symm

theorem primitive_divisor_coeff_sum_bound (g h : Polynomial ℤ) (hg : g.IsPrimitive) (hh : h ≠ 0)
    (hd : g.map (Int.castRingHom ℚ) ∣ h.map (Int.castRingHom ℚ)) :
    ∑ i ∈ g.support, (g.coeff i).natAbs ≤
      2 ^ h.natDegree * ∑ i ∈ h.support, (h.coeff i).natAbs := by
  have hd' : g.map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := by
    simpa [algebraMap_int_eq] using hd
  have hgh : g ∣ h := hg.dvd_of_fraction_map_dvd_fraction_map hd'
  have total_coeff_degree : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh hh
  obtain ⟨q, rfl⟩ := hgh
  have hq : q ≠ 0 := by rintro rfl; exact hh (by simp)
  set M := ((g * q).map (Int.castRingHom ℂ)).mahlerMeasure with hM
  have omega1_relation : 0 ≤ M := Polynomial.mahlerMeasure_nonneg _
  have find_spec_prop : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have h_deg : ∀ i, ((g.coeff i).natAbs : ℝ) ≤ (g.natDegree.choose i : ℝ) * M := by
    intro i
    rw [natAbs_coeff_eq_norm_complex_coeff, ← find_spec_prop, hM, Polynomial.map_mul]
    exact Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i _ _
      (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  have hsub : g.support ⊆ Finset.range (g.natDegree + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  have key : (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ)) ≤
      (2 : ℝ) ^ (g * q).natDegree * ∑ i ∈ (g * q).support, (((g * q).coeff i).natAbs : ℝ) := by
    calc (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ))
        ≤ ∑ i ∈ Finset.range (g.natDegree + 1), ((g.coeff i).natAbs : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), (g.natDegree.choose i : ℝ) * M :=
          Finset.sum_le_sum fun i _ => h_deg i
      _ = (2 : ℝ) ^ g.natDegree * M := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose g.natDegree
      _ ≤ (2 : ℝ) ^ (g * q).natDegree * M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) total_coeff_degree) omega1_relation
      _ ≤ _ := mul_le_mul_of_nonneg_left (mahler_measure_le_coeff_sum _) (by positivity)
  exact_mod_cast key

theorem aeval_three_var_to_univariate (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P =
      ∑ a ∈ P.support, Polynomial.monomial (a 1 + (m + 1) * a 2) (P.coeff a) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  change algebraMap ℤ (Polynomial ℤ) (P.coeff a) *
    (1 ^ a 0 * Polynomial.X ^ a 1 * (Polynomial.X ^ (m + 1)) ^ a 2) = _
  rw [one_pow, one_mul, ← pow_mul, pow_add, Polynomial.algebraMap_eq]

theorem homogeneous_degree_sum_homogeneous_poly_coefficient_bounds (P : MvPolynomial (Fin 3) ℤ) (d : ℕ) (hP : P.IsHomogeneous d)
    (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) : a 0 + a 1 + a 2 = d := by
  have h := hP (MvPolynomial.mem_support_iff.mp ha)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h

theorem exponent_tuple_injective (m d : ℕ) (hdm : d ≤ m) (a b : Fin 3 →₀ ℕ) (ha : a 0 + a 1 + a 2 = d)
    (hb : b 0 + b 1 + b 2 = d) (h : a 1 + (m + 1) * a 2 = b 1 + (m + 1) * b 2) : a = b := by
  have h2 : a 2 = b 2 := by
    have h' := congrArg (· / (m + 1)) h
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.add_mul_div_left _ _ (Nat.succ_pos m),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h'
    simpa using h'
  rw [h2] at h
  have h1 : a 1 = b 1 := Nat.add_right_cancel h
  ext i
  fin_cases i
  · show a 0 = b 0
    omega
  · exact h1
  · exact h2

theorem coeff_of_aeval_homogeneous (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) :
    (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff
      (a 1 + (m + 1) * a 2) = P.coeff a := by
  rw [aeval_three_var_to_univariate, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [if_neg]
    intro h
    exact hba (exponent_tuple_injective m d hdm b a (homogeneous_degree_sum_homogeneous_poly_coefficient_bounds P d hP b hb)
      (homogeneous_degree_sum_homogeneous_poly_coefficient_bounds P d hP a ha) h)
  · intro h
    exact absurd ha h

theorem coeff_abs_sum_equals_sum_abs_coeffs_after_substitution (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) :
    ∑ i ∈ (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support,
      ((aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff i).natAbs =
      parameter_q_positive P := by
  set f : (Fin 3 →₀ ℕ) → ℕ := fun a => a 1 + (m + 1) * a 2 with hf
  have hsub : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support ⊆
      P.support.image f := by
    intro i hi
    by_contra hni
    apply (Polynomial.mem_support_iff.mp hi)
    rw [aeval_three_var_to_univariate, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_monomial, if_neg]
    intro h
    exact hni (Finset.mem_image.mpr ⟨b, hb, h⟩)
  rw [Finset.sum_subset hsub fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi]; rfl]
  rw [Finset.sum_image fun a ha b hb h => exponent_tuple_injective m d hdm a b (homogeneous_degree_sum_homogeneous_poly_coefficient_bounds P d hP a ha)
    (homogeneous_degree_sum_homogeneous_poly_coefficient_bounds P d hP b hb) h]
  unfold parameter_q_positive
  exact Finset.sum_congr rfl fun a ha => by rw [coeff_of_aeval_homogeneous m d hdm P hP a ha]

theorem aeval_commutes_with_int_to_rat (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℚ), Polynomial.X, Polynomial.X ^ (m + 1)]
        (map (Int.castRingHom ℚ) P) =
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).map
        (Int.castRingHom ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp, Polynomial.map_mul]
    fin_cases i <;> simp


theorem height_bound_for_divisible_homogeneous (m e k : ℕ) (G H : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e)
    (hk : H.IsHomogeneous k) (final_assembly_result : k ≤ m) (hH : H ≠ 0)
    (hG : ∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p)
    (hd : map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H) :
    parameter_q_positive G ≤ 2 ^ (m * (m + 1)) * parameter_q_positive H := by
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    have h2 := hG 2 (by simp)
    simp [Int.isUnit_iff] at h2
  have hinj : Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial (Fin 3) ℤ → _) :=
    map_injective _ Int.cast_injective
  have subgroup_index_finite : map (Int.castRingHom ℚ) G ≠ 0 := fun h => h_min_spec (hinj (by rw [h, map_zero]))
  have h_log_height_bound_7 : map (Int.castRingHom ℚ) H ≠ 0 := fun h => hH (hinj (by rw [h, map_zero]))
  have h_div_le : e ≤ k := by
    obtain ⟨Q, hQ⟩ := hd
    have h_log_height_nonneg_2 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact h_log_height_bound_7 hQ
    have h := congrArg totalDegree hQ
    rw [totalDegree_mul_of_isDomain subgroup_index_finite h_log_height_nonneg_2, (hk.map _).totalDegree h_log_height_bound_7,
      (he.map _).totalDegree subgroup_index_finite] at h
    omega
  have hem : e ≤ m := h_div_le.trans final_assembly_result
  have hprim :
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    refine hG r fun a => ?_
    by_cases ha : a ∈ G.support
    · rw [← coeff_of_aeval_homogeneous m e hem G he a ha]
      exact hr _
    · rw [MvPolynomial.mem_support_iff, not_not] at ha
      rw [ha]
      exact dvd_zero r
  have h_alg_indep_apply : aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H ≠ 0 := by
    obtain ⟨a, ha0⟩ := ne_zero_iff.mp hH
    have ha : a ∈ H.support := MvPolynomial.mem_support_iff.mpr ha0
    intro h0
    have h := coeff_of_aeval_homogeneous m k final_assembly_result H hk a ha
    rw [h0, Polynomial.coeff_zero] at h
    exact ha0 h.symm
  have hdvd : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).map
      (Int.castRingHom ℚ) ∣
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).map
        (Int.castRingHom ℚ) := by
    rw [← aeval_commutes_with_int_to_rat, ← aeval_commutes_with_int_to_rat]
    exact map_dvd _ hd
  have total_coeff_degree : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).natDegree ≤
      m * (m + 1) := by
    rw [aeval_three_var_to_univariate]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have h := homogeneous_degree_sum_homogeneous_poly_coefficient_bounds H k hk a ha
    nlinarith
  have hB := primitive_divisor_coeff_sum_bound _ _ hprim h_alg_indep_apply hdvd
  rw [coeff_abs_sum_equals_sum_abs_coeffs_after_substitution m e hem G he, coeff_abs_sum_equals_sum_abs_coeffs_after_substitution m k final_assembly_result H hk] at hB
  exact hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) total_coeff_degree))

theorem exists_irreducible_factor_height_bound {K : Type} [Field K] [CharZero K] (m k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (hb : main_estimates_and_descent m H)
    (boolean_component_weight : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ m ∧ aeval v G = 0 ∧ parameter_q_positive G ≤ 2 ^ (m * (m + 3)) := by
  obtain ⟨G, e, hirr, he, he1, h_div_le, h_v_maps_to_a, hprim, hdvd⟩ := irreducible_factor_of_homogeneous_vanishing k H v hH hk boolean_component_weight
  have final_assembly_result : k ≤ m := by
    have h := hb.1
    rwa [hk.totalDegree hH] at h
  refine ⟨G, e, hirr, he, he1, h_div_le.trans final_assembly_result, h_v_maps_to_a, ?_⟩
  have h1 := height_bound_for_divisible_homogeneous m e k G H he hk final_assembly_result hH hprim hdvd
  have h2 : parameter_q_positive H ≤ 2 ^ m := hb.2
  calc parameter_q_positive G ≤ 2 ^ (m * (m + 1)) * parameter_q_positive H := h1
    _ ≤ 2 ^ (m * (m + 1)) * 2 ^ m := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (m * (m + 1) + m) := by rw [pow_add]
    _ ≤ 2 ^ (m * (m + 3)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def embed_two_to_three_exponents (d : ℕ) (a : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d - (a 0 + a 1), a 0, a 1]

theorem embed_two_to_three_degree (d : ℕ) (a : Fin 2 →₀ ℕ) (h : a 0 + a 1 ≤ d) :
    (embed_two_to_three_exponents d a).degree = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp only [embed_two_to_three_exponents, Finsupp.coe_equivFunOnFinite_symm]
  simp
  omega

theorem aeval_monomial_embed (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℚ) :
    (aeval ![1, X 0, X 1] (monomial (embed_two_to_three_exponents d a) c) : MvPolynomial (Fin 2) ℚ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [embed_two_to_three_exponents, algebraMap_eq]

theorem lift_two_var_to_homogeneous_three_var (P : MvPolynomial (Fin 2) ℚ) :
    ∃ Q : MvPolynomial (Fin 3) ℚ, Q.IsHomogeneous P.totalDegree ∧
      (aeval ![1, X 0, X 1] Q : MvPolynomial (Fin 2) ℚ) = P := by
  refine ⟨∑ a ∈ P.support, monomial (embed_two_to_three_exponents P.totalDegree a) (P.coeff a), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
    refine embed_two_to_three_degree _ _ ?_
    have h := le_totalDegree ha
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  · rw [map_sum]
    simp_rw [aeval_monomial_embed]
    exact (as_sum P).symm

theorem aeval_equals_eval_one_finSucc (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      Polynomial.eval 1 (finSuccEquiv ℚ 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, aeval_X]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · rw [finSuccEquiv_X_succ]
      simp only [Polynomial.eval_C, Matrix.cons_val_succ]
      congr 1
      fin_cases j <;> rfl

theorem natDegree_le_degree_of_homogeneous_homogeneous_poly_coefficient_bounds (P : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e) :
    (finSuccEquiv ℚ 2 P).natDegree ≤ e := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree P 0).trans hP.totalDegree_le

theorem aeval_dehomogenization_as_sum (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      ∑ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
        (finSuccEquiv ℚ 2 P).coeff i := by
  rw [aeval_equals_eval_one_finSucc, Polynomial.eval_eq_sum_range]
  simp

theorem homogeneous_component_of_dehomogenization (P : MvPolynomial (Fin 3) ℚ) (e k : ℕ) (hP : P.IsHomogeneous e)
    (hk : k ≤ e) :
    homogeneousComponent (e - k) (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      (finSuccEquiv ℚ 2 P).coeff k := by
  have hn := natDegree_le_degree_of_homogeneous_homogeneous_poly_coefficient_bounds P e hP
  rw [aeval_dehomogenization_as_sum, map_sum]
  have h : ∀ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
      homogeneousComponent (e - k) ((finSuccEquiv ℚ 2 P).coeff i) =
        if k = i then (finSuccEquiv ℚ 2 P).coeff i else 0 := by
    intro i hi
    have hi' : i ≤ e := by rw [Finset.mem_range] at hi; omega
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hP.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)))]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki, show e - k ≠ e - i by omega]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hk'
  · rfl
  · rw [Finset.mem_range, not_lt] at hk'
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem dehomogenization_injective_on_homogeneous (P Q : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e)
    (hQ : Q.IsHomogeneous e)
    (h : (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) = aeval ![1, X 0, X 1] Q) :
    P = Q := by
  apply (finSuccEquiv ℚ 2).injective
  ext1 k
  by_cases hk : k ≤ e
  · rw [← homogeneous_component_of_dehomogenization P e k hP hk, ← homogeneous_component_of_dehomogenization Q e k hQ hk, h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_le_degree_of_homogeneous_homogeneous_poly_coefficient_bounds P e hP).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_le_degree_of_homogeneous_homogeneous_poly_coefficient_bounds Q e hQ).trans_lt (by omega))]

theorem totalDegree_dehomogenization_of_homogeneous (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (he : G.IsHomogeneous e)
    (hX : ¬ X 0 ∣ G) :
    (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ).totalDegree = e := by
  apply le_antisymm
  · rw [aeval_dehomogenization_as_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' : i ≤ e := by
      have := natDegree_le_degree_of_homogeneous_homogeneous_poly_coefficient_bounds G e he
      rw [Finset.mem_range] at hi
      omega
    exact ((he.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)).totalDegree_le).trans
      (Nat.sub_le e i)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 := homogeneous_component_of_dehomogenization G e 0 he (Nat.zero_le e)
    rw [Nat.sub_zero, homogeneousComponent_eq_zero _ _ hlt] at h0
    apply hX
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0.symm
    refine ⟨(finSuccEquiv ℚ 2).symm q, ?_⟩
    apply (finSuccEquiv ℚ 2).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, hq]

theorem irreducible_dehomogenization (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hirr : Irreducible G)
    (he : G.IsHomogeneous e) (hX : ¬ X 0 ∣ G) :
    Irreducible (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) := by
  have hD := totalDegree_dehomogenization_of_homogeneous G e he hX
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    exact hX (dvd_zero _)
  have hD0 : (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h =>
    h_min_spec (dehomogenization_injective_on_homogeneous G 0 e he (isHomogeneous_zero _ _ _) (by rw [h, map_zero]))
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨r, hr, norm_quotient_ge_one⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have he0 : e = 0 := by rw [← hD, norm_quotient_ge_one, totalDegree_C]
    subst he0
    have galois_equivariance : G = C r :=
      dehomogenization_injective_on_homogeneous G (C r) 0 he (isHomogeneous_C (σ := Fin 3) r) (by rw [norm_quotient_ge_one]; simp)
    rw [galois_equivariance] at hirr
    exact hirr.not_isUnit (hr.map C)
  · have h_poly_coeff_nonneg : A ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, zero_mul])
    have hB0 : B ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, mul_zero])
    obtain ⟨A', hA', homogeneous_comp⟩ := lift_two_var_to_homogeneous_three_var A
    obtain ⟨B', hB', h_lifted_poly⟩ := lift_two_var_to_homogeneous_three_var B
    have H_product_rule : (A' * B').IsHomogeneous e := by
      rw [← hD, hAB, totalDegree_mul_of_isDomain h_poly_coeff_nonneg hB0]
      exact hA'.mul hB'
    have hG' : G = A' * B' := dehomogenization_injective_on_homogeneous G (A' * B') e he H_product_rule (by
      rw [map_mul, homogeneous_comp, h_lifted_poly]
      exact hAB)
    rcases hirr.isUnit_or_isUnit hG' with h | h
    · left
      rw [← homogeneous_comp]
      exact h.map _
    · right
      rw [← h_lifted_poly]
      exact h.map _

theorem shear_map_commutes_with_int_cast (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    map (Int.castRingHom ℚ) (eval_via_matrix_substitution G al x0 x1) =
      aeval ![(1 : MvPolynomial (Fin 2) ℚ), X 0, X 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) := by
  unfold eval_via_matrix_substitution
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X]
    congr 1
    fin_cases i <;> (simp [linear_2, matrix_for_polynomial_substitution]; try ring)

theorem shear_forward_inverse_comp (al x0 x1 : ℤ) :
    (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem shear_inverse_forward_comp (al x0 x1 : ℤ) :
    (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem shear_substitution_is_homogeneous_degree_one (al x0 x1 : ℤ) (i : Fin 3) :
    ((![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((isHomogeneous_X ℚ 0).sub (isHomogeneous_C_mul_X _ 1)).add (isHomogeneous_C_mul_X _ 2)
  · exact (isHomogeneous_X ℚ 1).add (isHomogeneous_C_mul_X _ 2)
  · exact isHomogeneous_X ℚ 2

theorem eval_shear_at_origin (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    eval ![(0 : ℚ), 0, 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
      ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; push_cast; ring
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X, eval_X]
    push_cast
    congr 1
    fin_cases i <;> simp

theorem irreducible_after_shear (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (al x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (map (Int.castRingHom ℚ) (eval_via_matrix_substitution G al x0 x1)) := by
  let E := AlgEquiv.ofAlgHom _ _ (shear_forward_inverse_comp al x0 x1) (shear_inverse_forward_comp al x0 x1)
  have hF : Irreducible (E (map (Int.castRingHom ℚ) G)) := (MulEquiv.irreducible_iff E).mpr hirr
  have factorization_eq_3 := (he.map (Int.castRingHom ℚ)).aeval _ (shear_substitution_is_homogeneous_degree_one al x0 x1)
  rw [one_mul] at factorization_eq_3
  rw [shear_map_commutes_with_int_cast]
  refine irreducible_dehomogenization _ e hF factorization_eq_3 ?_
  rintro ⟨Q, hQ⟩
  have h0 := congrArg (eval ![(0 : ℚ), 0, 1]) hQ
  change eval ![(0 : ℚ), 0, 1] (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2,
    X 1 + C (x1 : ℚ) * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
    eval ![(0 : ℚ), 0, 1] (X 0 * Q) at h0
  rw [eval_shear_at_origin, map_mul, eval_X] at h0
  simp at h0
  exact hc h0

theorem degree_bound_product_homogeneous_poly_coefficient_bounds {σ : Type} (Q R : MvPolynomial σ ℤ) (n m : ℕ)
    (hQ : ∀ d ∈ Q.support, d.degree < n) (hR : R.totalDegree ≤ m) :
    ∀ d ∈ (Q * R).support, d.degree < n + m := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul Q R hd)
  have hb' : b.degree ≤ m := le_trans (le_of_eq rfl) ((le_totalDegree hb).trans hR)
  rw [map_add]
  exact Nat.add_lt_add_of_lt_of_le (hQ a ha) hb'

theorem degree_bound_sum {σ : Type} (P Q : MvPolynomial σ ℤ) (n : ℕ)
    (hP : ∀ d ∈ P.support, d.degree < n) (hQ : ∀ d ∈ Q.support, d.degree < n) :
    ∀ d ∈ (P + Q).support, d.degree < n := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  exacts [hP d h, hQ d h]

theorem degree_bound_finite_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, d.degree < n) :
    ∀ d ∈ (∑ i ∈ s, f i).support, d.degree < n := by
  classical
  intro d hd
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf i hi d hd'

theorem degree_bound_product_difference {σ ι : Type} (s : Finset ι) (a b : ι → MvPolynomial σ ℤ)
    (k : ι → ℕ) (hab : ∀ i ∈ s, ∀ d ∈ (a i - b i).support, d.degree < k i)
    (ha : ∀ i ∈ s, (a i).totalDegree ≤ k i) (hb : ∀ i ∈ s, (b i).totalDegree ≤ k i) :
    ∀ d ∈ (∏ i ∈ s, a i - ∏ i ∈ s, b i).support, d.degree < ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hs := Finset.mem_insert_self i s
    have hsub : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have e1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + (∏ j ∈ s, a j - ∏ j ∈ s, b j) * b i := by ring
    rw [e1]
    refine degree_bound_sum _ _ _ (degree_bound_product_homogeneous_poly_coefficient_bounds _ _ _ _ (hab i hs) ?_) ?_
    · exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j hj => ha j (hsub j hj))
    · rw [add_comm]
      exact degree_bound_product_homogeneous_poly_coefficient_bounds _ _ _ _ (ih (fun j hj => hab j (hsub j hj))
        (fun j hj => ha j (hsub j hj)) (fun j hj => hb j (hsub j hj))) (hb i hs)

theorem support_degree_bound_of_linear_diff_pow {σ : Type} (a b : MvPolynomial σ ℤ) (n : ℕ)
    (hab : ∀ d ∈ (a - b).support, d.degree < 1) (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 1) : ∀ d ∈ (a ^ n - b ^ n).support, d.degree < n := by
  have h := degree_bound_product_difference (Finset.range n) (fun _ => a) (fun _ => b) (fun _ => 1)
    (fun _ _ => hab) (fun _ _ => ha) (fun _ _ => hb)
  simpa using h

theorem support_degree_bound_of_homogeneous_aeval_diff {σ τ : Type} (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (a b : σ → MvPolynomial τ ℤ)
    (hab : ∀ i, ∀ d ∈ (a i - b i).support, d.degree < 1)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1) :
    ∀ d ∈ (aeval a G - aeval b G).support, d.degree < e := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine degree_bound_finite_sum _ _ _ fun c hc => ?_
  rw [← mul_sub, mul_comm]
  have hce : c.degree = e := (he.degree_eq_sum_deg_support hc).symm
  have house_pow_le_pow_house : ∀ (p : MvPolynomial τ ℤ) (n : ℕ), p.totalDegree ≤ 1 → (p ^ n).totalDegree ≤ n :=
    fun p n hp => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n hp)
  have h := degree_bound_product_homogeneous_poly_coefficient_bounds _ (algebraMap ℤ (MvPolynomial τ ℤ) (G.coeff c)) _ 0
    (degree_bound_product_difference c.support (fun i => a i ^ c i) (fun i => b i ^ c i) (fun i => c i)
      (fun i _ => support_degree_bound_of_linear_diff_pow _ _ _ (hab i) (ha i) (hb i))
      (fun i _ => house_pow_le_pow_house _ _ (ha i)) (fun i _ => house_pow_le_pow_house _ _ (hb i)))
    (by rw [algebraMap_eq, totalDegree_C])
  rw [add_zero, ← Finsupp.degree_apply, hce] at h
  exact h

theorem degree_zero_is_homogeneous_one (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (linear_2 c 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).IsHomogeneous 1 := by
  unfold linear_2
  rw [mul_zero, zero_add, ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 1),
    ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 2)]
  exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem degree_one_minus_zero_support_bound (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    ∀ d ∈ (linear_2 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i -
      linear_2 c 0 (X 0) (X 1) i).support, d.degree < 1 := by
  have h : linear_2 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i - linear_2 c 0 (X 0) (X 1) i =
      C (c i 0) := by
    unfold linear_2
    rw [eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ)]
    ring
  rw [h]
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_C] at hd
  split_ifs at hd with h0
  · subst h0; simp
  · exact absurd rfl hd

theorem aeval_aeval_composition_homogeneous_poly_coefficient_bounds {σ τ S : Type} [CommSemiring S] [Algebra ℤ S] (f : τ → S)
    (g : σ → MvPolynomial τ ℤ) (φ : MvPolynomial σ ℤ) :
    aeval f (aeval g φ) = aeval (fun i => aeval f (g i)) φ := by
  rw [aeval_eq_bind₁ g, aeval_bind₁]

theorem fin2_degree_eq_single (e : ℕ) (d : Fin 2 →₀ ℕ) (hd : d.degree = e)
    (h : d 0 = 0 ∨ d 1 = e) : d = Finsupp.single 1 e := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  ext i
  fin_cases i <;> simp <;> omega

theorem homogeneous_aeval_natdegree_and_leading_coeff (L : MvPolynomial (Fin 2) ℤ) (e : ℕ) (hL : L.IsHomogeneous e) :
    (aeval ![1, Polynomial.X] L : Polynomial ℚ).natDegree ≤ e ∧
      (aeval ![1, Polynomial.X] L : Polynomial ℚ).coeff e = ((eval ![0, 1] L : ℤ) : ℚ) := by
  classical
  have hsum : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      ∑ d ∈ L.support, Polynomial.C ((L.coeff d : ℤ) : ℚ) * Polynomial.X ^ d 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two]
  have total_coeff_degree : ∀ d ∈ L.support, d.degree = e := fun d hd =>
    (hL.degree_eq_sum_deg_support hd).symm
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval ![0, 1] L = L.coeff (Finsupp.single 1 e) := by
    rw [eval_eq']
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp [Fin.prod_univ_two]
    · intro b hb kernel_nonzero_3
      have h0 : b 0 ≠ 0 := fun h0 => kernel_nonzero_3 (fin2_degree_eq_single e b (total_coeff_degree b hb) (Or.inl h0))
      simp [Fin.prod_univ_two, zero_pow h0]
    · intro hn
      rw [notMem_support_iff.mp hn, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finsupp.le_degree 1 d
    rwa [total_coeff_degree d hd] at this
  · rw [hsum, Polynomial.finsetSum_coeff, homogeneous_form_eval_diophantine_approximation_main_2]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp
    · intro b hb kernel_nonzero_3
      split_ifs with h
      · exact absurd (fin2_degree_eq_single e b (total_coeff_degree b hb) (Or.inr h.symm)) kernel_nonzero_3
      · rfl
    · intro hn
      simp [notMem_support_iff.mp hn]


theorem dehomogenized_homogeneous_degree_and_eval (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e) (al x0 x1 : ℤ)
    (hc : eval ![x0, x1, 1] G ≠ 0) :
    (eval_via_matrix_substitution G al x0 x1).totalDegree = e ∧
      top (eval_via_matrix_substitution G al x0 x1) = aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G ∧
      (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ).natDegree =
        e := by
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨L, hessian_def⟩ : ∃ L, L = aeval (fun j : Fin 3 =>
      linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc) G := ⟨_, rfl⟩
  have h_l_bound : L.IsHomogeneous e := by
    rw [hessian_def]
    simpa using he.aeval _ (fun j => degree_zero_is_homogeneous_one (matrix_for_polynomial_substitution al x0 x1) j.castSucc)
  have ideal_restriction_norm_bound : ∀ d ∈ (eval_via_matrix_substitution G al x0 x1 - L).support, d.degree < e := by
    rw [hessian_def]
    exact support_degree_bound_of_homogeneous_aeval_diff G e he _ _ (fun i => degree_one_minus_zero_support_bound _ _)
      (fun i => linear_comb_degree_bound _ _) (fun i => (degree_zero_is_homogeneous_one _ _).totalDegree_le)
  have hcomp : homogeneousComponent e (eval_via_matrix_substitution G al x0 x1) = L := by
    have h : eval_via_matrix_substitution G al x0 x1 = L + (eval_via_matrix_substitution G al x0 x1 - L) := by ring
    rw [h, map_add, homogeneousComponent_eq_self h_l_bound,
      homogeneousComponent_eq_zero' e _ fun d hd => (ideal_restriction_norm_bound d hd).ne, add_zero]
  have complex_sign_to_zmod2 : eval ![0, 1] L = eval ![x0, x1, 1] G := by
    have hk : ∀ {σ : Type} (f : σ → ℤ) (p : MvPolynomial σ ℤ), eval f p = aeval f p :=
      fun f p => by rw [aeval_eq_eval₂Hom, Algebra.algebraMap_self]; rfl
    rw [hk, hk, hessian_def, aeval_aeval_composition_homogeneous_poly_coefficient_bounds]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [linear_2, matrix_for_polynomial_substitution]
  have l_pos : L ≠ 0 := by
    rintro rfl
    rw [map_zero] at complex_sign_to_zmod2
    exact hc complex_sign_to_zmod2.symm
  have h_sum_bound_5 : (eval_via_matrix_substitution G al x0 x1).totalDegree = e := by
    refine le_antisymm ?_ ?_
    · exact (aeval_total_degree_bound_homogeneous_poly_coefficient_bounds G _ fun i => linear_comb_degree_bound _ _).trans
        (he.totalDegree h_min_spec).le
    · by_contra h
      have h0 := homogeneousComponent_eq_zero e _ (not_le.mp h)
      rw [hcomp] at h0
      exact l_pos h0
  have hT : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
    rw [hessian_def, aeval_aeval_composition_homogeneous_poly_coefficient_bounds]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [linear_2, matrix_for_polynomial_substitution] <;> ring
  refine ⟨h_sum_bound_5, ?_, ?_⟩
  · unfold top
    rw [h_sum_bound_5, hcomp, hT]
  · rw [← hT]
    have h := homogeneous_aeval_natdegree_and_leading_coeff L e h_l_bound
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h.1 ?_
    rw [h.2, complex_sign_to_zmod2]
    exact_mod_cast hc

theorem linear_polynomial_natdegree_and_coeff {R : Type} [CommRing R] (c d : R) :
    (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).natDegree ≤ 1 ∧
      (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).coeff 1 = d := by
  constructor
  · rw [add_comm]; exact Polynomial.natDegree_linear_le
  · simp [Polynomial.coeff_C]

theorem product_linear_polynomials_natdegree_and_leading_coeff {R : Type} [CommRing R] (c d : Fin 3 → R) (m : Fin 3 →₀ ℕ) :
    (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree ≤
        m 0 + m 1 + m 2 ∧
      (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff
        (m 0 + m 1 + m 2) = ∏ i, d i ^ m i := by
  have hd : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree
      ≤ m i := fun i =>
    (Polynomial.natDegree_pow_le_of_le (m i) (linear_polynomial_natdegree_and_coeff (c i) (d i)).1).trans (by simp)
  have hc : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff (m i)
      = d i ^ m i := fun i => by
    have h := Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_polynomial_natdegree_and_coeff (c i) (d i)).1
    rwa [mul_one, (linear_polynomial_natdegree_and_coeff (c i) (d i)).2] at h
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have height_zero_one_bound := Polynomial.natDegree_mul_le.trans (add_le_add (hd 0) (hd 1))
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add height_zero_one_bound (hd 2)), ?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le height_zero_one_bound (hd 2),
    Polynomial.coeff_mul_add_eq_of_natDegree_le (hd 0) (hd 1), hc, hc, hc]

theorem coeff_natdegree_bound_product (p q : Polynomial (Polynomial ℚ)) (n k : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ k) :
    ∀ i, ((p * q).coeff i).natDegree ≤ n + k := by
  intro i
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
    Polynomial.natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem coeff_natdegree_bound_power (p : Polynomial (Polynomial ℚ)) (n : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ k i, ((p ^ k).coeff i).natDegree ≤ k * n := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, zero_mul, Nat.le_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro i
    rw [pow_succ]
    exact (coeff_natdegree_bound_product _ _ _ _ ih hp i).trans (Nat.succ_mul k n).ge

theorem coeff_natdegree_bound_linear_bivariate (c d : Polynomial ℚ) (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 1) :
    ∀ i, ((Polynomial.C c + Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
  intro i
  have h1 : ((Polynomial.C c).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C]; split_ifs <;> simp [hc]
  have h2 : ((Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C_mul_X]; split_ifs <;> simp [hd]
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

theorem coeff_natdegree_bound_product_linear_bivariate (c d : Fin 3 → Polynomial ℚ) (hc : ∀ j, (c j).natDegree ≤ 1)
    (hd : ∀ j, (d j).natDegree ≤ 1) (m : Fin 3 →₀ ℕ) (i : ℕ) :
    ((∏ j, (Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) ^ m j).coeff i).natDegree
      ≤ m 0 + m 1 + m 2 := by
  have h := fun j => coeff_natdegree_bound_power _ 1 (coeff_natdegree_bound_linear_bivariate (c j) (d j) (hc j) (hd j)) (m j)
  rw [Fin.prod_univ_three]
  simpa using coeff_natdegree_bound_product _ _ _ _ (coeff_natdegree_bound_product _ _ _ _ (h 0) (h 1)) (h 2) i

theorem aeval_linear_substitution_degree_and_coeff_homogeneous_poly_coefficient_bounds (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (c d : Fin 3 → Polynomial ℚ) :
    (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).natDegree ≤ e ∧
      (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).coeff e = aeval d G ∧
      ((∀ j, (c j).natDegree ≤ 1) → (∀ j, (d j).natDegree ≤ 1) →
        ∀ i, ((aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
          Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) := by
  have hsum : ∀ m ∈ G.support, m 0 + m 1 + m 2 = e := fun m hm => by
    have h := he (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hz : ∀ z : ℤ, algebraMap ℤ (Polynomial (Polynomial ℚ)) z =
      Polynomial.C (algebraMap ℤ (Polynomial ℚ) z) := fun z => by simp
  have norm_nonneg_z : ∀ z : ℤ, (algebraMap ℤ (Polynomial ℚ) z).natDegree = 0 := fun z => by simp
  rw [aeval_def, eval₂_eq', aeval_def, eval₂_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_, fun hc hd i => ?_⟩
  · rw [hz]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (((product_linear_polynomials_natdegree_and_leading_coeff c d m).1).trans (hsum m hm).le)
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul, ← hsum m hm, (product_linear_polynomials_natdegree_and_leading_coeff c d m).2]
  · rw [Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [norm_nonneg_z, zero_add, ← hsum m hm]
    exact coeff_natdegree_bound_product_linear_bivariate c d hc hd m i

theorem irreducible_dehomogenized_polynomial (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) := by
  set quotient_Galois_by_subgroup := map (Int.castRingHom ℚ) G with h_g_bound
  set w : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![C (x0 : ℚ) * X 2 - X 1, X 0 + C (x1 : ℚ) * X 2, X 2] with hw
  let φ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    AlgEquiv.ofAlgHom (aeval w) (aeval ![X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2 - X 0, X 2])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
  have hF : Irreducible (aeval w quotient_Galois_by_subgroup) := (MulEquiv.irreducible_iff φ).mpr hirr
  have hw1 : ∀ i, (w i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_X _ _)
    · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X _ _
  have h_f_prop : (aeval w quotient_Galois_by_subgroup).IsHomogeneous e := by
    simpa using (he.map (Int.castRingHom ℚ)).aeval w hw1
  have homogeneous_form_eval_diophantine_approximation_main_2 : (eval ![(0 : ℚ), 0, 1]).comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ))) = (Int.castRingHom ℚ).comp (eval ![x0, x1, 1]) :=
    ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [hw])
  have hX : ¬ X 0 ∣ aeval w quotient_Galois_by_subgroup := by
    rintro ⟨q, hq⟩
    have h := RingHom.congr_fun homogeneous_form_eval_diophantine_approximation_main_2 G
    change (eval ![(0 : ℚ), 0, 1]) (aeval w quotient_Galois_by_subgroup) =
      (Int.castRingHom ℚ) (eval ![x0, x1, 1] G) at h
    rw [hq, eval_mul, eval_X] at h
    simp at h
    exact hc (by exact_mod_cast h.symm)
  have hQ := irreducible_dehomogenization (aeval w quotient_Galois_by_subgroup) e hF h_f_prop hX
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (aeval (R := ℚ) (![Polynomial.C Polynomial.X, Polynomial.X] :
      Fin 2 → Polynomial (Polynomial ℚ))).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (C : ℚ →+* MvPolynomial (Fin 2) ℚ) (X 0)) (X 1)
  let ψ : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ) :=
    RingEquiv.ofRingHom f g
      (Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun q => by simp [f, g]) (by simp [f, g]))
        (by simp [f, g]))
      (ringHom_ext (fun r => by simp [f, g]) (fun i => by fin_cases i <;> simp [f, g]))
  have key : f.comp ((aeval ![1, X 0, X 1]).toRingHom.comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ)))) = (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
        Polynomial.X - Polynomial.C Polynomial.X,
        1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X]).toRingHom :=
    ringHom_ext (fun r => by simp [f]) (fun i => by fin_cases i <;> simp [f, hw])
  have h := (MulEquiv.irreducible_iff ψ).mpr hQ
  have h2 : ψ (aeval ![1, X 0, X 1] (aeval w quotient_Galois_by_subgroup)) = aeval ![Polynomial.C (Polynomial.C
      (x0 : ℚ)) * Polynomial.X - Polynomial.C Polynomial.X,
      1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] G :=
    RingHom.congr_fun key G
  rwa [h2] at h

theorem substitution_preserves_irreducibility_degree_leading_coeff (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).natDegree = e ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).leadingCoeff =
        Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) ∧
      (∀ i, ((aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) ∧
      ∀ al : ℤ, (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).map (Polynomial.evalRingHom (al : ℚ)) =
        aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
          1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
  have h_irr_dehomog := irreducible_dehomogenized_polynomial G e hirr he x0 x1 hc
  set v : Fin 3 → Polynomial (Polynomial ℚ) := ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
    Polynomial.X - Polynomial.C Polynomial.X,
    1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] with v_def_x
  set c : Fin 3 → Polynomial ℚ := ![-Polynomial.X, 1, 0] with h_c_def_4
  set d : Fin 3 → Polynomial ℚ := ![Polynomial.C (x0 : ℚ), Polynomial.C (x1 : ℚ), 1]
    with h_diff_def
  have boolean_component_weight : v = fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X := by
    funext j
    fin_cases j <;> simp [v_def_x, h_c_def_4, h_diff_def] <;> ring
  have d_hyp : aeval d G = Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
    have key : (aeval d).toRingHom = (Polynomial.C : ℚ →+* Polynomial ℚ).comp
        ((Int.castRingHom ℚ).comp (eval ![x0, x1, 1])) :=
      ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [h_diff_def])
    exact RingHom.congr_fun key G
  obtain ⟨h1, h2, h3⟩ := aeval_linear_substitution_degree_and_coeff_homogeneous_poly_coefficient_bounds G e he c d
  rw [← boolean_component_weight] at h1 h2 h3
  have kernel_nonzero_3 : (aeval v G).coeff e ≠ 0 := by
    rw [h2, d_hyp, Ne, Polynomial.C_eq_zero]
    exact_mod_cast hc
  have total_coeff_degree : (aeval v G).natDegree = e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 kernel_nonzero_3
  refine ⟨h_irr_dehomog, total_coeff_degree, ?_, h3 (fun j => by fin_cases j <;> simp [h_c_def_4])
    (fun j => by fin_cases j <;> simp [h_diff_def]), fun al => ?_⟩
  · rw [Polynomial.leadingCoeff, total_coeff_degree, h2, d_hyp]
  · have key : (Polynomial.mapRingHom (Polynomial.evalRingHom (al : ℚ))).comp
        (aeval v).toRingHom = (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X -
          Polynomial.C (al : ℚ), 1 + Polynomial.C (x1 : ℚ) * Polynomial.X,
          Polynomial.X]).toRingHom :=
      ringHom_ext (R := ℤ) (fun r => by simp) (fun i => by fin_cases i <;> simp [v_def_x])
    exact RingHom.congr_fun key G

theorem matrix_det_degree_bound_homogeneous_poly_coefficient_bounds {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (d : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * d := by simp

theorem separable_iff_resultant_nonzero {K : Type} [Field K] [CharZero K] (f : Polynomial K) (e : ℕ)
    (he : 1 ≤ e) (hf : f.natDegree = e) :
    f.Separable ↔ Polynomial.resultant f (Polynomial.derivative f) e (e - 1) ≠ 0 := by
  have h1 : (Polynomial.derivative f).natDegree = e - 1 := by
    rw [Polynomial.natDegree_derivative, hf]
  have key : Polynomial.resultant f (Polynomial.derivative f) e (e - 1) =
      Polynomial.resultant f (Polynomial.derivative f) := by
    rw [h1, hf]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  rw [key, Ne, Polynomial.resultant_eq_zero_iff, Polynomial.separable_def]
  constructor
  · rintro hs ⟨_, hn⟩
    exact hn hs
  · intro h
    by_contra hn
    exact h ⟨Or.inl rational_in_zmultiples_implies_zero, hn⟩

theorem finite_bad_set_for_separability (P : Polynomial (Polynomial ℚ)) (e : ℕ) (c : ℚ) (hc : c ≠ 0)
    (hirr : Irreducible P) (total_coeff_degree : P.natDegree = e) (he : 1 ≤ e)
    (hlc : P.leadingCoeff = Polynomial.C c) (co_intertwining : ∀ i, (P.coeff i).natDegree ≤ e) :
    ∃ B : Finset ℚ, B.card ≤ 2 * e ^ 2 ∧
      ∀ a ∉ B, (P.map (Polynomial.evalRingHom a)).Separable := by
  classical
  set R := Polynomial.resultant P (Polynomial.derivative P) e (e - 1) with hR
  have hprim : P.IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h := hr P.natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr hc.isUnit)
  have h_irreducible_2 : Irreducible (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial ℚ)) hprim).mp hirr
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) :=
    IsFractionRing.injective _ _
  have degree_map_preserved : (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, total_coeff_degree]
  have hRK : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) R ≠ 0 := by
    rw [hR, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map]
    exact (separable_iff_resultant_nonzero _ e he degree_map_preserved).mp h_irreducible_2.separable
  have r_nonneg : R ≠ 0 := fun h => hRK (by rw [h, map_zero])
  have h_p_divides : ∀ i j, ((Polynomial.sylvester P (Polynomial.derivative P) e (e - 1)) i j).natDegree
      ≤ e := by
    intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2 : ((↑(↑i - ↑j₁ : ℕ) : Polynomial ℚ) + 1).natDegree = 0 := by
          rw [← Nat.cast_succ, Polynomial.natDegree_natCast]
        rw [h2, add_zero]
        exact co_intertwining _
      · simp
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact co_intertwining _
      · simp
  have h_sign_order_bounds : R.natDegree ≤ 2 * e ^ 2 := by
    have h1 : R.natDegree ≤ (e + (e - 1)) * e := matrix_det_degree_bound_homogeneous_poly_coefficient_bounds _ e h_p_divides
    have h2 : e + (e - 1) ≤ 2 * e := by omega
    calc R.natDegree ≤ (e + (e - 1)) * e := h1
      _ ≤ 2 * e * e := Nat.mul_le_mul_right _ h2
      _ = 2 * e ^ 2 := by ring
  refine ⟨R.roots.toFinset, ?_, fun a ha => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans h_sign_order_bounds)
  · have h_main_apply : R.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots r_nonneg]
      exact h0
    have h_leading_coeff_ne_zero : Polynomial.evalRingHom a P.leadingCoeff ≠ 0 := by
      rw [hlc, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact hc
    have h_minpoly_degree_lt : (P.map (Polynomial.evalRingHom a)).natDegree = e := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h_leading_coeff_ne_zero, total_coeff_degree]
    rw [separable_iff_resultant_nonzero _ e he h_minpoly_degree_lt, Polynomial.derivative_map,
      Polynomial.resultant_map_map, Polynomial.coe_evalRingHom]
    exact h_main_apply

theorem ring_hom_commutes_with_aeval_homogeneous_poly_coefficient_bounds {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) (f : Fin 3 → A) (G : MvPolynomial (Fin 3) ℤ) :
    φ (aeval f G) = aeval (fun j => φ (f j)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

theorem X0_divides_F_minus_substitution (F : MvPolynomial (Fin 3) ℚ) :
    X 0 ∣ F - aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) F := by
  set z : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, X 1, X 2] with hz
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, show p * X i - aeval z p * z i =
      (p - aeval z p) * X i + aeval z p * (X i - z i) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i <;> simp [hz]

theorem irreducible_aeval_contradiction {K : Type} [Field K] [CharZero K] (F : MvPolynomial (Fin 3) ℚ)
    (hF : Irreducible F) (v : Fin 3 → K) (boolean_component_weight : aeval v F = 0)
    (f g : Fin 3 → MvPolynomial (Fin 3) ℚ) (hfg : ∀ j, aeval g (f j) = X j)
    (hz : aeval (fun j => aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j)) F = 0)
    (hl : aeval v (g 0) ≠ 0)
    (h_last_bound : eval 0 (g 0) = 0) : False := by
  have fiber_product_construction : aeval g (aeval f F) = F := by
    rw [comp_aeval_apply, show (fun j => aeval g (f j)) = X from funext hfg, aeval_X_left_apply]
  have hz' : aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (aeval f F) = 0 := by
    rw [comp_aeval_apply]; exact hz
  obtain ⟨U, hU⟩ : X 0 ∣ aeval f F := by
    have := X0_divides_F_minus_substitution (aeval f F)
    rwa [hz', sub_zero] at this
  have h_main_7 : F = g 0 * aeval g U := by rw [← fiber_product_construction, hU, map_mul, aeval_X]
  rcases hF.isUnit_or_isUnit h_main_7 with h | h
  · have := h.map (eval 0)
    rw [h_last_bound] at this
    exact not_isUnit_zero this
  · have h2 := (h.map (aeval v)).ne_zero
    rw [h_main_7, map_mul] at boolean_component_weight
    exact mul_ne_zero hl h2 boolean_component_weight

theorem homogeneous_linear_substitution_vanishing (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G = 0) :
    aeval (fun j => C (p j) * X 1 + C (q j) * X 2 : Fin 3 → MvPolynomial (Fin 3) ℚ) G = 0 := by
  set K : MvPolynomial (Fin 3) ℚ := aeval (fun j => C (p j) * X 1 + C (q j) * X 2) G with hK
  have h0 : K * X 1 = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y 1 = 0
    · rw [hy, mul_zero]
    · apply mul_eq_zero_of_left
      have h1 : eval y K = aeval (fun j => y 1 * (p j + q j * (y 2 / y 1))) G := by
        rw [hK, ring_hom_commutes_with_aeval_homogeneous_poly_coefficient_bounds]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp only [map_add, map_mul, eval_C, eval_X]
        field_simp
      have h2 : aeval (fun j => p j + q j * (y 2 / y 1)) G = 0 := by
        have := congrArg (Polynomial.evalRingHom (y 2 / y 1)) hQ
        rw [ring_hom_commutes_with_aeval_homogeneous_poly_coefficient_bounds, map_zero] at this
        rw [← this]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp
      rw [h1, homogeneous_eval_scaling_rational G e he, h2, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem irreducible_homogeneous_nonvanishing_under_substitution {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (v : Fin 3 → K)
    (boolean_component_weight : aeval v G = 0) (p q : Fin 3 → ℚ) (f g : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hfg : ∀ j, aeval g (f j) = X j)
    (hpq : ∀ j, aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j) =
      C (p j) * X 1 + C (q j) * X 2)
    (hl : aeval v (g 0) ≠ 0) (h_last_bound : eval 0 (g 0) = 0) :
    aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0 := by
  intro hQ
  refine irreducible_aeval_contradiction _ hirr v ?_ f g hfg ?_ hl h_last_bound
  · rw [aeval_map_int_cast_id]; exact boolean_component_weight
  · rw [← algebraMap_int_eq, aeval_map_algebraMap]
    simp_rw [hpq]
    exact homogeneous_linear_substitution_vanishing G e he p q hQ

theorem aeval_degree_bound_from_total_degree (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G.totalDegree ≤ e)
    (f : Fin 3 → Polynomial ℚ) (hf : ∀ j, (f j).natDegree ≤ 1) : (aeval f G).natDegree ≤ e := by
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast (algebraMap ℤ (Polynomial ℚ)), Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d j) (hf j))).trans ?_)
  refine le_trans ?_ ((le_totalDegree hd).trans hG)
  rw [Finsupp.sum]

theorem finite_integer_roots_bound (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ B : Finset ℤ, B.card ≤ Q.natDegree ∧ ∀ al : ℤ, al ∉ B → Q.eval (al : ℚ) ≠ 0 := by
  refine ⟨Q.roots.toFinset.image Int.floor, ?_, fun al implies_hecke_eigenvec_and_sl2_triple_3 h0 => implies_hecke_eigenvec_and_sl2_triple_3 ?_⟩
  · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' Q))
  · refine Finset.mem_image.mpr ⟨al, ?_, Int.floor_intCast al⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact h0

theorem polynomial_coprime_with_nonzero_constant (P : Polynomial ℚ) (c : ℚ) (hc : c ≠ 0) : IsCoprime P (Polynomial.C c) :=
  ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc,
    Polynomial.C_1]⟩

theorem coprime_linear_polynomial_nonroot (P : Polynomial ℚ) (u w : ℚ) (hw : w ≠ 0) (h : P.eval (-u / w) ≠ 0) :
    IsCoprime P (Polynomial.C u + Polynomial.C w * Polynomial.X) := by
  have hw' : w * (-u / w) = -u := by field_simp
  have he : Polynomial.C u + Polynomial.C w * Polynomial.X =
      Polynomial.C w * (Polynomial.X - Polynomial.C (-u / w)) := by
    rw [mul_sub, ← Polynomial.C_mul, hw', Polynomial.C_neg]
    ring
  rw [he]
  refine IsCoprime.mul_right (polynomial_coprime_with_nonzero_constant P w hw) ?_
  refine ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
  rw [Polynomial.dvd_iff_isRoot]
  exact h

theorem coprime_specialization_with_finite_exceptional_set (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (i : Fin 4) (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0)
    (u w : ℤ → ℚ) (hw : ∀ al, w al ≠ 0)
    (h_linear_map_2 : ∀ al : ℤ, linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X i =
      Polynomial.C (u al) + Polynomial.C (w al) * Polynomial.X)
    (existence_special_eigenvector : ∀ (al : ℤ) (j : Fin 3), Polynomial.eval (-u al / w al)
      (![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] j) = p j + q j * al) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X i) := by
  refine ⟨_, hQ, aeval_degree_bound_from_total_degree G e he.totalDegree_le _ fun j => ?_, fun al implies_hecke_eigenvec_and_sl2_triple_3 => ?_⟩
  · rw [add_comm]
    exact Polynomial.natDegree_linear_le
  · rw [h_linear_map_2]
    refine coprime_linear_polynomial_nonroot _ _ _ (hw al) ?_
    rw [← Polynomial.coe_evalRingHom, ring_hom_commutes_with_aeval_homogeneous_poly_coefficient_bounds]
    rw [← Polynomial.coe_evalRingHom, ring_hom_commutes_with_aeval_homogeneous_poly_coefficient_bounds] at implies_hecke_eigenvec_and_sl2_triple_3
    convert implies_hecke_eigenvec_and_sl2_triple_3 using 3
    funext j
    rw [Polynomial.coe_evalRingHom, existence_special_eigenvector]
    simp

theorem coprime_specialization_v2_nonzero {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (boolean_component_weight : aeval v G = 0) (global_presentation_existence_conjecture_trivial : v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X 2) := by
  refine coprime_specialization_with_finite_exceptional_set G e he x0 x1 2 ![0, 1, 0] ![-1, 0, 0] ?_ (fun _ => 0) (fun _ => 1)
    (fun _ => one_ne_zero) (fun al => ?_) (fun al j => ?_)
  · refine irreducible_homogeneous_nonvanishing_under_substitution G e hirr he v boolean_component_weight _ _ ![-X 2, X 1, X 0] ![X 2, X 1, -X 0] (fun j => ?_)
      (fun j => ?_) (by simpa using global_presentation_existence_conjecture_trivial) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [linear_2, matrix_for_polynomial_substitution] <;> ring)
  · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem coprime_specialization_v1_nonzero {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (boolean_component_weight : aeval v G = 0) (hv1 : v 1 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X 1) := by
  by_cases hx : x1 = 0
  · refine ⟨1, one_ne_zero, by simp, fun al _ => ?_⟩
    have : linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X 1 = Polynomial.C (1 : ℚ) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [linear_2, matrix_for_polynomial_substitution] <;> ring)
    rw [this]
    exact polynomial_coprime_with_nonzero_constant _ 1 one_ne_zero
  · have hx' : (x1 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine coprime_specialization_with_finite_exceptional_set G e he x0       x1 1 ![-(x0 : ℚ) / x1, 0, -1 / x1] ![-1, 0, 0] ?_
      (fun _ => 1) (fun _ => x1) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine irreducible_homogeneous_nonvanishing_under_substitution G e hirr      he v boolean_component_weight _ _
        ![C (-(x0 : ℚ) / x1) * X 1 - X 2, X 0, C (-1 / (x1 : ℚ)) * X 1]
        ![X 1, C (-(x1 : ℚ)) * X 2, C (x0 : ℚ) * X 2 - X 0] (fun j => ?_) (fun j => ?_)
        (by simpa using hv1) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [linear_2, matrix_for_polynomial_substitution] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem coprime_existence_v0_nonzero {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (boolean_component_weight : aeval v G = 0) (cons_le_sum_pairs : v 0 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X 0) := by
  by_cases hx : x0 = 0
  · refine ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using he1, fun al implies_hecke_eigenvec_and_sl2_triple_3 => ?_⟩
    have : linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X 0 = Polynomial.C (-(al : ℚ)) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [linear_2, matrix_for_polynomial_substitution] <;> ring)
    rw [this]
    exact polynomial_coprime_with_nonzero_constant _ _ (by simpa using implies_hecke_eigenvec_and_sl2_triple_3)
  · have hx' : (x0 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine coprime_specialization_with_finite_exceptional_set G e he x0       x1 0 ![0, 1, 0] ![0, (x1 : ℚ) / x0, 1 / x0] ?_
      (fun al => -(al : ℚ)) (fun _ => x0) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine irreducible_homogeneous_nonvanishing_under_substitution G e hirr      he v boolean_component_weight _ _
        ![X 0, X 1 + C ((x1 : ℚ) / x0) * X 2, C (1 / (x0 : ℚ)) * X 2]
        ![X 0, X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2] (fun j => ?_) (fun j => ?_)
        (by simpa using cons_le_sum_pairs) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [linear_2, matrix_for_polynomial_substitution] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem coprime_existence_sum_nonzero {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (v : Fin 3 → K) (boolean_component_weight : aeval v G = 0)
    (h_projection : v 0 + v 1 + v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X 3) := by
  have hm : ((x0 : ℚ) + x1 + 1) ≠ 0 := by
    have : (0 : ℚ) ≤ x0 := by exact_mod_cast h0
    have : (0 : ℚ) ≤ x1 := by exact_mod_cast h1
    linarith
  have hm' : -((x0 : ℚ) + x1 + 1) ≠ 0 := neg_ne_zero.mpr hm
  refine coprime_specialization_with_finite_exceptional_set G e he x0 x1 3
    ![-(x0 : ℚ) / (x0 + x1 + 1), 1 - x1 / (x0 + x1 + 1), -1 / (x0 + x1 + 1)]
    ![(x0 : ℚ) / (x0 + x1 + 1) - 1, x1 / (x0 + x1 + 1), 1 / (x0 + x1 + 1)] ?_
    (fun al => (al : ℚ) - 1) (fun _ => -((x0 : ℚ) + x1 + 1)) (fun _ => hm') (fun al => ?_)
    (fun al j => ?_)
  · refine irreducible_homogeneous_nonvanishing_under_substitution G e hirr he v boolean_component_weight _ _
      ![X 0 + C (-(x0 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x0 : ℚ) / (x0 + x1 + 1) - 1) * X 2,
        C (1 - (x1 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x1 : ℚ) / (x0 + x1 + 1)) * X 2,
        C (-1 / ((x0 : ℚ) + x1 + 1)) * X 1 + C (1 / ((x0 : ℚ) + x1 + 1)) * X 2]
      ![X 0 + X 1 + X 2, X 1 - C (x1 : ℚ) * X 2, X 1 + C ((x0 : ℚ) + 1) * X 2]
      (fun j => ?_) (fun j => ?_) (by simpa using h_projection) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [linear_2, matrix_for_polynomial_substitution] <;> ring)
  · rw [neg_div_neg_eq]
    fin_cases j <;> (simp <;> field_simp <;> ring)

theorem linear_combination_nonvanishing_small_exceptional_set {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) (s : Fin 4 → K)
    (hs : good_four_tuple s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 1 ∧ ∀ al : ℤ, al ∉ B →
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 := by
  set Q : Polynomial K := Polynomial.C (s 1 - x1 * s 2) * Polynomial.X +
    Polynomial.C (s 0 - x0 * s 2) with q_zero_eq
  have hQ : Q ≠ 0 := by
    intro hQ
    have ha := congrArg (Polynomial.eval 0) hQ
    have hb := congrArg (Polynomial.eval 1) hQ
    simp only [q_zero_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at ha hb
    rw [ha, add_zero] at hb
    have hs0 : s 0 = x0 * s 2 := by linear_combination ha
    have hs1 : s 1 = x1 * s 2 := by linear_combination hb
    have key : aeval (Fin.init s) G = s 2 ^ e * ((eval ![x0, x1, 1] G : ℤ) : K) := by
      rw [eval_int_cast_eq_aeval_homogeneous_poly_coefficient_bounds, ← homogeneous_eval_scaling_general G e he]
      refine congrArg (fun w => aeval w G) (funext fun j => ?_)
      fin_cases j <;> (simp [Fin.init, hs0, hs1]; try ring)
    have h2 : s 2 ≠ 0 := hs.2.1 2
    have hc' : ((eval ![x0, x1, 1] G : ℤ) : K) ≠ 0 := by exact_mod_cast hc
    rw [hsG] at key
    exact mul_ne_zero (pow_ne_zero _ h2) hc' key.symm
  refine ⟨Q.roots.toFinset.preimage (fun a : ℤ => (a : K)) Int.cast_injective.injOn, ?_,
    fun al implies_hecke_eigenvec_and_sl2_triple_3 h => implies_hecke_eigenvec_and_sl2_triple_3 ?_⟩
  · refine (Finset.card_le_card_of_injOn (fun a : ℤ => (a : K)) (fun a ha => ?_)
      Int.cast_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' Q).trans ?_))
    · simpa using ha
    · rw [q_zero_eq]
      exact Polynomial.natDegree_linear_le
  · rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
      Polynomial.IsRoot.def]
    simp only [q_zero_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    linear_combination h

theorem linear_combination_nonvanishing_bounded_exceptional_set {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : good_four_tuple s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 4 * e + 1 ∧ ∀ al ∉ B,
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      ∀ i, IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X i) := by
  have boolean_component_weight : aeval (Fin.init s) G = 0 := hsG
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  have hq : ∀ i, s i ≠ 0 := hs.2.1
  have hq3 : s 0 + s 1 + s 2 ≠ 0 := by
    rw [show s 0 + s 1 + s 2 = -s 3 by linear_combination hsum]
    exact neg_ne_zero.mpr (hq 3)
  obtain ⟨q_expansion_image_ball, h_extra_bound_2, hb⟩ := linear_combination_nonvanishing_small_exceptional_set G e he x0 x1 hc s hs hsG
  obtain ⟨vandermonde_and_nonvanishing, h_log_height_nonneg_2, moller_character_formula, hr0⟩ :=
    coprime_existence_v0_nonzero G e hirr he he1 x0 x1 _ boolean_component_weight (by simpa [Fin.init] using hq 0)
  obtain ⟨product_manifold_block_decomposition, h_q_plus_one_bound, moller_column_decomposition, hr1⟩ :=
    coprime_specialization_v1_nonzero G e hirr he x0 x1 _ boolean_component_weight (by simpa [Fin.init] using hq 1)
  obtain ⟨matrix_auxiliary_linear_relation_existence, card_lower_bound, modular_difference_expression_derivative, norm_inv_two_real_le_one⟩ :=
    coprime_specialization_v2_nonzero G e hirr he x0 x1 _ boolean_component_weight (by simpa [Fin.init] using hq 2)
  obtain ⟨bounded_rational_combination, h_quotient_prop, h_poly_expr, h_cubic_identity⟩ :=
    coprime_existence_sum_nonzero G e hirr he x0 x1 h0 h1 _ boolean_component_weight (by simpa [Fin.init] using hq3)
  obtain ⟨e_base_sequence, hB0, poly_eval_nonzero⟩ := finite_integer_roots_bound vandermonde_and_nonvanishing h_log_height_nonneg_2
  obtain ⟨sl2_triple_module_conversion, hB1, h_lift_seq_eq_limit⟩ := finite_integer_roots_bound product_manifold_block_decomposition h_q_plus_one_bound
  obtain ⟨etale_lifting, etale_lifting_3, h_analytic_3⟩ := finite_integer_roots_bound matrix_auxiliary_linear_relation_existence card_lower_bound
  obtain ⟨complex_p_adic_instances, p_adic_instances, h_root_bound⟩ := finite_integer_roots_bound bounded_rational_combination h_quotient_prop
  refine ⟨q_expansion_image_ball ∪ e_base_sequence ∪ sl2_triple_module_conversion ∪ etale_lifting ∪ complex_p_adic_instances, ?_, fun al implies_hecke_eigenvec_and_sl2_triple_3 => ?_⟩
  · have := Finset.card_union_le (q_expansion_image_ball ∪ e_base_sequence ∪ sl2_triple_module_conversion ∪ etale_lifting) complex_p_adic_instances
    have := Finset.card_union_le (q_expansion_image_ball ∪ e_base_sequence ∪ sl2_triple_module_conversion) etale_lifting
    have := Finset.card_union_le (q_expansion_image_ball ∪ e_base_sequence) sl2_triple_module_conversion
    have := Finset.card_union_le q_expansion_image_ball e_base_sequence
    omega
  · simp only [Finset.mem_union, not_or] at implies_hecke_eigenvec_and_sl2_triple_3
    obtain ⟨⟨⟨⟨hab, ha0⟩, imaginary_part_inequality⟩, main_implication_one_holds_number_theoretic_transfer⟩, analytic_equiv_property_implication⟩ := implies_hecke_eigenvec_and_sl2_triple_3
    refine ⟨hb al hab, fun i => ?_⟩
    fin_cases i
    · exact hr0 al (poly_eval_nonzero al ha0)
    · exact hr1 al (h_lift_seq_eq_limit al imaginary_part_inequality)
    · exact norm_inv_two_real_le_one al (h_analytic_3 al main_implication_one_holds_number_theoretic_transfer)
    · exact h_cubic_identity al (h_root_bound al analytic_equiv_property_implication)

theorem existence_good_al_separable {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : good_four_tuple s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ al : ℤ, 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2 ∧ s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      (top (eval_via_matrix_substitution G al x0 x1)).natDegree = (eval_via_matrix_substitution G al x0 x1).totalDegree ∧
      (top (eval_via_matrix_substitution G al x0 x1)).Separable ∧
      ∀ i, IsCoprime (top (eval_via_matrix_substitution G al x0 x1)) (linear_2 (matrix_for_polynomial_substitution al x0 x1) 0 1 Polynomial.X i) := by
  obtain ⟨h_irr_dehomog, total_coeff_degree_inst, h_preserved, h_degree_result, hspec⟩ := substitution_preserves_irreducibility_degree_leading_coeff G e hirr he he1 x0 x1 hc
  have hc' : ((eval ![x0, x1, 1] G : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨reduced_index_type, hBI, h_extracted⟩ := finite_bad_set_for_separability _ e _ hc' h_irr_dehomog total_coeff_degree_inst he1 h_preserved h_degree_result
  obtain ⟨h_linear_comb, h_bound_cj, h_nonvanishing_2⟩ := linear_combination_nonvanishing_bounded_exceptional_set G e hirr he he1 x0 x1 h0 h1 hc s hs hsG
  set T : Finset ℤ := Finset.Icc 0 (3 * ((e : ℤ) + 1) ^ 2) with hT
  set S : Finset ℤ := Finset.filter (fun a : ℤ => ((a : ℤ) : ℚ) ∈ reduced_index_type) T with hS
  set submodule_bound_def : Finset ℤ := h_linear_comb ∪ S with volume_zero
  have h_filter_eq : S.card ≤ reduced_index_type.card :=
    Finset.card_le_card_of_injOn (fun a : ℤ => (a : ℚ))
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ b _ h => by simpa using h)
  have cardinality_bound_2 : submodule_bound_def.card ≤ 4 * e + 1 + 2 * e ^ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add h_bound_cj (h_filter_eq.trans hBI))
  have h_continuous : T.card = 3 * (e + 1) ^ 2 + 1 := by
    rw [hT, Int.card_Icc]
    have : (3 * ((e : ℤ) + 1) ^ 2 + 1 - 0) = ((3 * (e + 1) ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hlt : submodule_bound_def.card < T.card := by
    rw [h_continuous]
    nlinarith
  obtain ⟨al, h_mem_not_mem, exists_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have left_kernel_of_one_minus_eps : al ∉ h_linear_comb := fun h => exists_not_mem (Finset.mem_union_left _ h)
  have hI : (al : ℚ) ∉ reduced_index_type := fun h =>
    exists_not_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h_mem_not_mem, h⟩))
  obtain ⟨h_growth_bound, h_lower_bound_2⟩ := Finset.mem_Icc.mp h_mem_not_mem
  obtain ⟨h_degree_norm_bound, htop, logHeight_nat_bound⟩ := dehomogenized_homogeneous_degree_and_eval G e he al x0 x1 hc
  obtain ⟨hb, hcop⟩ := h_nonvanishing_2 al left_kernel_of_one_minus_eps
  refine ⟨al, h_growth_bound, h_lower_bound_2, hb, ?_, ?_, ?_⟩
  · rw [htop, logHeight_nat_bound, h_degree_norm_bound]
  · rw [htop, ← hspec al]
    exact h_extracted _ hI
  · intro i
    rw [htop]
    exact hcop i

theorem aeval_monomial_lift (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℤ) :
    (aeval ![1, X 0, X 1] (monomial (embed_two_to_three_exponents d a) c) : MvPolynomial (Fin 2) ℤ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [embed_two_to_three_exponents, algebraMap_eq]

def of_level_set_bound (H : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ a ∈ H.support, monomial (embed_two_to_three_exponents H.totalDegree a) (H.coeff a)

theorem homogenize_two_to_three_is_homogeneous (H : MvPolynomial (Fin 2) ℤ) : (of_level_set_bound H).IsHomogeneous H.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
  refine embed_two_to_three_degree _ _ ?_
  have h := le_totalDegree ha
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem homogenize_two_to_three_retraction (H : MvPolynomial (Fin 2) ℤ) :
    (aeval ![1, X 0, X 1] (of_level_set_bound H) : MvPolynomial (Fin 2) ℤ) = H := by
  rw [of_level_set_bound, map_sum]
  simp_rw [aeval_monomial_lift]
  exact (as_sum H).symm

theorem homogenize_two_to_three_preserves_coefficient_bound (H : MvPolynomial (Fin 2) ℤ) : parameter_q_positive (of_level_set_bound H) ≤ parameter_q_positive H := by
  refine (nat_abs_coeff_sum_finset_sum_ineq _ _).trans (le_of_eq ?_)
  simp_rw [nat_abs_coeff_sum_monomial_homogeneous_poly_coefficient_bounds]
  rfl

theorem homogenize_root_lift {K : Type} [Field K] (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → K)
    (hs0 : s 0 ≠ 0) (hz : aeval ![s 1 / s 0, s 2 / s 0] H = 0) :
    aeval (Fin.init s) (of_level_set_bound H) = 0 := by
  have h1 : aeval ![s 1 / s 0, s 2 / s 0]
      (aeval ![1, X 0, X 1] (of_level_set_bound H) : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [homogenize_two_to_three_retraction]; exact hz
  rw [comp_aeval_apply] at h1
  have h2 : aeval (Fin.init s) (of_level_set_bound H) = s 0 ^ H.totalDegree *
      aeval (fun j => aeval ![s 1 / s 0, s 2 / s 0]
        ((![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℤ) j)) (of_level_set_bound H) := by
    rw [← homogeneous_eval_scaling_general _ _ (homogenize_two_to_three_is_homogeneous H)]
    refine congrArg (fun w => aeval w (of_level_set_bound H)) (funext fun j => ?_)
    fin_cases j <;> simp [Fin.init] <;> field_simp
  rw [h2, h1, mul_zero]

end shifted_polynomial_homogenization

theorem shifted_polynomial_homogenization : root_implies_frame := by
  intro F _ _ m H s hH hb hz hs
  have hs0 : s 0 ≠ 0 := hs.2.1 0
  have h_min_spec : shifted_polynomial_homogenization.of_level_set_bound H ≠ 0 := by
    intro h0
    apply hH
    rw [← shifted_polynomial_homogenization.homogenize_two_to_three_retraction H, h0, map_zero]
  have approx_comap_prop : main_estimates_and_descent m (shifted_polynomial_homogenization.of_level_set_bound H) :=
    ⟨(shifted_polynomial_homogenization.homogenize_two_to_three_is_homogeneous H).totalDegree_le.trans hb.1,
      (shifted_polynomial_homogenization.homogenize_two_to_three_preserves_coefficient_bound H).trans hb.2⟩
  obtain ⟨G, e, hirr, he, he1, hem, h_q_2, l_ne_one⟩ := shifted_polynomial_homogenization.exists_irreducible_factor_height_bound m H.totalDegree
    (shifted_polynomial_homogenization.of_level_set_bound H) (Fin.init s) h_min_spec (shifted_polynomial_homogenization.homogenize_two_to_three_is_homogeneous H) approx_comap_prop
    (shifted_polynomial_homogenization.homogenize_root_lift H s hs0 hz)
  have h_min_spec : G ≠ 0 := by rintro rfl; simp at hirr
  obtain ⟨x0, x1, h0, h_result_5, h1, h_aeval_invariance, hc⟩ := shifted_polynomial_homogenization.sequence_term G e h_min_spec he
  obtain ⟨al, h_growth_bound, hale, corollary_Q, total_coeff_degree, hsep, hcop⟩ :=
    shifted_polynomial_homogenization.existence_good_al_separable G e hirr he he1 x0 x1 h0 h1 hc s hs h_q_2
  obtain ⟨hsum, h_normal_form, existence_special_eigenvector, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := shifted_polynomial_homogenization.homogeneous_poly_solution_decomposition G e he al x0 x1 s hs h_q_2 corollary_Q
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, hcz⟩ := shifted_polynomial_homogenization.size m e G he hem l_ne_one al x0 x1 ⟨h_growth_bound, hale⟩ ⟨h0, h_result_5, h1, h_aeval_invariance⟩
  exact ⟨shifted_polynomial_homogenization.eval_via_matrix_substitution G al x0 x1, shifted_polynomial_homogenization.matrix_for_polynomial_substitution al x0 x1,
    s 0 - x0 * s 2 + al * (s 1 - x1 * s 2),
    (s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
    s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)), ⟨⟨log_height_upper_bound_height_bounds_and_monotonicity, hcz⟩,
    shifted_polynomial_homogenization.irreducible_after_shear G e hirr he he1 al x0 x1 hc, ⟨total_coeff_degree, hsep, hcop⟩, hsum, h_normal_form,
    ⟨hs, existence_special_eigenvector, house_zero_eq_zero_house_function_and_theta_polynomials⟩⟩⟩

end bounded_height_framework.valuation_dichotomy_main.Field
