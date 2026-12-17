module
public import Proofs.rational_function_persistence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.abelian_data

section norm
variable {σ : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem height_subadditive_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  have hP : sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : sum_abs_coeffs_bounded_complexity_framework Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc sum_abs_coeffs_bounded_complexity_framework (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem sum_le_algebraic_independence_bounding {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (height_subadditive_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem height_monomial_le_coeff_natAbs (d : σ →₀ ℕ) (r : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [sum_abs_coeffs_bounded_complexity_framework, MvPolynomial.support_monomial, h]

private theorem height_constant_polynomial (r : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, height_monomial_le_coeff_natAbs]

private theorem height_one_number_field_approximation_and_witt_vectors_2 : sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, height_constant_polynomial]
  rfl

private theorem height_of_nat_eq_id (n : ℕ) : sum_abs_coeffs_bounded_complexity_framework (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), height_constant_polynomial, Int.natAbs_natCast]

private theorem neg_algebraic_independence_bounding (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (-P) = sum_abs_coeffs_bounded_complexity_framework P := by
  simp [sum_abs_coeffs_bounded_complexity_framework, MvPolynomial.support_neg]

private theorem height_mul_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (sum_le_algebraic_independence_bounding _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => sum_le_algebraic_independence_bounding _ _).trans_eq ?_
  simp only [height_monomial_le_coeff_natAbs, Int.natAbs_mul]
  rw [sum_abs_coeffs_bounded_complexity_framework, sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum]

private theorem height_finset_prod_le_number_field_approximation_and_witt_vectors {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, height_one_number_field_approximation_and_witt_vectors_2]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (height_mul_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section section_name_29
variable (N : ℕ)

private def elem_poly (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def elem_poly_reversed (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then elem_poly N (N - j) else 0

private def newton_poly_rec : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * elem_poly_reversed N (m + 1) -
      ∑ i ∈ Finset.range m, elem_poly_reversed N (i + 1) * newton_poly_rec (m - i)

private def symmetric_sum_poly (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * elem_poly N (f t + 1)) *
      newton_poly_rec N (∑ t, ((f t : ℕ) + 1))

end section_name_29

section evaluation
open bounded_height_framework.V.abelian_data
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem coeff_prod_linear_factors {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem nat_degree_prod_linear_factors_number_field_approximation_and_witt_vectors : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem aeval_elem_poly_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (elem_poly N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold elem_poly
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeff_prod_linear_factors ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((nat_degree_prod_linear_factors_number_field_approximation_and_witt_vectors ε).trans_lt (by omega))]

private theorem esymm_vanishes_beyond_N {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem aeval_elem_poly_reversed_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (elem_poly_reversed N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold elem_poly_reversed
  split_ifs with h
  · rw [aeval_elem_poly_coeff, coeff_prod_linear_factors ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, esymm_vanishes_beyond_N ε (by omega), mul_zero]

private theorem antidiagonal_Ioo_reindex {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem power_sum_newton_identity (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [antidiagonal_Ioo_reindex] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem aeval_newton_poly_power_sum (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (newton_poly_rec N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newton_poly_rec]
    | succ m =>
      rw [newton_poly_rec, power_sum_newton_identity ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, aeval_elem_poly_reversed_coeff]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem expansion_formula_number_field_approximation_and_witt_vectors (j : Fin N) :
    masked_perturbed_ratio_flat_main_constructions ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := nat_degree_prod_linear_factors_number_field_approximation_and_witt_vectors ε; omega)
  rw [masked_perturbed_ratio_flat_main_constructions, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem holds_for_bound (E : ℕ) : tau_represents_power_sum E (symmetric_sum_poly N E) := by
  intro S _ ε
  simp only [symmetric_sum_poly, map_sum, map_mul, map_prod, map_natCast, aeval_elem_poly_coeff,
    aeval_newton_poly_power_sum, expansion_formula_number_field_approximation_and_witt_vectors, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section height_one_set
variable (N : ℕ)

private theorem nat_cast_total_degree_zero_number_field_approximation_and_witt_vectors (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem total_degree_le_one_number_field_approximation_and_witt_vectors_2 (j : ℕ) : (elem_poly N j).totalDegree ≤ 1 := by
  unfold elem_poly
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem coeff_sum_le_one_number_field_approximation_and_witt_vectors_2 (j : ℕ) : sum_abs_coeffs_bounded_complexity_framework (elem_poly N j) ≤ 1 := by
  unfold elem_poly
  split_ifs
  · rw [MvPolynomial.X, height_monomial_le_coeff_natAbs]
    rfl
  · rw [height_one_number_field_approximation_and_witt_vectors_2]
  · simp [sum_abs_coeffs_bounded_complexity_framework]

private theorem total_degree_le_one_number_field_approximation_and_witt_vectors_3 (j : ℕ) : (elem_poly_reversed N j).totalDegree ≤ 1 := by
  unfold elem_poly_reversed
  split_ifs
  · exact total_degree_le_one_number_field_approximation_and_witt_vectors_2 N _
  · simp

private theorem coeff_sum_le_one_number_field_approximation_and_witt_vectors_3 (j : ℕ) : sum_abs_coeffs_bounded_complexity_framework (elem_poly_reversed N j) ≤ 1 := by
  unfold elem_poly_reversed
  split_ifs
  · exact coeff_sum_le_one_number_field_approximation_and_witt_vectors_2 N _
  · simp [sum_abs_coeffs_bounded_complexity_framework]

private theorem total_degree_le_k (k : ℕ) : (newton_poly_rec N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newton_poly_rec, nat_cast_total_degree_zero_number_field_approximation_and_witt_vectors]
    | succ m =>
      rw [newton_poly_rec]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, nat_cast_total_degree_zero_number_field_approximation_and_witt_vectors]
        have := total_degree_le_one_number_field_approximation_and_witt_vectors_3 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := total_degree_le_one_number_field_approximation_and_witt_vectors_3 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem coeff_sum_bound_number_field_approximation_and_witt_vectors_2 (k : ℕ) :
    sum_abs_coeffs_bounded_complexity_framework (newton_poly_rec N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newton_poly_rec, height_of_nat_eq_id]
    | succ m =>
      have hsum : sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ Finset.range m, elem_poly_reversed N (i + 1) * newton_poly_rec N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (sum_le_algebraic_independence_bounding _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (height_mul_le_number_field_approximation_and_witt_vectors _ _).trans ?_
        calc sum_abs_coeffs_bounded_complexity_framework (elem_poly_reversed N (i + 1)) * sum_abs_coeffs_bounded_complexity_framework (newton_poly_rec N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (coeff_sum_le_one_number_field_approximation_and_witt_vectors_3 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have first_map_eq :
          sum_abs_coeffs_bounded_complexity_framework (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * elem_poly_reversed N (m + 1)) ≤ m + 1 := by
        refine (height_mul_le_number_field_approximation_and_witt_vectors _ _).trans ?_
        rw [neg_algebraic_independence_bounding, height_of_nat_eq_id]
        simpa using Nat.mul_le_mul_left (m + 1) (coeff_sum_le_one_number_field_approximation_and_witt_vectors_3 N (m + 1))
      rw [newton_poly_rec, sub_eq_add_neg]
      refine (height_subadditive_number_field_approximation_and_witt_vectors _ _).trans ?_
      rw [neg_algebraic_independence_bounding, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem product_degree_and_coeff_bound_number_field_approximation_and_witt_vectors {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * elem_poly N (f t + 1)).totalDegree ≤ E ∧
      sum_abs_coeffs_bounded_complexity_framework (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * elem_poly N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (height_finset_prod_le_number_field_approximation_and_witt_vectors _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [nat_cast_total_degree_zero_number_field_approximation_and_witt_vectors, zero_add]
    exact total_degree_le_one_number_field_approximation_and_witt_vectors_2 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (height_mul_le_number_field_approximation_and_witt_vectors _ _).trans ?_
    rw [height_of_nat_eq_id]
    have := (f t).isLt
    have := coeff_sum_le_one_number_field_approximation_and_witt_vectors_2 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem total_degree_bound_number_field_approximation_and_witt_vectors (E : ℕ) :
    (symmetric_sum_poly N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := product_degree_and_coeff_bound_number_field_approximation_and_witt_vectors N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := total_degree_le_k N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem coeff_sum_bound_number_field_approximation_and_witt_vectors_3 (E : ℕ) :
    sum_abs_coeffs_bounded_complexity_framework (symmetric_sum_poly N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (sum_le_algebraic_independence_bounding _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := product_degree_and_coeff_bound_number_field_approximation_and_witt_vectors N f
  refine (height_mul_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (coeff_sum_bound_number_field_approximation_and_witt_vectors_2 N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem iterated_growth_double_exponential_bound (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have k_subset_k' : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK k_subset_k' ⊢
  have norm_inv_two_complex_le_one : 2 ≤ c := by omega
  have blocks_eq : 2 * 2 ≤ c * c := Nat.mul_le_mul norm_inv_two_complex_le_one norm_inv_two_complex_le_one
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c norm_inv_two_complex_le_one
  have h_derived_series_le : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) blocks_eq
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ norm_inv_two_complex_le_one
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem tower_dominates_power (a b : ℕ) : (b + 2) ^ 5 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem monotone_function_comparison {a : ℕ} {G G' : ℕ → ℕ} (h : matrix_reduction_step a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, h_sub_ne_zero⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h_growth_axioms x)
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have tower_growth_result := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := tower_growth_result (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h_sub_ne_zero b

end height_one_set

theorem hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_number_field_approximation_and_witt_vectors_2 : induction_scheme_wrapper_number_field_approximation_and_witt_vectors exists_integer_polynomial_satisfying_two_properties := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (tower_dominates_power a (N + E)).trans ((hS.1.2 (N + E)).trans (monotone_function_comparison hS (N + E)))
  obtain ⟨total_coeff_degree, hnorm⟩ := iterated_growth_double_exponential_bound N E
  refine ⟨symmetric_sum_poly N E, ⟨?_, ?_⟩, holds_for_bound E⟩
  · exact (total_degree_bound_number_field_approximation_and_witt_vectors N E).trans (total_coeff_degree.trans hG)
  · exact (coeff_sum_bound_number_field_approximation_and_witt_vectors_3 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end bounded_height_framework.V.four_distinct_indices
