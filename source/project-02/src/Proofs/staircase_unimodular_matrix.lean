import Proofs.minkowski_lattice_construction
import Proofs.finsupp_finset_roundtrip

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial Finset finsupp_finset_subset_polynomials

variable {r k : ℕ}

private def is_staircase (I : Finset (Fin (r * k))) : Prop := finset_of_finsupp (k := k) (count_to_fin_succ I) = I

private instance : DecidablePred (is_staircase (r := r) (k := k)) := fun _ => decEq _ _

private theorem is_staircase.eq {I I' : Finset (Fin (r * k))} (hI : is_staircase I) (hI' : is_staircase I')
    (h : count_to_fin_succ I = count_to_fin_succ I') : I = I' :=
  hI.symm.trans ((congrArg (finset_of_finsupp (k := k)) h).trans hI')

private theorem map_value_bounded_by_k {m : ℕ} (hm : m ≤ k) (I : small_finset m (r * k)) (i : Fin r) :
    count_to_fin_succ I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (count_to_fin_succ I.1)
  rw [finsupp_degree_equals_card] at h1
  have := I.2.2
  omega

private theorem staircase_card_equals_degree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (finset_of_finsupp (k := k) μ).card = μ.degree := by
  rw [← finsupp_degree_equals_card, roundtrip_finsupp_finset hμ]

private def unimodular_matrix {R : Type} [CommRing R] (m : ℕ) :
    Matrix (small_finset m (r * k)) (small_finset m (r * k)) R := fun I I' =>
  if is_staircase I.1 then (if count_to_fin_succ I'.1 = count_to_fin_succ I.1 then 1 else 0) else if I' = I then 1 else 0

private theorem unimodular_matrix_det_eq_one {R : Type} [CommRing R] (m : ℕ) :
    (unimodular_matrix (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : small_finset m (r * k), ¬is_staircase I.1 → ∀ I' : small_finset m (r * k), is_staircase I'.1 →
      unimodular_matrix (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold unimodular_matrix
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => is_staircase I.1) hz]
  have h1 : Matrix.toSquareBlockProp (unimodular_matrix (R := R) (r := r) (k := k) m)
      (fun I => is_staircase I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold unimodular_matrix
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (is_staircase.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (unimodular_matrix (R := R) (r := r) (k := k) m)
      (fun I => ¬is_staircase I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold unimodular_matrix
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]

private def weight_function_algebraic_number_theory_minkowski (m : ℕ) (I : small_finset m (r * k)) : ℕ :=
  (if is_staircase I.1 then m else 0) + I.1.card

private def lexicographic_index (m : ℕ) (I : small_finset m (r * k)) : ℕ :=
  (Fintype.equivFin (small_finset m (r * k)) I : ℕ) + Fintype.card (small_finset m (r * k)) * weight_function_algebraic_number_theory_minkowski m I

private theorem weight_order_implies_index_order {m : ℕ} {I I' : small_finset m (r * k)}
    (h : weight_function_algebraic_number_theory_minkowski m I < weight_function_algebraic_number_theory_minkowski m I') : lexicographic_index m I < lexicographic_index m I' := by
  have h1 := (Fintype.equivFin (small_finset m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (small_finset m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold lexicographic_index
  omega

private theorem index_order_implies_weight_order {m : ℕ} {I I' : small_finset m (r * k)}
    (h : lexicographic_index m I < lexicographic_index m I') : weight_function_algebraic_number_theory_minkowski m I ≤ weight_function_algebraic_number_theory_minkowski m I' :=
  not_lt.1 fun hc => absurd h (not_lt.2 (weight_order_implies_index_order hc).le)

private theorem index_injective_algebraic_number_theory_minkowski {m : ℕ} :
    Function.Injective (lexicographic_index (r := r) (k := k) m) := by
  have hN : ∀ I : small_finset m (r * k), lexicographic_index m I % Fintype.card (small_finset m (r * k)) =
      (Fintype.equivFin (small_finset m (r * k)) I : ℕ) := fun I => by
    rw [lexicographic_index, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))

private theorem index_below_threshold_non_special {m : ℕ} {I : small_finset m (r * k)} (hI : ¬is_staircase I.1) :
    lexicographic_index m I < Fintype.card (small_finset m (r * k)) * m := by
  have h1 := (Fintype.equivFin (small_finset m (r * k)) I).2
  have h2 : Fintype.card (small_finset m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (small_finset m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold lexicographic_index weight_function_algebraic_number_theory_minkowski
  rw [if_neg hI, zero_add]
  omega

private theorem index_above_threshold_special {m : ℕ} {I : small_finset m (r * k)} (hI : is_staircase I.1) :
    Fintype.card (small_finset m (r * k)) * m ≤ lexicographic_index m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (small_finset m (r * k))) (Nat.le_add_right m I.1.card)
  unfold lexicographic_index weight_function_algebraic_number_theory_minkowski
  rw [if_pos hI]
  omega

private theorem special_index_order_preserves_card {m : ℕ} {I I' : small_finset m (r * k)} (hI : is_staircase I.1)
    (h : lexicographic_index m I < lexicographic_index m I') : is_staircase I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := index_order_implies_weight_order h
  unfold weight_function_algebraic_number_theory_minkowski at hl
  rw [if_pos hI] at hl
  by_cases hI' : is_staircase I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega

private theorem non_special_index_order_preserves_card {m : ℕ} {I I' : small_finset m (r * k)} (hI : ¬is_staircase I.1)
    (hI' : ¬is_staircase I'.1) (h : lexicographic_index m I < lexicographic_index m I') : I.1.card ≤ I'.1.card := by
  have hl := index_order_implies_weight_order h
  unfold weight_function_algebraic_number_theory_minkowski at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl

private theorem monomial_ite_rewrite (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (count_to_fin_succ J) (if J = a then x else 0) = if J = a then monomial (count_to_fin_succ a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def difference_indicator_function (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)

private theorem difference_has_zero_vanishing {I I₀ : Finset (Fin (r * k))} (h : count_to_fin_succ I₀ = count_to_fin_succ I) :
    poly_from_subset_coefficients (difference_indicator_function I I₀) = 0 := by
  simp only [poly_from_subset_coefficients, difference_indicator_function, map_sub, sum_sub_distrib, monomial_ite_rewrite, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem difference_indicator_decomposition {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) :
    renamed_derivative s (difference_indicator_function I I₀) I' =
      subset_product_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        subset_product_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [renamed_derivative, difference_indicator_function, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem singleton_indicator_equals_polynomial {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) :
    renamed_derivative s (fun J => if J = I then 1 else 0) I' =
      subset_product_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [renamed_derivative, apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem self_product_equals_one {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : subset_product_2 x I I = 1 := by
  simp [subset_product_2]

private theorem valuation_off_diagonal_zero {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : subset_product_2 x I J = 0 := by
  simp [subset_product_2, h]

private def coefficient_function_from_mvp (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = finset_of_finsupp α then P.coeff α else 0

private theorem bounded_mv_poly_roundtrip {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    poly_from_subset_coefficients (coefficient_function_from_mvp (k := k) P) = P := by
  simp only [poly_from_subset_coefficients, coefficient_function_from_mvp, map_sum, monomial_ite_rewrite]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [roundtrip_finsupp_finset (hP α hα)]

private theorem bounded_mv_poly_coeff_exp_bound {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    weighted_degree_bounded ℓ (coefficient_function_from_mvp (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = finset_of_finsupp α
  · obtain ⟨α, hα, rfl⟩ := h
    have complex_sign_to_zmod2 : coefficient_function_from_mvp (k := k) P (finset_of_finsupp α) = P.coeff α := by
      rw [coefficient_function_from_mvp, sum_eq_single α]
      · simp
      · intro β hβ kernel_nonzero
        rw [ite_eq_right]
        intro heq
        apply kernel_nonzero
        rw [← roundtrip_finsupp_finset (k := k) (hP β hβ), ← heq, roundtrip_finsupp_finset (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [complex_sign_to_zmod2, staircase_card_equals_degree (hP α hα)]
    exact hle α
  · have complex_sign_to_zmod2 : coefficient_function_from_mvp (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [complex_sign_to_zmod2, Int.cast_zero, abs_zero, zero_mul]
    exact hB

private theorem constant_coeff_equals_aeval_algebraic_number_theory_minkowski_3 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (polynomial_evaluation_shift s P) = aeval s P := by
  unfold polynomial_evaluation_shift
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

section differential_operator_structure
variable {F : Type} [Field F]

private theorem coefficient_sum_over_vanishing_classes {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : small_finset m (r * k)} (hI : is_staircase I.1) :
    matrix_coefficient_sum (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (unimodular_matrix m) I c =
      ∑ I' : small_finset m (r * k), if count_to_fin_succ I'.1 = count_to_fin_succ I.1 then renamed_derivative s c I'.1 else 0 := by
  unfold matrix_coefficient_sum unimodular_matrix
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl

private theorem coefficient_equals_monomial_coeff {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : small_finset m (r * k)} (hI : is_staircase I.1) :
    matrix_coefficient_sum (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (unimodular_matrix m) I c =
      (polynomial_evaluation_shift s (poly_from_subset_coefficients c)).coeff (count_to_fin_succ I.1) := by
  rw [coefficient_sum_over_vanishing_classes s c hI, eval_poly_from_subset_coefficients, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if count_to_fin_succ I'.1 = count_to_fin_succ I.1 then renamed_derivative s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := finsupp_degree_equals_card (k := k) I'.1
    rw [h, finsupp_degree_equals_card] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]

private theorem nonvanishing_indicator_simplification {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : small_finset m (r * k)} (hI : ¬is_staircase I.1) :
    matrix_coefficient_sum (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (unimodular_matrix m) I c =
      renamed_derivative s c I.1 := by
  unfold matrix_coefficient_sum unimodular_matrix
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem orthogonality_of_indicators {m : ℕ} (s : Fin r → 𝓞 F) {I I' : small_finset m (r * k)}
    (hI : is_staircase I.1) (hI' : is_staircase I'.1) (hc : I.1.card ≤ I'.1.card) :
    matrix_coefficient_sum (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (unimodular_matrix m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [coefficient_sum_over_vanishing_classes s _ hI', sum_eq_single I]
  · simp only [singleton_indicator_equals_polynomial, self_product_equals_one]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : small_finset m (r * k) => count_to_fin_succ I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (is_staircase.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : count_to_fin_succ b.1 = count_to_fin_succ I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, singleton_indicator_equals_polynomial, valuation_off_diagonal_zero]
    intro hs
    have h1 := finsupp_degree_equals_card (k := k) b.1
    rw [ht, finsupp_degree_equals_card] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h

end differential_operator_structure

theorem integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_2 : integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_3 := by
  intro F _ _ r m k s ℓ H T hm main_conjunction_third_group_holds homogeneous_lift_valuation_coefficient_matrix_encoding
  refine ⟨{
    g := unimodular_matrix m
    unit := by rw [unimodular_matrix_det_eq_one]; exact isUnit_one
    adapted := ?_
    rank := lexicographic_index m
    rank_inj := index_injective_algebraic_number_theory_minkowski
    cut := Fintype.card (small_finset m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold unimodular_matrix at h
    by_cases hI : is_staircase I.1
    · rw [if_pos hI] at h
      by_cases ht : count_to_fin_succ I'.1 = count_to_fin_succ I.1
      · rw [← finsupp_degree_equals_card (k := k) I'.1, ht, finsupp_degree_equals_card]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : is_staircase I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0,
        fun h => absurd h (not_lt.2 (index_above_threshold_special hI)), ?_, ?_, ?_⟩
      · rw [orthogonality_of_indicators s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := special_index_order_preserves_card hI hlt
        rw [orthogonality_of_indicators s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases left_kernel_of_one_minus_eps : J = I.1
        · rw [if_pos left_kernel_of_one_minus_eps, if_pos (congrArg Finset.card left_kernel_of_one_minus_eps)]
          simp
        · rw [if_neg left_kernel_of_one_minus_eps, abs_zero]
          split_ifs <;> norm_num
    · have entropy_bound_fn : count_to_fin_succ (finset_of_finsupp (k := k) (count_to_fin_succ I.1)) = count_to_fin_succ I.1 :=
        roundtrip_finsupp_finset (map_value_bounded_by_k main_conjunction_third_group_holds I)
      have kernel_nonzero : I.1 ≠ finset_of_finsupp (count_to_fin_succ I.1) := fun h => hI h.symm
      have hcard : (finset_of_finsupp (k := k) (count_to_fin_succ I.1)).card = I.1.card := by
        rw [← finsupp_degree_equals_card, entropy_bound_fn, finsupp_degree_equals_card]
      have initial_zero_segment : is_staircase (finset_of_finsupp (k := k) (count_to_fin_succ I.1)) := by
        unfold is_staircase
        rw [entropy_bound_fn]
      have complex_sign_to_zmod2 : gen_element_of_index_schanuel_main_existence (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (difference_indicator_function I.1 (finset_of_finsupp (count_to_fin_succ I.1))) = 0 := by
        rw [as_multivariate_aeval, difference_has_zero_vanishing entropy_bound_fn, map_zero]
      refine ⟨difference_indicator_function I.1 (finset_of_finsupp (count_to_fin_succ I.1)), fun _ => complex_sign_to_zmod2, ?_, ?_, ?_⟩
      · rw [nonvanishing_indicator_simplification s _ hI, difference_indicator_decomposition, self_product_equals_one,
          valuation_off_diagonal_zero _ (fun hs => kernel_nonzero (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : is_staircase I'.1
        · rw [coefficient_equals_monomial_coeff s _ hI', difference_has_zero_vanishing entropy_bound_fn]
          simp [polynomial_evaluation_shift]
        · have hc := non_special_index_order_preserves_card hI hI' hlt
          rw [nonvanishing_indicator_simplification s _ hI', difference_indicator_decomposition, valuation_off_diagonal_zero,
            valuation_off_diagonal_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ initial_zero_segment)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [difference_indicator_function, if_pos rfl, if_neg kernel_nonzero, if_pos rfl]
          norm_num
        · by_cases h2 : J = finset_of_finsupp (count_to_fin_succ I.1)
          · subst h2
            rw [difference_indicator_function, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [difference_indicator_function, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding x hx
    have h_degree_bound_14 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := bounded_mv_poly_roundtrip h_degree_bound_14
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨coefficient_function_from_mvp P, ?_, ?_, bounded_mv_poly_coeff_exp_bound h_degree_bound_14 hB hle.2⟩
    · rw [as_multivariate_aeval, hdiag, ← constant_coeff_equals_aeval_algebraic_number_theory_minkowski_3, constantCoeff_eq,
        hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I h_k_g_snd
      have hI : is_staircase I.1 := by
        by_contra h
        exact absurd h_k_g_snd (not_le.2 (index_below_threshold_non_special h))
      rw [coefficient_equals_monomial_coeff s _ hI, hdiag, hP _ (by rw [finsupp_degree_equals_card]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := finsupp_degree_equals_card (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega

theorem opaque_implication_chain_conclusion_algebraic_number_theory_minkowski : integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_3 := integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_2

end bounded_height_framework.algebraic_number_theory_minkowski
