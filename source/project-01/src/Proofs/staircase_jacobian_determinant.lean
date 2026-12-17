import Proofs.minkowski_aux_polynomials
import Proofs.finsupp_finset_counting

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial Finset finsupp_finset_subset_polynomials

variable {r k : ℕ}

private def initial_zero_segment (I : Finset (Fin (r * k))) : Prop := finset_of_finsupp (k := k) (count_to_fin_succ I) = I

private instance : DecidablePred (initial_zero_segment (r := r) (k := k)) := fun _ => decEq _ _

private theorem multiset_coefficient_bounded_by_k {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ index_tuple_exponent r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (mem_iff_degree_range.1 h).2).le.trans hm

private theorem staircase_card_equals_degree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (finset_of_finsupp (k := k) μ).card = μ.degree := by
  rw [← finsupp_degree_equals_card, roundtrip_finsupp_finset hμ]

private theorem staircase_is_staircase {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    initial_zero_segment (finset_of_finsupp (k := k) μ) := by
  unfold initial_zero_segment
  rw [roundtrip_finsupp_finset hμ]

private def equiv_special_intervals_to_multidegrees {m : ℕ} (hm : m ≤ k) :
    {I : small_finset m (r * k) // initial_zero_segment I.1} ≃ {μ // μ ∈ index_tuple_exponent r m} where
  toFun I := ⟨count_to_fin_succ I.1.1, subset_degree_bound_membership I.1⟩
  invFun μ := ⟨⟨finset_of_finsupp μ.1, by
    rw [staircase_card_equals_degree (multiset_coefficient_bounded_by_k hm μ.2)]
    exact mem_iff_degree_range.1 μ.2⟩, staircase_is_staircase (multiset_coefficient_bounded_by_k hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (roundtrip_finsupp_finset (multiset_coefficient_bounded_by_k hm μ.2))

private def jacobian_matrix_algebraic_number_theory_minkowski {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (small_finset m (r * k)) (small_finset m (r * k)) R := fun I I' =>
  if initial_zero_segment I.1 then eval_monomial_coeff_finsupp_finset_subset_polynomials Φ (count_to_fin_succ I.1) (count_to_fin_succ I'.1) else if I' = I then 1 else 0

private theorem jacobian_matrix_det_is_unit {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : inverse_pair_mod_m m Φ G) :
    IsUnit (jacobian_matrix_algebraic_number_theory_minkowski (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => initial_zero_segment I.1) (fun I hI I' hI' => by
    simp only [jacobian_matrix_algebraic_number_theory_minkowski, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (jacobian_matrix_algebraic_number_theory_minkowski (k := k) m Φ) (fun I => ¬initial_zero_segment I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold jacobian_matrix_algebraic_number_theory_minkowski
    rw [ite_eq_right I.2]
    by_cases complex_structure_sq : I = I'
    · subst complex_structure_sq
      simp
    · rw [ite_eq_right complex_structure_sq, ite_eq_right (fun h => complex_structure_sq (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ index_tuple_exponent r m} {μ // μ ∈ index_tuple_exponent r m} R := fun μ ν =>
    eval_monomial_coeff_finsupp_finset_subset_polynomials Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ index_tuple_exponent r m} {μ // μ ∈ index_tuple_exponent r m} R := fun μ ν =>
    eval_monomial_coeff_finsupp_finset_subset_polynomials G μ.1 ν.1
  have first_map_eq : Matrix.toSquareBlockProp (jacobian_matrix_algebraic_number_theory_minkowski (k := k) m Φ) (fun I => initial_zero_segment I.1) =
      A.submatrix (equiv_special_intervals_to_multidegrees hm) (equiv_special_intervals_to_multidegrees hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold jacobian_matrix_algebraic_number_theory_minkowski
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact eval_monomial_vanish_below_degree hG ν.1 0 (by
        rw [map_zero]
        exact (mem_iff_degree_range.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (mem_iff_degree_range.1 μ.2).2
    rw [eval_coeff_sum_formula hΦ hT (mem_iff_degree_range.1 μ.2).2, coeff_monomial, ← sum_coe_sort (index_tuple_exponent r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ index_tuple_exponent r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * eval_monomial_coeff_finsupp_finset_subset_polynomials Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, first_map_eq, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def monomial_ordering_key {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : small_finset m (r * k)) : ℕ :=
  if initial_zero_segment I.1 then m * Fintype.card (small_finset m (r * k)) + ρ (count_to_fin_succ I.1)
  else
    (Fintype.equivFin (small_finset m (r * k)) I : ℕ) + Fintype.card (small_finset m (r * k)) * I.1.card

private theorem non_special_rank_below_threshold {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : small_finset m (r * k)}
    (hI : ¬initial_zero_segment I.1) : monomial_ordering_key ρ I < m * Fintype.card (small_finset m (r * k)) := by
  simp only [monomial_ordering_key, ite_eq_right hI]
  have h1 := (Fintype.equivFin (small_finset m (r * k)) I).2
  have h2 : Fintype.card (small_finset m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (small_finset m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem special_rank_at_least_threshold {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : small_finset m (r * k)}
    (hI : initial_zero_segment I.1) : m * Fintype.card (small_finset m (r * k)) ≤ monomial_ordering_key ρ I := by
  simp only [monomial_ordering_key, ite_eq_left hI]
  omega

private theorem non_special_rank_strictly_increasing_in_card {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : small_finset m (r * k)} (hI : ¬initial_zero_segment I.1) (hI' : ¬initial_zero_segment I'.1)
    (h : I.1.card < I'.1.card) :
    monomial_ordering_key ρ I < monomial_ordering_key ρ I' := by
  simp only [monomial_ordering_key, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (small_finset m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (small_finset m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem non_special_rank_implies_card_le {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : small_finset m (r * k)} (hI : ¬initial_zero_segment I.1) (hI' : ¬initial_zero_segment I'.1)
    (h : monomial_ordering_key ρ I < monomial_ordering_key ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (non_special_rank_strictly_increasing_in_card ρ hI' hI hc).le)

private theorem monomial_ordering_injective {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (index_tuple_exponent r m)) :
    Function.Injective (monomial_ordering_key (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : initial_zero_segment I.1 <;> by_cases hI' : initial_zero_segment I'.1
  · simp only [monomial_ordering_key, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (subset_degree_bound_membership I) (subset_degree_bound_membership I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg finset_of_finsupp this).trans hI'))
  · have := non_special_rank_below_threshold ρ hI'
    have := special_rank_at_least_threshold ρ hI
    omega
  · have := non_special_rank_below_threshold ρ hI
    have := special_rank_at_least_threshold ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (non_special_rank_strictly_increasing_in_card ρ hI hI' hc).ne
    · simp only [monomial_ordering_key, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (non_special_rank_strictly_increasing_in_card ρ hI' hI hc).ne'

private theorem monomial_ite_rewrite (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (count_to_fin_succ J) (if J = a then x else 0) = if J = a then monomial (count_to_fin_succ a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def indicator_difference (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem indicator_difference_valuation_zero (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : count_to_fin_succ I₀ = count_to_fin_succ I) :
    poly_from_subset_coefficients (indicator_difference N I I₀) = 0 := by
  simp only [poly_from_subset_coefficients, indicator_difference, map_sub, sum_sub_distrib, monomial_ite_rewrite, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem valuation_of_indicator_difference {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    renamed_derivative s (indicator_difference N I I₀) I' =
      N * subset_product_x (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * subset_product_x (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [renamed_derivative, indicator_difference, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem valuation_diagonal_one {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    subset_product_x x I I = 1 := by
  simp [subset_product_x]

private theorem valuation_off_diagonal_zero {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : subset_product_x x I J = 0 := by
  simp [subset_product_x, h]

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
    mv_poly_weight_bounded ℓ (coefficient_function_from_mvp (k := k) P) B := by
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

section subalgebra_extension_existence
variable {F : Type} [Field F]

private theorem eval_coeff_identity_for_valid_index {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : pullback_section_to_ring (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : small_finset m (r * k)} (hI : initial_zero_segment I.1) :
    matrix_coefficient_sum (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (jacobian_matrix_algebraic_number_theory_minkowski m Φ) I c =
      (aeval Φ (polynomial_evaluation_shift s (poly_from_subset_coefficients c))).coeff (count_to_fin_succ I.1) := by
  rw [coeff_aeval_of_constant_free s hΦ c hc (by rw [finsupp_degree_equals_card]; exact I.2.2)]
  unfold matrix_coefficient_sum jacobian_matrix_algebraic_number_theory_minkowski
  simp only [hI, ite_true]
  rfl

private theorem eval_coeff_identity_for_invalid_index {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : small_finset m (r * k)} (hI : ¬initial_zero_segment I.1) :
    matrix_coefficient_sum (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (jacobian_matrix_algebraic_number_theory_minkowski m Φ) I c =
      renamed_derivative s c I.1 := by
  unfold matrix_coefficient_sum jacobian_matrix_algebraic_number_theory_minkowski
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end subalgebra_extension_existence

theorem main_result_instance_1_algebraic_number_theory_minkowski_2 : extension_to_larger_index := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨bounded_degree_submodule_graded_submodule_complex_bounds⟩
  obtain ⟨G, hG⟩ := bounded_degree_submodule_graded_submodule_complex_bounds.inv
  have hΦ : ∀ i, constantCoeff (bounded_degree_submodule_graded_submodule_complex_bounds.Φ i) = 0 := fun i => (hG.1 i).1
  have h_alg_indep_apply : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : small_finset m (r * k), ∀ i, count_to_fin_succ I.1 i ≤ k :=
    fun I => multiset_coefficient_bounded_by_k hm (subset_degree_bound_membership I)
  have hwt : ∀ I : small_finset m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := jacobian_matrix_algebraic_number_theory_minkowski m bounded_degree_submodule_graded_submodule_complex_bounds.Φ
    unit := jacobian_matrix_det_is_unit hm hG
    adapted := ?_
    rank := monomial_ordering_key bounded_degree_submodule_graded_submodule_complex_bounds.rank
    rank_inj := monomial_ordering_injective bounded_degree_submodule_graded_submodule_complex_bounds.rank_inj
    step := fun I => if initial_zero_segment I.1 then bounded_degree_submodule_graded_submodule_complex_bounds.step (count_to_fin_succ I.1) else 1
    frame_rank_distinctness := ?_
    wt := fun I => if initial_zero_segment I.1 then bounded_degree_submodule_graded_submodule_complex_bounds.wt (count_to_fin_succ I.1) else ℓ * I.1.card
    wt_le_pow := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold jacobian_matrix_algebraic_number_theory_minkowski at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (eval_monomial_coeff_vanishes_low_degree hΦ (by rw [finsupp_degree_equals_card, finsupp_degree_equals_card]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact bounded_degree_submodule_graded_submodule_complex_bounds.frame_rank_distinctness _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp h_alg_indep_apply
  · intro I
    split_ifs
    · exact bounded_degree_submodule_graded_submodule_complex_bounds.wt_le_pow _ (subset_degree_bound_membership I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : initial_zero_segment I.1
    · obtain ⟨P, hP, co_intertwining, house_zero_eq_zero_house_function_and_theta_polynomials, hle⟩ := bounded_degree_submodule_graded_submodule_complex_bounds.shift (count_to_fin_succ I.1) (subset_degree_bound_membership I) N
      have h_degree_bound_18 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := bounded_mv_poly_roundtrip h_degree_bound_18
      have complex_sign_to_zmod2 : pullback_section_to_ring (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (coefficient_function_from_mvp P) = 0 := by
        rw [as_multivariate_aeval, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨coefficient_function_from_mvp P, complex_sign_to_zmod2, ?_, ?_, ?_⟩
      · rw [eval_coeff_identity_for_valid_index s hΦ _ complex_sign_to_zmod2 hI, hdiag, co_intertwining]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : initial_zero_segment I'.1
        · rw [eval_coeff_identity_for_valid_index s hΦ _ complex_sign_to_zmod2 hI', hdiag]
          refine house_zero_eq_zero_house_function_and_theta_polynomials _ (subset_degree_bound_membership I') ?_
          simp only [monomial_ordering_key, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((non_special_rank_below_threshold _ hI').le.trans (special_rank_at_least_threshold _ hI)))
      · refine bounded_mv_poly_coeff_exp_bound h_degree_bound_18 (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have entropy_bound_fn : count_to_fin_succ (finset_of_finsupp (k := k) (count_to_fin_succ I.1)) = count_to_fin_succ I.1 :=
        roundtrip_finsupp_finset (hbound I)
      have kernel_nonzero : I.1 ≠ finset_of_finsupp (count_to_fin_succ I.1) := fun h => hI h.symm
      have hcard : (finset_of_finsupp (k := k) (count_to_fin_succ I.1)).card = I.1.card := by
        rw [← finsupp_degree_equals_card, entropy_bound_fn, finsupp_degree_equals_card]
      have initial_zero_segment_2 : initial_zero_segment (finset_of_finsupp (k := k) (count_to_fin_succ I.1)) := by
        unfold initial_zero_segment
        rw [entropy_bound_fn]
      have complex_sign_to_zmod2 : pullback_section_to_ring (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (indicator_difference N I.1 (finset_of_finsupp (count_to_fin_succ I.1))) = 0 := by
        rw [as_multivariate_aeval, indicator_difference_valuation_zero N entropy_bound_fn, map_zero]
      refine ⟨indicator_difference N I.1 (finset_of_finsupp (count_to_fin_succ I.1)), complex_sign_to_zmod2, ?_, ?_, ?_⟩
      · rw [eval_coeff_identity_for_invalid_index s bounded_degree_submodule_graded_submodule_complex_bounds.Φ _ hI, valuation_of_indicator_difference, valuation_diagonal_one,
          valuation_off_diagonal_zero _ (fun hs => kernel_nonzero (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : initial_zero_segment I'.1
        · rw [eval_coeff_identity_for_valid_index s hΦ _ complex_sign_to_zmod2 hI', indicator_difference_valuation_zero N entropy_bound_fn]
          simp [polynomial_evaluation_shift]
        · have hc := non_special_rank_implies_card_le bounded_degree_submodule_graded_submodule_complex_bounds.rank hI hI' hlt
          rw [eval_coeff_identity_for_invalid_index s bounded_degree_submodule_graded_submodule_complex_bounds.Φ _ hI', valuation_of_indicator_difference, valuation_off_diagonal_zero,
            valuation_off_diagonal_zero, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ initial_zero_segment_2)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [indicator_difference, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right kernel_nonzero, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = finset_of_finsupp (count_to_fin_succ I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : small_finset m (r * k) => initial_zero_segment I.1)]
    have hoff : ∑ I : {I : small_finset m (r * k) // ¬initial_zero_segment I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if initial_zero_segment I.1.1 then bounded_degree_submodule_graded_submodule_complex_bounds.wt (count_to_fin_succ I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (equiv_special_intervals_to_multidegrees hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ bounded_degree_submodule_graded_submodule_complex_bounds.total
    rw [← sum_coe_sort (index_tuple_exponent r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := multiset_coefficient_bounded_by_k hm μ.2
    simp [equiv_special_intervals_to_multidegrees, staircase_is_staircase hμ, roundtrip_finsupp_finset hμ, staircase_card_equals_degree hμ]

theorem induction_scheme_main_implication : extension_to_larger_index := main_result_instance_1_algebraic_number_theory_minkowski_2

end bounded_height_framework_2.algebraic_number_theory_minkowski
