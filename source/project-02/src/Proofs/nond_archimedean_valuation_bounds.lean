import Proofs.polynomial_matrix_construction

noncomputable section

open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.nond_archimedean_valuation_bounds

open sylvester_matrix_construction

private structure is_nond_archimedean_valuation {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  map_one : ν 1 = 1
  map_neg : ∀ x, ν (-x) = ν x
  map_add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  nonarchimedean_submul : ∀ x y, ν (x * y) ≤ ν x * ν y

private def mv_polynomial_coeff_sum_valuation {R σ : Type*} [CommRing R] (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, ν (p.coeff m)

section good_hypothesis

variable {R σ : Type*} [CommRing R] {ν : R → ℕ}

private theorem measure_sum_le_of_pointwise_le (hν : is_nond_archimedean_valuation ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν hν.map_zero.le hν.map_add_le s f

private theorem valuation_finset_prod_le (hν : is_nond_archimedean_valuation ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) :=
  Finset.le_prod_of_submultiplicative ν hν.map_one.le hν.nonarchimedean_submul s f

private theorem coeff_sum_extend_support_nond_archimedean_valuation_bounds (hν : is_nond_archimedean_valuation ν) {p : MvPolynomial σ R}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    mv_polynomial_coeff_sum_valuation ν p = ∑ m ∈ S, ν (p.coeff m) := by
  unfold mv_polynomial_coeff_sum_valuation
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, hν.map_zero]

private theorem coeff_sum_monomial_nond_archimedean_valuation_bounds (hν : is_nond_archimedean_valuation ν) (s : σ →₀ ℕ) (c : R) :
    mv_polynomial_coeff_sum_valuation ν (monomial s c) = ν c := by
  classical
  rw [coeff_sum_extend_support_nond_archimedean_valuation_bounds hν support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeff_valuation_le_coeff_sum (hν : is_nond_archimedean_valuation ν) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : ν (p.coeff m) ≤ mv_polynomial_coeff_sum_valuation ν p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, hν.map_zero]
    exact Nat.zero_le _

private theorem coeff_sum_zero_nond_archimedean_valuation_bounds :
    mv_polynomial_coeff_sum_valuation ν (0 : MvPolynomial σ R) = 0 := by
  simp [mv_polynomial_coeff_sum_valuation]

private theorem coeff_sum_add_le_nond_archimedean_valuation_bounds [DecidableEq σ] (hν : is_nond_archimedean_valuation ν)
    (p q : MvPolynomial σ R) :
    mv_polynomial_coeff_sum_valuation ν (p + q) ≤ mv_polynomial_coeff_sum_valuation ν p + mv_polynomial_coeff_sum_valuation ν q := by
  rw [coeff_sum_extend_support_nond_archimedean_valuation_bounds hν support_add,
    coeff_sum_extend_support_nond_archimedean_valuation_bounds hν (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_extend_support_nond_archimedean_valuation_bounds hν (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact hν.map_add_le _ _

private theorem coeff_sum_is_valuation [DecidableEq σ] (hν : is_nond_archimedean_valuation ν) :
    is_nond_archimedean_valuation (mv_polynomial_coeff_sum_valuation (σ := σ) ν) where
  map_zero := coeff_sum_zero_nond_archimedean_valuation_bounds
  map_one := by
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 by rw [← C_1, C_apply],
      coeff_sum_monomial_nond_archimedean_valuation_bounds hν, hν.map_one]
  map_neg p := by
    simp only [mv_polynomial_coeff_sum_valuation, support_neg, coeff_neg, hν.map_neg]
  map_add_le := coeff_sum_add_le_nond_archimedean_valuation_bounds hν
  nonarchimedean_submul p q := by
    have h : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
        monomial (a + b) (p.coeff a * q.coeff b) := by
      conv_lhs => rw [p.as_sum, q.as_sum]
      rw [Finset.sum_mul_sum]
      simp only [monomial_mul_monomial]
    have hsum := fun {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ R) =>
      Finset.le_sum_of_subadditive (mv_polynomial_coeff_sum_valuation ν) (coeff_sum_zero_nond_archimedean_valuation_bounds).le
        (coeff_sum_add_le_nond_archimedean_valuation_bounds hν) s f
    rw [h]
    calc _ ≤ ∑ a ∈ p.support, mv_polynomial_coeff_sum_valuation ν
          (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) := hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          mv_polynomial_coeff_sum_valuation ν (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, ν (p.coeff a) * ν (q.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [coeff_sum_monomial_nond_archimedean_valuation_bounds hν]
          exact hν.nonarchimedean_submul _ _
      _ = mv_polynomial_coeff_sum_valuation ν p * mv_polynomial_coeff_sum_valuation ν q := by
        rw [mv_polynomial_coeff_sum_valuation, mv_polynomial_coeff_sum_valuation, Finset.sum_mul_sum]

private theorem int_nat_abs_is_valuation : is_nond_archimedean_valuation Int.natAbs where
  map_zero := rfl
  map_one := rfl
  map_neg := Int.natAbs_neg
  map_add_le := Int.natAbs_add_le
  nonarchimedean_submul x y := (Int.natAbs_mul x y).le

private theorem det_valuation_bound_nond_archimedean_valuation_bounds {n : Type*} [Fintype n] [DecidableEq n] (hν : is_nond_archimedean_valuation ν)
    (M : Matrix n n R) {E : ℕ} (hE : ∀ i j, ν (M i j) ≤ E) :
    ν M.det ≤ (Fintype.card n).factorial * E ^ Fintype.card n := by
  rw [det_apply]
  refine (measure_sum_le_of_pointwise_le hν _ _).trans ?_
  calc ∑ τ : Equiv.Perm n, ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ alg_hom : Equiv.Perm n, E ^ Fintype.card n := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have hs : ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = ν (∏ i, M (τ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
          · rw [one_smul]
          · rw [Units.neg_smul, one_smul, hν.map_neg]
        rw [hs]
        refine (valuation_finset_prod_le hν _ _).trans ?_
        exact (Finset.prod_le_pow_card _ _ _ fun i _ => hE _ _).trans_eq (by rw [Finset.card_univ])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

end good_hypothesis

private theorem coeff_sum_nat_abs_is_valuation :
    is_nond_archimedean_valuation (mv_polynomial_coeff_sum_valuation (σ := Fin 3 →₀ ℕ) Int.natAbs) :=
  coeff_sum_is_valuation int_nat_abs_is_valuation

private theorem double_coeff_sum_is_valuation :
    is_nond_archimedean_valuation (mv_polynomial_coeff_sum_valuation (σ := Fin 3) (mv_polynomial_coeff_sum_valuation (σ := Fin 3 →₀ ℕ) Int.natAbs)) :=
  coeff_sum_is_valuation coeff_sum_nat_abs_is_valuation

private theorem partial_derivative_natAbs_degree_bound (δ : ℕ) (i : Fin 3) :
    mv_polynomial_coeff_sum_valuation (mv_polynomial_coeff_sum_valuation Int.natAbs) (pderiv i (elementary_symmetric_poly δ)) ≤ (antidiag_finsupp_fin3 δ).card * δ := by
  rw [elementary_symmetric_poly, map_sum]
  refine (measure_sum_le_of_pointwise_le double_coeff_sum_is_valuation _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [pderiv_monomial, coeff_sum_monomial_nond_archimedean_valuation_bounds coeff_sum_nat_abs_is_valuation, one_mul]
  refine (coeff_sum_nat_abs_is_valuation.nonarchimedean_submul _ _).trans ?_
  have h1 : mv_polynomial_coeff_sum_valuation Int.natAbs (X μ) = 1 := by
    rw [X, coeff_sum_monomial_nond_archimedean_valuation_bounds int_nat_abs_is_valuation]
    rfl
  have h2 : ((μ i : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ) = monomial 0 ((μ i : ℕ) : ℤ) := by
    rw [← C_apply, map_natCast]
  have h3 : μ i ≤ δ := by
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [← hμ.1]
    exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h1, one_mul, h2, coeff_sum_monomial_nond_archimedean_valuation_bounds int_nat_abs_is_valuation, Int.natAbs_natCast]
  exact h3

private theorem homogeneous_iterated_pderiv_coefficient_natAbs_bound (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) (j : Fin 3) :
    mv_polynomial_coeff_sum_valuation (mv_polynomial_coeff_sum_valuation Int.natAbs) (homogeneous_iterated_pderiv n α F j) ≤ (antidiag_finsupp_fin3 n).card * mv_polynomial_coeff_sum_valuation (mv_polynomial_coeff_sum_valuation Int.natAbs) F := by
  unfold homogeneous_iterated_pderiv
  refine (measure_sum_le_of_pointwise_le double_coeff_sum_is_valuation _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [one_mul]
  split_ifs
  · rw [coeff_sum_monomial_nond_archimedean_valuation_bounds coeff_sum_nat_abs_is_valuation]
    exact coeff_valuation_le_coeff_sum coeff_sum_nat_abs_is_valuation F μ
  · rw [double_coeff_sum_is_valuation.map_zero]
    exact Nat.zero_le _

private def degree_error_bound (δ : ℕ) : ℕ :=
  (antidiag_finsupp_fin3 δ).card * δ +
    6 * ((antidiag_finsupp_fin3 (δ - 1)).card * ((antidiag_finsupp_fin3 δ).card * δ)) ^ 3

private theorem matrix_construction_degree_error_bound (δ : ℕ) (r : index_type_for_matrix_construction δ) :
    mv_polynomial_coeff_sum_valuation (mv_polynomial_coeff_sum_valuation Int.natAbs) (matrix_entry_from_polynomial_and_index δ (elementary_symmetric_poly δ) r) ≤ degree_error_bound δ := by
  rcases r with ⟨i, β⟩ | α
  · simp only [matrix_entry_from_polynomial_and_index]
    refine (double_coeff_sum_is_valuation.nonarchimedean_submul _ _).trans ?_
    rw [coeff_sum_monomial_nond_archimedean_valuation_bounds coeff_sum_nat_abs_is_valuation, coeff_sum_nat_abs_is_valuation.map_one,
      one_mul]
    exact (partial_derivative_natAbs_degree_bound δ i).trans (Nat.le_add_right _ _)
  · simp only [matrix_entry_from_polynomial_and_index]
    refine (det_valuation_bound_nond_archimedean_valuation_bounds double_coeff_sum_is_valuation _
      (E := (antidiag_finsupp_fin3 (δ - 1)).card * ((antidiag_finsupp_fin3 δ).card * δ))
      fun i j => ?_).trans ?_
    · exact (homogeneous_iterated_pderiv_coefficient_natAbs_bound _ _ _ _).trans
        (Nat.mul_le_mul_left _ (partial_derivative_natAbs_degree_bound δ i))
    · rw [Fintype.card_fin]
      exact Nat.le_add_left _ _

theorem determinant_coefficient_sum_exponential_bound {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ m ∈ (determinant_of_submatrix_sylvester δ).support, ((determinant_of_submatrix_sylvester δ).coeff m).natAbs ≤
      2 ^ (3 * δ) ^ 5 := by
  have det_bound_divisibility : mv_polynomial_coeff_sum_valuation Int.natAbs (determinant_of_submatrix_sylvester δ) ≤
      (Fintype.card (doubled_antidiag_fin3 δ)).factorial * degree_error_bound δ ^ Fintype.card (doubled_antidiag_fin3 δ) := by
    refine det_valuation_bound_nond_archimedean_valuation_bounds coeff_sum_nat_abs_is_valuation _ fun c γ => ?_
    exact (coeff_valuation_le_coeff_sum coeff_sum_nat_abs_is_valuation _ γ.1).trans
      (matrix_construction_degree_error_bound δ _)
  refine det_bound_divisibility.trans ?_
  have hN : Fintype.card (doubled_antidiag_fin3 δ) = (2 * δ - 2).choose 2 := by
    rw [Fintype.card_coe, antidiag_fin3_cardinality, show 2 * δ - 4 + 2 = 2 * δ - 2 by omega]
  rw [hN]
  set N := (2 * δ - 2).choose 2
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hcard : ∀ n, (antidiag_finsupp_fin3 n).card ≤ 2 ^ (n + 2) := fun n => by
    rw [antidiag_fin3_cardinality]
    exact Nat.choose_le_two_pow _ _
  have hA : (antidiag_finsupp_fin3 δ).card * δ ≤ 2 ^ (2 * δ + 2) := by
    calc (antidiag_finsupp_fin3 δ).card * δ ≤ 2 ^ (δ + 2) * 2 ^ δ :=
          Nat.mul_le_mul (hcard δ) Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * δ + 2) := by rw [← pow_add]; ring_nf
  have hB : (antidiag_finsupp_fin3 (δ - 1)).card * ((antidiag_finsupp_fin3 δ).card * δ) ≤
      2 ^ (3 * δ + 3) := by
    calc _ ≤ 2 ^ (δ + 1) * 2 ^ (2 * δ + 2) :=
          Nat.mul_le_mul ((hcard _).trans (house_pow_le_pow_house _ _ (by omega))) hA
      _ = 2 ^ (3 * δ + 3) := by rw [← pow_add]; ring_nf
  have hE : degree_error_bound δ ≤ 2 ^ (9 * δ + 12) := by
    unfold degree_error_bound
    have h3 : ((antidiag_finsupp_fin3 (δ - 1)).card * ((antidiag_finsupp_fin3 δ).card * δ)) ^ 3 ≤
        2 ^ (9 * δ + 9) :=
      (Nat.pow_le_pow_left hB 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h4 : 2 ^ (2 * δ + 2) ≤ 2 ^ (9 * δ + 9) := house_pow_le_pow_house _ _ (by omega)
    calc _ ≤ 2 ^ (9 * δ + 9) + 6 * 2 ^ (9 * δ + 9) := Nat.add_le_add (hA.trans h4) (by omega)
      _ ≤ 2 ^ (9 * δ + 12) := by
        have z_sub_x_ne_zero : 2 ^ (9 * δ + 12) = 8 * 2 ^ (9 * δ + 9) := by
          rw [show 9 * δ + 12 = 3 + (9 * δ + 9) by omega, pow_add]
          norm_num
        omega
  have hN2 : N ≤ 2 ^ (2 * δ) :=
    (Nat.choose_le_two_pow _ _).trans (house_pow_le_pow_house _ _ (by omega))
  have ideal_power_membership_2 : N ≤ 4 * δ ^ 2 :=
    (Nat.choose_le_pow _ _).trans (by
      calc (2 * δ - 2) ^ 2 ≤ (2 * δ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * δ ^ 2 := by ring)
  have cone_hypothesis : N * degree_error_bound δ ≤ 2 ^ (11 * δ + 12) :=
    (Nat.mul_le_mul hN2 hE).trans_eq (by rw [← pow_add]; ring_nf)
  have exp_nilpotent_intertiner : (11 * δ + 12) * (4 * δ ^ 2) ≤ (3 * δ) ^ 5 := by
    have h2 : 4 ≤ δ ^ 2 := by nlinarith
    have h3 : 2 * δ ^ 2 ≤ δ ^ 3 := by nlinarith
    have h5 : 4 * δ ^ 3 ≤ δ ^ 5 := by nlinarith
    nlinarith
  calc N.factorial * degree_error_bound δ ^ N ≤ N ^ N * degree_error_bound δ ^ N :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    _ = (N * degree_error_bound δ) ^ N := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (11 * δ + 12)) ^ N := Nat.pow_le_pow_left cone_hypothesis N
    _ = 2 ^ ((11 * δ + 12) * N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (3 * δ) ^ 5 := house_pow_le_pow_house _ _ ((Nat.mul_le_mul_left _ ideal_power_membership_2).trans exp_nilpotent_intertiner)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.nond_archimedean_valuation_bounds
