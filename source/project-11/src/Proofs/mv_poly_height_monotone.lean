import Proofs.integral_closure_height

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open MvPolynomial
variable {σ : Type}

private theorem eval_map_coefficient_identity (P : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height P = multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P := rfl

theorem aeval_monomial_degree_bound_number_field_height_closure {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, size_constraints X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [eval_map_coefficient_identity, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (multivariate_polynomial_homogeneous.coeff_nat_abs_mul_le _ _).trans ?_
    rw [multivariate_polynomial_homogeneous.nat_abs_sum_C_multivariate_polynomial_homogeneous]
    refine Nat.mul_le_mul_left _ ((multivariate_polynomial_homogeneous.coeff_nat_abs_finset_prod_le _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (multivariate_polynomial_homogeneous.coeff_nat_abs_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem polynomial_height_closure_props_instance : polynomial_height_closure_props := by
  intro σ X a b P P' hX
  have h_log_height_nonneg_3 : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right h_log_height_nonneg_3 hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_neg P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (P + P') ≤ X ^ max a b + X ^ max a b :=
          (multivariate_polynomial_homogeneous.coeff_nat_abs_add_le _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right h_log_height_nonneg_3 (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right h_log_height_nonneg_3 (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (multivariate_polynomial_homogeneous.coeff_nat_abs_mul_le _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (multivariate_polynomial_homogeneous.coeff_nat_abs_finset_sum_le _ _).trans ?_
      calc ∑ m ∈ P.support, multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [multivariate_polynomial_homogeneous.coeff_nat_abs_monomial, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (multivariate_polynomial_homogeneous.nat_le_pow_self_multivariate_polynomial_homogeneous hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((aeval_monomial_degree_bound_number_field_height_closure Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (multivariate_polynomial_homogeneous.coeff_nat_abs_finset_sum_le _ _).trans ?_
      calc ∑ m ∈ P.support, multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (aeval_monomial_degree_bound_number_field_height_closure Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_log_height_nonneg_3 (hm m hm')))
        _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem pow_monotone_both_args {X X' b b' : ℕ} (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow h_idempotent_eq (hX.trans h_idempotent_eq) hb

theorem size_constraints.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : size_constraints X b P) (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X') (hb : b ≤ b') : size_constraints X' b' P :=
  ⟨h.1.trans hb, h.2.trans (pow_monotone_both_args hX h_idempotent_eq hb)⟩

theorem poly_of_mv_poly_bounded_algebraic_height_bounds_5.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b q) (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hb : b ≤ b') : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_idempotent_eq hb⟩

def galois_descent_data_galois_descent_heights.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X')
    (hb : b ≤ b') : galois_descent_data_galois_descent_heights X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (pow_monotone_both_args hX h_idempotent_eq hb),
    fun i j => (S.inv.2.2.2 i j).trans (pow_monotone_both_args hX h_idempotent_eq hb)⟩
  scale := S.scale
  scale_nonzero_bound := ⟨S.scale_nonzero_bound.1, S.scale_nonzero_bound.2.trans (pow_monotone_both_args hX h_idempotent_eq hb)⟩
  eqn := S.eqn
  monic_height_bound := fun i => ⟨(S.monic_height_bound i).1, (S.monic_height_bound i).2.1.mono hX h_idempotent_eq hb, (S.monic_height_bound i).2.2⟩

theorem monotonicity_property_holds : monotonicity_in_parameters_number_field_height_closure :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_idempotent_eq hb => ⟨S.mono (by omega) h_idempotent_eq hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_idempotent_eq hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_idempotent_eq hκ, he⟩⟩

end multivariate_polynomial_homogeneous.number_field_height_closure
