import Proofs.weighted_poly_irreducibility_2
import Proofs.polynomial_derivative_identities
import Proofs.poly_degree_bound_pred
import Proofs.valuation_derivative_laws

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial

namespace irreducible_factorization_statement

variable {K : Type} [Field K]

theorem roundtrip (a N : ℕ) (G : K[X][X]) : eval_C0 (weighted_homogenization_irreducibility_height_bounds a N G) = G := by
  simp only [eval_C0, weighted_homogenization_irreducibility_height_bounds, Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.algebraMap_apply]

theorem derivative_commutes_homogenization_roundtrip_derivatives (P : MvPolynomial (Fin 3) K) : derivative (eval_C0 P) = eval_C0 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [eval_C0]
  | add P Q hP hQ => simp only [eval_C0, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [eval_C0, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem D_operator_commutes (P : MvPolynomial (Fin 3) K) : D.coeff_derivative_sum (eval_C0 P) = eval_C0 (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [eval_C0, Polynomial.algebraMap_apply, D.derivative_of_constant_root_height_bounds_3]
  | add P Q hP hQ => simp only [eval_C0, map_add, D.derivative_additive_root_height_bounds_3_4] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [eval_C0, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simp [MvPolynomial.pderiv_X, D.derivative_mul_C, hP]; ring
    · simp [MvPolynomial.pderiv_X, D.derivative_mul_X_root_height_bounds_3, hP]; ring
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP

theorem weighted_homogeneous_decomposition_homogenization_roundtrip_derivatives (P : MvPolynomial (Fin 3) K) :
    eval_C0 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 0) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [eval_C0, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem weighted_homogeneous_divisibility_homogenization_roundtrip_derivatives {a N d e : ℕ} (hN : 1 ≤ N) {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) d) (hd : d = 2 * N * e) : D.nnreal_weighted_index a e (eval_C0 P) := by
  rw [D.iff_coefficient_bound]
  intro i j hij
  rw [weighted_homogeneous_decomposition_homogenization_roundtrip_derivatives, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
        rw [show weight_vector_irreducibility_height_bounds_3 a N 0 = 2 * N from rfl, show weight_vector_irreducibility_height_bounds_3 a N 1 = 2 * N * a from rfl, show weight_vector_irreducibility_height_bounds_3 a N 2 = 1 from rfl,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hd] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have key : 2 * N * (m 0 + a * m 1) ≤ 2 * N * e := by rw [← hw]; nlinarith [Nat.zero_le (m 2)]
        exact_mod_cast Nat.le_of_mul_le_mul_left key (by omega)
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hm0; exact (hm0 (by simp)).elim

theorem adjoin_root_norm_degree_bound {a N : ℕ} {G : K[X][X]} (hm : G.Monic) (total_coeff_degree : G.natDegree = N) (hN : 1 ≤ N)
    (hw : D.nnreal_weighted_index a (a * N) G) : (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))).natDegree ≤ a * N * (N - 1) := by
  have hw' : D.nnreal_weighted_index a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : D.nnreal_weighted_index a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (D.auxiliary_weight_bounds_hold K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  have h1 := D.main_result_6 K a N (a * (N - 1)) G (derivative G) hm total_coeff_degree hw' hd N le_rfl
  rw [Nat.sub_self] at h1
  have hnorm : Algebra.norm K[X] (AdjoinRoot.mk G (derivative G)) = C ((-1) ^ G.natDegree) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, Matrix.det_eq_sign_charpoly_coeff]
    simp
  rw [hnorm]
  calc _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ N * (a * (N - 1)) := h1
    _ = a * N * (N - 1) := by ring

end irreducible_factorization_statement

theorem irreducible_factorization_main_result : irreducible_factorization_statement := by
  intro p _ K _ _ a N l G C0 hD hirr hC
  have hm := hD.shape.monic
  have total_coeff_degree := hD.shape.deg
  have hN := hD.N2
  have hw : D.nnreal_weighted_index a (a * N) G := by
    intro i hi
    have epsilon_bound_v2 : i ≤ N := total_coeff_degree ▸ le_natDegree_of_ne_zero hi
    have h : (G.coeff i).natDegree + a * i ≤ a * N :=
      calc (G.coeff i).natDegree + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right (hD.shape.wt i) _
        _ = a * N := by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2]
    exact_mod_cast h
  have h1 : eval_C0 (MvPolynomial.pderiv 1 (weighted_homogenization_irreducibility_height_bounds a N G)) = derivative G := by
    rw [← irreducible_factorization_statement.derivative_commutes_homogenization_roundtrip_derivatives, irreducible_factorization_statement.roundtrip]
  have h0 : eval_C0 (MvPolynomial.pderiv 0 (weighted_homogenization_irreducibility_height_bounds a N G)) = D.coeff_derivative_sum G := by
    rw [← irreducible_factorization_statement.D_operator_commutes, irreducible_factorization_statement.roundtrip]
  have h2 := irreducible_factorization_statement.roundtrip a N G
  have hX1 : eval_C0 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [eval_C0]
  have h_log_height_nonneg_3 : eval_C0 (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = C X := by simp [eval_C0]
  refine ⟨D.resultant_correction_poly G hm, ?_⟩
  refine ⟨hD.a1, hN, hm, total_coeff_degree, hw, hirr, rfl, hD.ne, irreducible_factorization_statement.adjoin_root_norm_degree_bound hm total_coeff_degree (by omega) hw,
    D.correction_poly_weighted_homogeneous D.auxiliary_weight_bounds_hold D.main_result_6 hm total_coeff_degree (by omega) hw,
    D.resultant_divisibility_root_height_bounds_3 G hm, ?_, ?_, ?_, ?_⟩
  · have := irreducible_factorization_statement.weighted_homogeneous_divisibility_homogenization_roundtrip_derivatives (e := p * a * N) (by omega) hC.hom (by ring)
    exact_mod_cast this
  · rw [irreducible_factorization_statement.derivative_commutes_homogenization_roundtrip_derivatives, hC.discriminant_of_z 1]
    simp only [eval_C0] at h1 h2 hX1 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, hX1]
  · rw [irreducible_factorization_statement.D_operator_commutes, hC.discriminant_of_z 0]
    simp only [eval_C0] at h0 h2 h_log_height_nonneg_3 ⊢
    simp only [map_sub, map_mul, map_pow, h0, h2, h_log_height_nonneg_3, D.point_to_local_hom]
  · refine ⟨(l : K[X][X]), -1, fun h hΔ hn => hD.R h hΔ ?_⟩
    rwa [neg_one_mul, ← sub_eq_add_neg] at hn

end bounded_height_framework.irreducibility_height_bounds
