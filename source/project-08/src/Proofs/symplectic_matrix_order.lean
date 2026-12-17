module
public import Proofs.galois_torsion_height

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix

private lemma singular_commuting_matrix_is_zero {p : ℕ} [Fact p.Prime]
    {J N : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hc : N * J = J * N)
    (hd : N.det = 0) : N = 0 := by
  obtain ⟨pred_trace, hns⟩ := left_kernel_of_one_minus_eps
  rw [Matrix.trace_fin_two] at pred_trace
  rw [Matrix.det_fin_two] at hd
  have nonneg_product_2 : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have hd_one_one : J 1 1 = -J 0 0 := by linear_combination pred_trace
  have c1_nonneg : J 1 0 ≠ 0 := by
    intro h0
    apply hns (J 0 0)
    rw [nonneg_product_2, hd_one_one, h0]
    ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun hc 1) 0
  have block_matrix_product_first_entry := congrFun (congrFun hc 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant block_matrix_product_first_entry
  rw [hd_one_one] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have hsq : (J 1 0 * N 0 0 - J 0 0 * N 1 0) ^ 2 + J.det * N 1 0 ^ 2 = 0 := by
    rw [nonneg_product_2, hd_one_one]
    linear_combination (J 1 0) ^ 2 * hd - (J 1 0 * N 0 0) * frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant + (J 1 0 * N 1 0) * block_matrix_product_first_entry
  have h_cross_nonneg : N 1 0 = 0 := by
    by_contra hn
    apply hns ((J 1 0 * N 0 0 - J 0 0 * N 1 0) / N 1 0)
    rw [div_pow]
    field_simp
    linear_combination hsq
  rw [h_cross_nonneg] at hsq frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant block_matrix_product_first_entry
  have h_n_zero_zero : N 0 0 = 0 := by
    have : (J 1 0 * N 0 0) ^ 2 = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left c1_nonneg
  have h_n_zero : N 0 1 = 0 := by
    have : J 1 0 * N 0 1 = 0 := by linear_combination block_matrix_product_first_entry
    exact (mul_eq_zero.mp this).resolve_left c1_nonneg
  have h_n_one_one : N 1 1 = 0 := by
    have : J 1 0 * N 1 1 = 0 := by linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant + J 1 0 * h_n_zero_zero
    exact (mul_eq_zero.mp this).resolve_left c1_nonneg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_n_zero_zero, h_n_zero, h_cross_nonneg, h_n_one_one]

private lemma order_p_element_is_identity {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hc : g * J = J * g) (hg : g ^ p = 1) : g = 1 := by
  have pow_le_house_pow : (g - 1) * J = J * (g - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have house_pow_le_pow_house : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right g), hg, one_pow, sub_self]
  have det_bound_divisibility : (g - 1).det = 0 := by
    have := congrArg Matrix.det house_pow_le_pow_house
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  exact sub_eq_zero.mp (singular_commuting_matrix_is_zero left_kernel_of_one_minus_eps pow_le_house_pow det_bound_divisibility)

private lemma anticommuting_order_p_implies_commuting {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : g * J = -(J * g)) (hg : g ^ p = 1) :
    g * J = J * g := by
  have hsq : Commute (g ^ 2) J := by
    show g ^ 2 * J = J * g ^ 2
    rw [pow_two, mul_assoc, ha, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]
  have hodd : 2 * ((p + 1) / 2) = p + 1 :=
    Nat.two_mul_div_two_of_even ((Fact.out : p.Prime).odd_of_ne_two hp2).add_one
  have hgg : (g ^ 2) ^ ((p + 1) / 2) = g := by rw [← pow_mul, hodd, pow_succ, hg, one_mul]
  have := (hsq.pow_left ((p + 1) / 2)).eq
  rwa [hgg] at this

theorem matrix_order_p_implies_identity_main : matrix_order_p_implies_identity := by
  intro p _ hp2 J g left_kernel_of_one_minus_eps gj_nonneg hg
  rcases gj_nonneg with hc | ha
  · exact order_p_element_is_identity left_kernel_of_one_minus_eps hc hg
  · have hc := anticommuting_order_p_implies_commuting hp2 ha hg
    have h2 : (2 : ZMod p) • (J * g) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have := ZMod.prime_ne_zero p 2 hp2
      simpa using this
    have h_j_le_span : J * g = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    have h_det_bound_2 : J.det ≠ 0 := by simpa using left_kernel_of_one_minus_eps.2 0
    have h_det_eq_5 : g.det = 0 := by
      have := congrArg Matrix.det h_j_le_span
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h_det_bound_2
    have := congrArg Matrix.det hg
    rw [Matrix.det_pow, h_det_eq_5, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_one] at this
    exact absurd this zero_ne_one

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
