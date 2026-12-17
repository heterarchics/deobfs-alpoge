module
public import Proofs.galois_torsion_height

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix

private lemma cube_root_of_unity_exists_mod_p {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  refine ⟨u, ?_⟩
  have h_poly_ineq_2 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have kernel_nonzero : (u : ZMod p) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.1 h, orderOf_one] at hu
    norm_num at hu
  have H_product_rule : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h_poly_ineq_2
  rcases mul_eq_zero.1 H_product_rule with h | h
  · exact absurd (sub_eq_zero.1 h) kernel_nonzero
  · exact h

private lemma nonzero_offdiag_entry {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) :
    J 1 0 ≠ 0 := by
  intro hc
  have pred_trace : J 1 1 = -J 0 0 := by
    have := left_kernel_of_one_minus_eps.1
    rw [trace_fin_two] at this
    linear_combination this
  apply left_kernel_of_one_minus_eps.2 (J 0 0)
  rw [det_fin_two, hc, pred_trace]
  ring

private lemma centralizer_is_linear_combination {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J)
    (hcomm : g * J = J * g) : ∃ x y : ZMod p, g = x • 1 + y • J := by
  have hc := nonzero_offdiag_entry left_kernel_of_one_minus_eps
  have pred_trace : J 1 1 = -J 0 0 := by
    have := left_kernel_of_one_minus_eps.1
    rw [trace_fin_two] at this
    linear_combination this
  have block_matrix_product_first_entry := congrFun (congrFun hcomm 0) 0
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun hcomm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at block_matrix_product_first_entry frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  refine ⟨g 0 0 - J 0 0 * (g 1 0 / J 1 0), g 1 0 / J 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ring
  · linear_combination block_matrix_product_first_entry
  · linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant

private lemma trace_zero_cayley_hamilton {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (pred_trace : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have hd_one_one : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at pred_trace
    linear_combination pred_trace
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, det_fin_two, hd_one_one] <;> ring

private lemma det_linear_combination_trace_zero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (pred_trace : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J).det = x ^ 2 + J.det * y ^ 2 := by
  have hd_one_one : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at pred_trace
    linear_combination pred_trace
  simp [det_fin_two, hd_one_one]
  ring

private lemma cube_linear_combination_trace_zero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (pred_trace : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J) ^ 3 =
      (x ^ 3 - 3 * J.det * x * y ^ 2) • 1 + (3 * x ^ 2 * y - J.det * y ^ 3) • J := by
  have h_period_domain_exists := trace_zero_cayley_hamilton pred_trace
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, smul_smul, h_period_domain_exists, mul_assoc]
  module

theorem matrix_order_three_implies_identity_main : matrix_order_three_implies_identity := by
  intro p _ hp J g left_kernel_of_one_minus_eps det_bound_divisibility bounded_dep_constant h_poly_ineq_2
  have hcomm : g * J = J * g := by
    rcases bounded_dep_constant with h | h
    · exact h
    have hsq : g ^ 2 * J = J * g ^ 2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have hg : g = g ^ 2 * g ^ 2 := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, h_poly_ineq_2, one_mul]
    rw [hg, mul_assoc, hsq, ← mul_assoc, hsq, mul_assoc]
  obtain ⟨x, y, rfl⟩ := centralizer_is_linear_combination left_kernel_of_one_minus_eps hcomm
  rw [cube_linear_combination_trace_zero left_kernel_of_one_minus_eps.1] at h_poly_ineq_2
  rw [det_linear_combination_trace_zero left_kernel_of_one_minus_eps.1] at det_bound_divisibility
  have hc := nonzero_offdiag_entry left_kernel_of_one_minus_eps
  have block_matrix_product_first_entry := congrFun (congrFun h_poly_ineq_2 0) 0
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h_poly_ineq_2 1) 0
  simp at block_matrix_product_first_entry frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have hQ : 3 * x ^ 2 * y - J.det * y ^ 3 = 0 := frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.resolve_right hc
  rw [hQ, zero_mul, add_zero] at block_matrix_product_first_entry
  by_cases hy : y = 0
  · subst hy
    have hx : x = 1 := by
      linear_combination (-x) * det_bound_divisibility + block_matrix_product_first_entry
    simp [hx]
  · exfalso
    have hsq : J.det * y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - J.det * y ^ 2) = 0 := by linear_combination hQ
      linear_combination -(mul_eq_zero.1 this).resolve_left hy
    obtain ⟨ω, hω⟩ := cube_root_of_unity_exists_mod_p hp
    apply left_kernel_of_one_minus_eps.2 ((2 * ω + 1) * x / y)
    field_simp
    linear_combination (4 * x ^ 2) * hω + hsq

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
