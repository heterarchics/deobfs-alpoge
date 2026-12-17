module

public import Proofs.complexity_bound_instance

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.smooth_number_induction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
noncomputable section

lemma function_positive_smooth_number_induction (w : ℕ) : 0 < r_log_bound w := pow_pos (Nat.succ_pos _) 3

lemma rank_mono_2 {w w' : ℕ} (e : w ≤ w') : r_log_bound w ≤ r_log_bound w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma function_double_bound (w : ℕ) : r_log_bound (2 * w) ≤ 8 * r_log_bound w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc r_log_bound (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * r_log_bound w := by rw [mul_pow, r_log_bound]; norm_num

lemma clog_two_le_four_d {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {dual_basis_structure_galois_valuation_descent : Frame} {T h i : ℕ} {p q : box_parameter} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma step_le_smooth_number_induction_2 (H : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i p W N τ u) (e : p.Le q) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + q.poly_range_in_domain) h) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i q W N τ u :=
  fun Q J coproduct_type Kv _ _ _ _ a b c d => (H Q J coproduct_type Kv a b c d).mono e hF

lemma fourADnu_pow_monotone (H : box_bound_no_Q dual_basis_structure_galois_valuation_descent T h i p N τ u) (e : p.Le q) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + q.poly_range_in_domain) h) : box_bound_no_Q dual_basis_structure_galois_valuation_descent T h i q N τ u :=
  fun J coproduct_type Kv _ _ _ b c d => (H J coproduct_type Kv b c d).mono e hF

lemma weakens_params (H : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i p W' N' τ' u' :=
  fun Q J coproduct_type Kv _ _ _ _ a' b' c' d' => H Q J coproduct_type Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma base_case_smooth_number_induction (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hτ hu
  refine Box.of_le_pow_two ?_ fun x => is_sign_type_value.prod_2 fun g => is_sign_type_value.prod_2 fun q => is_sign_type_value.is_unit_of_is_unit_submodule _
  let := Val.nil_list
  have one : is_pi_partial_homeomorph (1002 * (N * b * (k + 1) ^ 2)) (homogeneous_prime_annihilator (J := J) (coproduct_type := coproduct_type) (Kv := Kv)) := complexity_bound_via_parameters_circuit_complexity_encoding left_kernel_of_one_minus_eps hN (by omega)
  exact uniformly_expressible_family.implies_loc (degree_monotone_circuit_complexity_encoding (measurable_finprod fun q : Q => measurable_precompose one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma step_up_smooth_number_induction_2 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hτ ratio_le_sum_cross
  have h5 : (card coproduct_type + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card coproduct_type + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have h_witness_exists_2 : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((recursive_complexity_bound_instance T η Q J coproduct_type Kv (left_kernel_of_one_minus_eps.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ ratio_le_sum_cross)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card coproduct_type + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ h_witness_exists_2
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card coproduct_type + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ h_witness_exists_2
  · simpa [bool_vec] using hQ
  · simp [bool_vec]
  · simp

lemma step_up_smooth_number_induction_3 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i p 3 (16 * N') T u) :
    box_bound_no_Q dual_basis_structure_galois_valuation_descent T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J coproduct_type Kv _ _ _ left_kernel_of_one_minus_eps hτ ratio_le_sum_cross
  have power_sum_product_bound : ∀ e ≤ 12, (card coproduct_type + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have threshold_power : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((complexity_bound_with_exponential_growth T N' J coproduct_type Kv hT (left_kernel_of_one_minus_eps.trans hN) h1 ?_).mono (threshold_power _ (power_sum_product_bound 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) ratio_le_sum_cross)
  · exact (Nat.mul_le_mul_left _ (power_sum_product_bound 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact threshold_power _ (by simpa using power_sum_product_bound 1 (by norm_num))

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.smooth_number_induction
