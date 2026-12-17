module
public import Proofs.circuit_complexity_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
noncomputable section

lemma positivity_smooth_number_induction (w : ℕ) : 0 < is_pow_of_succ w := by
  unfold is_pow_of_succ; positivity

lemma rank_monotone_in_naturals {w w' : ℕ} (e : w ≤ w') : is_pow_of_succ w ≤ is_pow_of_succ w' := by
  unfold is_pow_of_succ; gcongr

lemma double_bound (w : ℕ) : is_pow_of_succ (2 * w) ≤ 8 * is_pow_of_succ w := by
  unfold is_pow_of_succ
  have h : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base (by norm_num) hw.ne']
  calc (Nat.log 2 (2 * w) + 1) ^ 3 ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := by gcongr; omega
    _ = 8 * (Nat.log 2 w + 1) ^ 3 := by ring

lemma two_pow_clog_le_two_mul {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) ha
    have h2 := Nat.clog_pos (b := 2) (by norm_num) ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

variable [V : Val] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {T h i : ℕ} {p q : box_parameter} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma replace_prime_smooth_number_induction_2 (H : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W N τ u) (e : p.Le q) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + q.bounded_complexity_in_range) h) : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i q W N τ u := by
  intro Q J coproduct_type Kv _ _ _ _ a b c d
  exact (H Q J coproduct_type Kv a b c d).mono e hF

lemma replace_prime_smooth_number_induction_3 (H : box_without_Q dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p N τ u) (e : p.Le q) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + q.bounded_complexity_in_range) h) : box_without_Q dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i q N τ u := by
  intro J coproduct_type Kv _ _ _ a b c
  exact (H J coproduct_type Kv a b c).mono e hF

lemma monotone_decrease_smooth_number_induction (H : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W' N' τ' u' := by
  intro Q J coproduct_type Kv _ _ _ _ h1 h2 h3 h4
  exact H Q J coproduct_type Kv (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

lemma base_existence_smooth_number_induction (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps h_bound_product h_box_count_ineq
  refine Box.intro_2 ?_ fun x => is_sign_type_value.prod_finite fun g => is_sign_type_value.prod_finite fun q => is_sign_type_value.of_submodule _
  let := Val.sub_base_case
  exact uniformly_expressible_family.depends_on (degree_monotone_circuit_complexity_encoding (product_measure_bound fun q => reindex_preserves_measure (complexity_bound_N_b (coproduct_type := coproduct_type) (Kv := Kv) left_kernel_of_one_minus_eps hN (by omega)) fun p => (q, p))
    (Nat.mul_le_mul_right _ hQ))

lemma step_up_smooth_number_induction_4 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps h_bound_product h_box_count_ineq
  have hτ : card coproduct_type + η + 1 ≤ τ + η + 1 := by omega
  have h5 : (card coproduct_type + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left hτ 5).trans hu
  have h1 : card coproduct_type + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card Kv + r) ≤ 2 * m := fun r hr =>
    calc card Q * 2 ^ (2 * η) * (card Kv + r) ≤ W * 2 ^ (2 * η) * (2 * u) := by gcongr; omega
      _ ≤ 2 * m := by linarith
  refine Box.use ((recursive_complexity_bound_instance T η Q J coproduct_type Kv (left_kernel_of_one_minus_eps.trans hN)).mono (s' := 2 * 10 ^ 15 * m) (a' := 40 * m) ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [bool_vec]; gcongr) (by simp [bool_vec]) (by simp) h_box_count_ineq)
  · nlinarith [key _ h5]
  · nlinarith [key _ h1]

lemma step_up_smooth_number_induction_5 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p 3 (16 * N') T u) :
    box_without_Q dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J coproduct_type Kv _ _ _ left_kernel_of_one_minus_eps h_bound_product h_box_count_ineq
  have power_2 : ∀ e ≤ 12, (card coproduct_type + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have score_function : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := by gcongr; omega
      _ ≤ 200 * m := by linarith
  have h2 : N' * (card coproduct_type + T) ^ 8 ≤ 2 ^ T :=
    ((Nat.mul_le_mul_left _ (power_2 8 (by norm_num))).trans hm).trans hm'
  have eval_sum_result : (card coproduct_type + T) ^ 10 ≤ (τ + T) ^ 11 :=
    (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine Box.use ((complexity_bound_with_exponential_growth T N' J coproduct_type Kv hT (left_kernel_of_one_minus_eps.trans hN) h1 h2).mono (s' := 200 * m) (α' := N' * (τ + T) ^ 11)
    (a' := 200 * m) (score_function _ (power_2 12 le_rfl)) (Nat.mul_le_mul_left _ eval_sum_result) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) h_box_count_ineq)
  have := score_function _ (by simpa using power_2 1 (by norm_num))
  linarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
