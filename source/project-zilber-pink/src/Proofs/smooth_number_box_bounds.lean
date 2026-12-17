module
public import Proofs.circuit_complexity_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
noncomputable section

lemma positivity_smooth_number_induction (w : ℕ) : 0 < theta_log_map w := by
  unfold theta_log_map; positivity

lemma rank_monotone_in_naturals {w w' : ℕ} (e : w ≤ w') : theta_log_map w ≤ theta_log_map w' := by
  unfold theta_log_map; gcongr

lemma double_bound (w : ℕ) : theta_log_map (2 * w) ≤ 8 * theta_log_map w := by
  unfold theta_log_map
  have h : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base (by norm_num) hw.ne']
  calc (Nat.log 2 (2 * w) + 1) ^ 3 ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := by gcongr; omega
    _ = 8 * (Nat.log 2 w + 1) ^ 3 := by ring

lemma clog_two_le_four_d {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) ha
    have h2 := Nat.clog_pos (b := 2) (by norm_num) ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

variable [V : Val] {period_domain_seminorm_axiom_bundle : Frame} {T h i : ℕ} {p q : box_parameter} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma replace_prime_smooth_number_induction_2 (H : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i p W N τ u) (e : p.Le q) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + q.term_soudpy) h) : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i q W N τ u := by
  intro Q J hensel_lift_structure Kv _ _ _ _ a b c d
  exact (H Q J hensel_lift_structure Kv a b c d).mono e hF

lemma fourADnu_pow_monotone (H : box_without_Q period_domain_seminorm_axiom_bundle T h i p N τ u) (e : p.Le q) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + q.term_soudpy) h) : box_without_Q period_domain_seminorm_axiom_bundle T h i q N τ u := by
  intro J hensel_lift_structure Kv _ _ _ a b c
  exact (H J hensel_lift_structure Kv a b c).mono e hF

lemma monotone_decrease_smooth_number_induction (H : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i p W' N' τ' u' := by
  intro Q J hensel_lift_structure Kv _ _ _ _ h1 h2 h3 h4
  exact H Q J hensel_lift_structure Kv (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

lemma base_existence_smooth_number_induction (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J hensel_lift_structure Kv _ _ _ _ hQ left_kernel_of_one_minus_eps h_bound_product h_box_count_ineq
  refine Box.of_exists_and_bound ?_ fun x => is_sign_type_value.height_prod_le fun g => is_sign_type_value.height_prod_le fun q => is_sign_type_value.lift_equiv _
  let := Val.multiplicative_map_preserves_nilpotent
  exact uniformly_expressible_family.unit_avoidance_subset (degree_monotone_circuit_complexity_encoding (product_measure_bound fun q => reindex_preserves_measure (complexity_bound_N_b (hensel_lift_structure := hensel_lift_structure) (Kv := Kv) left_kernel_of_one_minus_eps hN (by omega)) fun p => (q, p))
    (Nat.mul_le_mul_right _ hQ))

lemma step_up_smooth_number_induction_4 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J hensel_lift_structure Kv _ _ _ _ hQ left_kernel_of_one_minus_eps h_bound_product h_box_count_ineq
  have hτ : card hensel_lift_structure + η + 1 ≤ τ + η + 1 := by omega
  have h5 : (card hensel_lift_structure + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left hτ 5).trans hu
  have h1 : card hensel_lift_structure + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card Kv + r) ≤ 2 * m := fun r hr =>
    calc card Q * 2 ^ (2 * η) * (card Kv + r) ≤ W * 2 ^ (2 * η) * (2 * u) := by gcongr; omega
      _ ≤ 2 * m := by linarith
  refine Box.use ((recursive_complexity_bound_instance T η Q J hensel_lift_structure Kv (left_kernel_of_one_minus_eps.trans hN)).mono (s' := 2 * 10 ^ 15 * m) (a' := 40 * m) ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [bool_vec]; gcongr) (by simp [bool_vec]) (by simp) h_box_count_ineq)
  · nlinarith [key _ h5]
  · nlinarith [key _ h1]

lemma step_up_smooth_number_induction_5 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i p 3 (16 * N') T u) :
    box_without_Q period_domain_seminorm_axiom_bundle T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J hensel_lift_structure Kv _ _ _ left_kernel_of_one_minus_eps h_bound_product h_box_count_ineq
  have nat_poly_bound_growth_bound_predicates : ∀ e ≤ 12, (card hensel_lift_structure + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have score_function : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := by gcongr; omega
      _ ≤ 200 * m := by linarith
  have h2 : N' * (card hensel_lift_structure + T) ^ 8 ≤ 2 ^ T :=
    ((Nat.mul_le_mul_left _ (nat_poly_bound_growth_bound_predicates 8 (by norm_num))).trans hm).trans hm'
  have eval_sum_result : (card hensel_lift_structure + T) ^ 10 ≤ (τ + T) ^ 11 :=
    (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine Box.use ((complexity_bound_with_exponential_growth T N' J hensel_lift_structure Kv hT (left_kernel_of_one_minus_eps.trans hN) h1 h2).mono (s' := 200 * m) (α' := N' * (τ + T) ^ 11)
    (a' := 200 * m) (score_function _ (nat_poly_bound_growth_bound_predicates 12 le_rfl)) (Nat.mul_le_mul_left _ eval_sum_result) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) h_box_count_ineq)
  have := score_function _ (by simpa using nat_poly_bound_growth_bound_predicates 1 (by norm_num))
  linarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
