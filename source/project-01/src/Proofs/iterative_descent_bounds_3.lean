module

public import Proofs.iterative_descent_bounds_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace iterative_descent_bounds

variable {V : Val} {dual_basis_structure_galois_valuation_descent : Frame} {T h i₀ i₁ K : ℕ}

lemma inf_step_bound {b μ e A E D k₀ W₀ v₁ : ℕ} (H : bounded_by_iterate_transcendence_lift_instances V dual_basis_structure_galois_valuation_descent T h i₀ i₁ K b μ e A E D k₀ W₀ v₁) (hF : dual_basis_structure_galois_valuation_descent.Flat i₀ i₁ h)
    (K1 : 1 ≤ K) (mu_is_nonzero : 0 < μ) (exponential_bound_k_bounded_field_degree_framework : e ≤ E) (A2 : 2 ≤ A) (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ atom_2 W k → A ^ j * D * atom_2 W k ≤ 2 ^ T →
    box_bound_combined dual_basis_structure_galois_valuation_descent T h i ⟨j * E, K * (A ^ j * D * atom_2 W k), K * (A ^ j * D * atom_2 W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * atom_2 W k⟩
      W (2 ^ (2 * k)) (b * k) := by
  have plain : ∀ j i W k, i₀ ≤ i → i + j * E ≤ i₁ → k ≤ k₀ →
      box_bound_combined dual_basis_structure_galois_valuation_descent T h i ⟨j * E, K * (A ^ j * D * atom_2 W k), K * (A ^ j * D * atom_2 W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * atom_2 W k⟩
        W (2 ^ (2 * k)) (b * k) := fun j i W k hi hi' hk => by
    refine box_bound_combined.mono (box_bound_combined.delta_family le_rfl) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (flat_subinterval_iterative_descent_bounds hF hi hi')
      le_rfl le_rfl le_rfl
    calc W * (1000 * 2 ^ (2 * k) * (b * k + 1) * (2 * k + 1) ^ 2)
        ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr
          · linarith [b.zero_le, k.zero_le]
          · omega
      _ = 1 * (1 * (4000 * (b + 1)) * atom_2 W k) * (k₀ + 1) ^ 2 := by rw [atom_2]; ring
      _ ≤ K * (A ^ j * D * atom_2 W k) * (k₀ + 1) ^ 2 := by gcongr; exact Nat.one_le_pow _ _ (by omega)
  induction j with
  | zero => exact fun i W k hi hi' hk _ _ _ _ => plain 0 i W k hi hi' (by simp at hk; omega)
  | succ j ih =>
    intro i W k hi hi' hk hT hW ratio_le_sum_cross hvol
    rcases le_or_gt k k₀ with hk₀ | hk₀
    · exact plain _ i W k hi hi' hk₀
    have A1 : 1 ≤ A ^ j := Nat.one_le_pow _ _ (by omega)
    have a1 : 2 * (D * atom_2 W k) ≤ A ^ (j + 1) * D * atom_2 W k :=
      calc 2 * (D * atom_2 W k) = 1 * 2 * D * atom_2 W k := by ring
        _ ≤ A ^ j * A * D * atom_2 W k := by gcongr
    obtain ⟨W', period_matrix_col0, period_matrix_col1, third_moment_residual, B⟩ := H i W k hi hk₀ hT hW ratio_le_sum_cross (by omega)
    have a2 : 2 * (A ^ j * D * atom_2 W' (k / μ)) ≤ A ^ (j + 1) * D * atom_2 W k :=
      calc 2 * (A ^ j * D * atom_2 W' (k / μ)) = A ^ j * D * (2 * atom_2 W' (k / μ)) := by ring
        _ ≤ A ^ j * D * (A * atom_2 W k) := by gcongr
        _ = _ := by ring
    rw [add_one_mul] at hi'
    have B' := B _ (by simpa only [add_assoc] using hi') (ih (i + e) W' (k / μ) (by omega) (by omega)
      ((Nat.div_lt_iff_lt_mul mu_is_nonzero).2 hk) ((Nat.div_le_self _ _).trans hT) (hW.trans period_matrix_col0) (ratio_le_sum_cross.trans period_matrix_col1) (by omega))
    refine box_bound_combined.mono B' ?_ (flat_subinterval_iterative_descent_bounds hF hi (by simpa only [add_one_mul] using hi')) le_rfl le_rfl le_rfl
    generalize A ^ (j + 1) * D * atom_2 W k = y, A ^ j * D * atom_2 W' (k / μ) = y', D * atom_2 W k = y'' at *
    have a3 : y' + y'' ≤ y := by omega
    have a_le_t_minus_invR_times_J_with_Q := Nat.mul_le_mul_left K a3
    have iterated_double_bound_ackermann_five := Nat.mul_le_mul_right ((k₀ + 1) ^ 2) a_le_t_minus_invR_times_J_with_Q
    have iterate_ack_four_le_ack_six : K * y'' ≤ K * y'' * (k₀ + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add, make_tuple, add_one_mul]
    rw [mul_add] at a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five
    rw [add_mul] at iterated_double_bound_ackermann_five
    omega

lemma exists_r_mu_bound {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (C0prime_lower_bound : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  have a1 : 1 ≤ a ^ e := Nat.one_le_pow _ _ a0
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * a ^ e * d * d := ⟨_, rfl⟩
  have h1 : r ≤ x ^ r := (Nat.lt_pow_self C0prime_lower_bound).le
  have h2 : 2 * a ^ e * d ≤ x ^ r / d := (Nat.le_div_iff_mul_le d0).2 (hr ▸ h1)
  have h3 := Nat.lt_mul_div_succ (x ^ r) d0
  have h4 : 2 ≤ x ^ r / d := le_trans (by nlinarith) h2
  refine ⟨r, x ^ r / d, by rw [hr]; positivity, h4, Nat.mul_div_le _ _, ?_⟩
  generalize x ^ r / d = μ at *
  calc (a * c ^ r) ^ e = a ^ e * (c ^ e) ^ r := by rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ r := by gcongr
    _ ≤ a ^ e * (d * (2 * μ)) := Nat.mul_le_mul_left _ (h3.le.trans (by gcongr; omega))
    _ = 2 * a ^ e * d * μ := by ring
    _ ≤ μ * μ := by gcongr
    _ = μ ^ 2 := (sq μ).symm

lemma log_mu_power_bound {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (term_one_x : 1 ≤ z) (hz : A ≤ z) :
    A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  rw [pow_succ, sq]
  refine Nat.mul_le_mul ?_ hz
  rcases k.eq_zero_or_pos with rfl | var_index_eq
  · simpa using term_one_x
  refine (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).1 (le_trans ?_ hk)
  calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm ..
    _ ≤ (μ ^ 2) ^ Nat.log μ k := by gcongr
    _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm ..
    _ ≤ k ^ 2 := by gcongr; exact Nat.pow_log_le_self μ var_index_eq.ne'

lemma k_log_bound_by_lift {l : ℕ} (sum_type_cardinality_bound : 2 ≤ l) (a : ℕ) : a ≤ l ^ a := (Nat.lt_pow_self sum_type_cardinality_bound).le

lemma nat_le_two_pow_mul {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (k_log_bound_by_lift le_rfl a).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ l1))

lemma polynomial_exponential_bound_iterative_descent_bounds {x a n T l : ℕ} (H1_pi_plus_terms_le_exp_T : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) :=
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr ?_ * (?_ * (?_ * (?_ * ?_) ^ 5))
        · exact (Nat.pow_le_pow_left (k_log_bound_by_lift le_rfl x) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
        · exact hn.trans hT
        · exact nat_le_two_pow_mul (by omega) a
        · exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos H1_pi_plus_terms_le_exp_T)
    _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring

lemma valuation_linear_upper_bound {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : r_log_bound y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 := (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow one_lt_two _)
  rw [r_log_bound, ← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3

end iterative_descent_bounds
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
