import Proofs.bounded_height_number_field
import Proofs.collatz_height_exponential_bound
import Proofs.height_bound_tower

namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open algebraic_number_theory_minkowski algebraic_number_theory_minkowski.paired_orthogonality E E.hydra_growth_complexity_bounds Module
open eventually_rat_approximation_pow4 (monotone_in_y_growth_bounds_diophantine)
open tower_data_probabilistic_independence_bounds (power_closure)

theorem tower_exponent_bound_at_2_le_2_pow_55 : tower_exponent_bound_main_estimates_and_descent 2 ≤ 2 ^ 55 := by decide

theorem iterative_bound_step_number_field_height_descent {z k : ℕ} (hz : 20 ≤ z) (hk : equiv_structure 0 z 0 k) : equiv_structure 0 (z + 385) 0 (auxiliary_sequence_bound_tower_exponent_height_bounds 2 5 k) := by
  have c := @tower_bound_large_y 0 z hz
  unfold auxiliary_sequence_bound_tower_exponent_height_bounds explicit_growth_bound tower_data_probabilistic_independence_bounds.aux_func_b aux_bound_F auxiliary_bound_n_a_k tower_height_bound_main_estimates_and_descent
  have a₂ : (5 * (6 * (3 * 5) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 47 := by norm_num
  have e : (4 * (6 * (3 * 5) ^ 2) + 14) * ((2 * (6 * (3 * 5) ^ 2) + 3) * (6 * (3 * 5) ^ 2) * 2) +
      10 * (6 * (3 * 5) ^ 2 + 2) ≤ 2 ^ 36 := by norm_num
  have hs := tower_exponent_bound_at_2_le_2_pow_55
  generalize tower_exponent_bound_main_estimates_and_descent 2 = s at hs
  generalize 6 * (3 * 5) ^ 2 = b at a₂ e
  have k' : equiv_structure 0 z 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : equiv_structure 0 (z + 56) 0 (adelic_transcendence_setup.tower_exponent_fn b b 2 (1000 * (8 * k ^ 2) ^ 8)) :=
    monotone_in_y_growth_bounds_diophantine (power_closure
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize adelic_transcendence_setup.tower_exponent_fn b b 2 (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @tower_bound_large_y 0 (z + 56) (by omega)
  have h2 : equiv_structure 0 6 0 (2 * (5 * b ^ 2) ^ 2) := show _ ≤ 2 ^ 64 by omega
  have D := eventually_rat_approximation_pow4.composite_step (y := z + 56 + 6) (by omega) a₂ (by omega)
    (monotone_in_y_growth_bounds_diophantine (power_closure h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).shift_y
  have m := ((monotone_in_y_growth_bounds_diophantine (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((monotone_in_y_growth_bounds_diophantine (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := monotone_in_y_growth_bounds_diophantine (power_closure Q hs) (show _ ≤ z + 365 by omega)
  have u := @tower_bound_large_y 0 (z + 365) (by omega) 1
  have A := monotone_in_y_growth_bounds_diophantine (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ z + 365 by omega)
  have A' := monotone_in_y_growth_bounds_diophantine (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ z + 365 by omega)
  exact monotone_in_y_growth_bounds_diophantine ((A'.mul (((A.mul (((M.add u).mul (monotone_in_y_growth_bounds_diophantine T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem tower_bound_existence {k : ℕ} (hk : 2 ≤ k) : ∃ z, k ≤ 2 ^ 2 ^ z ∧ 2 ^ 2 ^ z ≤ k ^ 2 := by
  have ex : ∃ z, k ≤ 2 ^ 2 ^ z := ⟨k, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | z
  · exact hk.trans (Nat.le_self_pow two_ne_zero k)
  · rw [pow_succ 2 z, pow_mul]
    exact Nat.pow_le_pow_left (not_le.1 (Nat.find_min ex (by omega))).le 2

theorem size_depth_product_le_bound {k : ℕ} (hk : 2 ≤ k) : auxiliary_sequence_bound_tower_exponent_height_bounds 2 5 k ≤ k ^ 2 ^ 406 := by
  obtain ⟨z, h₁, h₂⟩ := tower_bound_existence hk
  have h : auxiliary_sequence_bound_tower_exponent_height_bounds 2 5 k ≤ 2 ^ 2 ^ (z + 405) :=
    iterative_bound_step_number_field_height_descent (z := z + 20) (by omega) (monotone_in_y_growth_bounds_diophantine (show equiv_structure 0 z 0 k from h₁) (by omega))
  rw [pow_add, pow_mul] at h
  rw [show 406 = 405 + 1 from rfl, pow_succ' 2, pow_mul]
  exact h.trans (Nat.pow_le_pow_left h₂ _)

theorem reduction_mod_p_existence_instance : reduction_mod_p_existence_bezout_approximation_main := fun k hk => ⟨_, size_depth_product_le_bound (by omega), fun F _ _ J left_kernel_of_one_minus_eps =>
  property_holds_tower_exponent_height_bounds main_estimates_and_descent.result_as_height_bound_results_restated_2 two_pos (by norm_num) F (Fin 5) (Fin 2) 1 k J (by simp) (by simp)
    (by norm_num) hk (le_trans (mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (add_le_add le_rfl
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) tower_exponent_bound_at_2_le_2_pow_55))) (Nat.cast_nonneg _)) left_kernel_of_one_minus_eps)⟩

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
