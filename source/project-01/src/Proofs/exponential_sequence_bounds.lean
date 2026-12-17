module

public import Proofs.recursive_height_bound_2

public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain

namespace prop_implies_chain_4

theorem bound_four_z_pow_D {M z D e t : ℕ} (hM : 2 ≤ M) (hz : z ≤ M ^ 2 ^ e) (hD : D ≤ 2 ^ 2 ^ t) :
    4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1) := by
  have hM1 : 1 ≤ M := by omega
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have h_fixed_point_2 : z ^ D ≤ M ^ 2 ^ (e + 2 ^ t) :=
    calc z ^ D ≤ (M ^ 2 ^ e) ^ D := Nat.pow_le_pow_left hz D
      _ = M ^ (2 ^ e * D) := (pow_mul M _ _).symm
      _ ≤ M ^ (2 ^ e * 2 ^ 2 ^ t) := Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hD)
      _ = M ^ 2 ^ (e + 2 ^ t) := by rw [pow_add]
  have htwo : 2 ≤ 2 ^ (e + 2 ^ t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (e + 2 ^ t) := Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos t; omega)
  have exp_nilpotent_intertiner : 2 + 2 ^ (e + 2 ^ t) ≤ 2 ^ (e + 2 ^ t + 1) := by rw [pow_succ]; omega
  calc 4 * z ^ D ≤ M ^ 2 * M ^ 2 ^ (e + 2 ^ t) := Nat.mul_le_mul h4 h_fixed_point_2
    _ = M ^ (2 + 2 ^ (e + 2 ^ t)) := (pow_add M _ _).symm
    _ ≤ M ^ 2 ^ (e + 2 ^ t + 1) := Nat.pow_le_pow_right hM1 exp_nilpotent_intertiner

theorem iterate_grow_monotone_number_field_approximation_and_witt_vectors (frobenius_twist_evaluation : ambient_scheme_bounds) {a A L : ℕ} (hA : threshold_power a 3 ≤ A) (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) :
    step_three a A L i ≤ step_three a A L j :=
  monotone_nat_of_le_succ (fun k => (frobenius_twist_evaluation a A L k hA hL).2.1) hij

theorem lower_bound_auxiliary_exponential_sequence_bounds (a A L m n : ℕ) : ∀ k, m + 1 ≤ auxiliary_exponential_sequence a A L m n k
  | 0 => le_rfl
  | k + 1 => by
    have ih := lower_bound_auxiliary_exponential_sequence_bounds a A L m n k
    have hs : size (A * (step_three a A L (n - k) + threshold_power a 1)) ≠ 0 := by unfold size; positivity
    rw [auxiliary_exponential_sequence]
    calc m + 1 ≤ auxiliary_exponential_sequence a A L m n k + 2 := by omega
      _ ≤ (auxiliary_exponential_sequence a A L m n k + 2) ^ size (A * (step_three a A L (n - k) + threshold_power a 1)) := Nat.le_self_pow hs _
      _ ≤ 2 * (auxiliary_exponential_sequence a A L m n k + 2) ^ size (A * (step_three a A L (n - k) + threshold_power a 1)) :=
        Nat.le_mul_of_pos_left _ two_pos

theorem upper_bound_auxiliary_exponential_sequence_bounds {a A L m n t : ℕ}
    (hD : ∀ k ≤ n, size (A * (step_three a A L k + threshold_power a 1)) ≤ 2 ^ 2 ^ t) :
    ∀ k ≤ n, auxiliary_exponential_sequence a A L m n k + 2 ≤ (m + 2) ^ 2 ^ (1 + k * (2 ^ t + 1))
  | 0, _ => by
    simp only [auxiliary_exponential_sequence, zero_mul, add_zero, pow_one]
    nlinarith
  | k + 1, hk => by
    have ih := upper_bound_auxiliary_exponential_sequence_bounds (m := m) hD k (by omega)
    have key := bound_four_z_pow_D (M := m + 2) (by omega) ih (hD (n - k) (by omega))
    have hpos : 1 ≤ (auxiliary_exponential_sequence a A L m n k + 2) ^ size (A * (step_three a A L (n - k) + threshold_power a 1)) :=
      Nat.one_le_pow _ _ (by omega)
    have hsum : 1 + k * (2 ^ t + 1) + 2 ^ t + 1 = 1 + (k + 1) * (2 ^ t + 1) := by ring
    rw [auxiliary_exponential_sequence, ← hsum]
    calc 2 * (auxiliary_exponential_sequence a A L m n k + 2) ^ size (A * (step_three a A L (n - k) + threshold_power a 1)) + 2
        ≤ 4 * (auxiliary_exponential_sequence a A L m n k + 2) ^ size (A * (step_three a A L (n - k) + threshold_power a 1)) := by linarith
      _ ≤ _ := key

end prop_implies_chain_4

open prop_implies_chain_4 in
theorem main_result_proof_2 : prop_implies_chain_4 := by
  intro frobenius_twist_evaluation h_step_bound a A L m n X J hA hL hX hn left_kernel_of_one_minus_eps i hi
  have sieve_nonzero_cond := h_step_bound a A L n hA hL hn
  have hsize : ∀ k ≤ n, size (A * (step_three a A L k + threshold_power a 1)) ≤ 2 ^ 2 ^ (A * (step_three a A L n + threshold_power a 1)) :=
    fun k hk => by
      unfold size
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (iterate_grow_monotone_number_field_approximation_and_witt_vectors frobenius_twist_evaluation hA hL hk) _)))
  have hc : 0 < threshold_power a 1 := by unfold threshold_power; positivity
  have height_bound_3 : a + 2 ≤ threshold_power a 3 := by
    have : 1000 * (a + 1) ≤ threshold_power a 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h_a_le_a_mul : A ≤ A * (step_three a A L n + threshold_power a 1) := Nat.le_mul_of_pos_right A (by omega)
  have hℓ : n + 2 ≤ 2 ^ (A * (step_three a A L n + threshold_power a 1)) := by
    have := Nat.lt_two_pow_self (n := A * (step_three a A L n + threshold_power a 1))
    omega
  have exp_nilpotent_intertiner : 1 + (n - i + 1) * (2 ^ (A * (step_three a A L n + threshold_power a 1)) + 1) ≤ 2 ^ (A ^ (2 * n + 2) * L) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self (n := n + 1)
    have h2 : n - i + 1 ≤ n + 1 := by omega
    calc 1 + (n - i + 1) * (2 ^ (A * (step_three a A L n + threshold_power a 1)) + 1)
        ≤ 1 + (n + 1) * (2 ^ (A * (step_three a A L n + threshold_power a 1)) + 1) := by gcongr
      _ ≤ (n + 2) * 2 ^ (A * (step_three a A L n + threshold_power a 1)) := by nlinarith
      _ ≤ 2 ^ (n + 1) * 2 ^ (A * (step_three a A L n + threshold_power a 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (A * (step_three a A L n + threshold_power a 1) + n + 1) := by ring
      _ ≤ 2 ^ (A ^ (2 * n + 2) * L) := Nat.pow_le_pow_right two_pos sieve_nonzero_cond
  have ideal_restriction_norm_bound := lower_bound_auxiliary_exponential_sequence_bounds a A L m n (n - i)
  refine ⟨by unfold boltzmann_factor; omega, by unfold boltzmann_factor; omega, ?_, ?_⟩
  · have hr := upper_bound_auxiliary_exponential_sequence_bounds (m := m) hsize (n - i) (by omega)
    have key := bound_four_z_pow_D (M := m + 2) (by omega) hr (hsize i hi)
    have hN : 4 * (boltzmann_factor a A L m n i + 2) ^ size (A * (step_three a A L i + threshold_power a 1)) ≤
        (m + 2) ^ size (A ^ (2 * n + 2) * L) := by
      refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
      unfold size
      refine Nat.pow_le_pow_right two_pos (le_trans (le_of_eq ?_) exp_nilpotent_intertiner)
      ring
    have nonvanishing_log_representation : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc _ ≤ ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) nonvanishing_log_representation
      _ ≤ J := left_kernel_of_one_minus_eps
  · intro opaque_X_property_from_group_data
    have hk : n - i = n - (i + 1) + 1 := by omega
    have transfer_prop_a : n - (n - (i + 1)) = i + 1 := by omega
    unfold boltzmann_factor
    rw [hk, auxiliary_exponential_sequence, transfer_prop_a]

end bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain
