module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure approximation_condition_weighted_triple_approximation (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  count_below_r : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma power_of_le_two_power (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma sequence_selector_def {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    approximation_condition_weighted_triple_approximation c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have zero_mem_I : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact pow_two_mono_sorting_network_permutation_bounds (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (power_of_le_two_power c I).trans (pow_two_mono_sorting_network_permutation_bounds (by omega))
  have total_scale : 2 ≤ z := le_trans (pow_two_mono_sorting_network_permutation_bounds hI : 2 ^ 1 ≤ _) (zero_mem_I.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨total_scale⟩
  have off_diagonal_block : z ≤ z ^ 1 := (pow_one z).ge
  have gamma_in_level3_implies : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans zero_mem_I
  have level_c_preservation : d * 2 ≤ z ^ (d + 2) := mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds _) (le_self_pow_sorting_network_permutation_bounds _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (pow_le_pow_of_le_sorting_network_permutation_bounds h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact pow_two_mono_sorting_network_permutation_bounds (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨total_scale, fun α hα => ?_, zero_mem_I.trans_eq (pow_one z), top (mul_le_pow_x (mul_le_pow_x (mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds c) gamma_in_level3_implies) level_c_preservation) off_diagonal_block) (by omega),
    top (mul_le_pow_x (mul_le_pow_x (mul_le_pow_x zc (le_self_pow_sorting_network_permutation_bounds c)) level_c_preservation) (add_le_pow_succ off_diagonal_block le_rfl)) (by omega),
    top (mul_le_pow_x (mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds c) zero_mem_I) off_diagonal_block) (by omega), top (mul_le_pow_x (mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds d) level_c_preservation) off_diagonal_block) (by omega),
    top (add_le_pow_succ (add_le_pow_succ (add_le_pow_succ (mul_le_pow_x zc (add_le_pow_succ off_diagonal_block le_rfl)) (le_self_pow_sorting_network_permutation_bounds 1)) (mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds d) (mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds 2) off_diagonal_block))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (power_of_le_two_power c I) (le_trans ?_ (pow_two_mono_sorting_network_permutation_bounds (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma lemma_nat_inequality {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (pow_two_mono_sorting_network_permutation_bounds (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (power_of_le_two_power c I)
    (by positivity)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
