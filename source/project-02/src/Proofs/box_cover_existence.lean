module

public import Proofs.bounded_code_existence

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_step
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

theorem existence_of_box_cover : ∃ l, 1 ≤ l ∧ ∀ [Val] {dual_pair_separation : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : box_parameter} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    box_bound_with_bool dual_pair_separation T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
      Box dual_pair_separation h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : bool_vec T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          is_unit_of_is_unit_submodule (good_function_structure_probabilistic_independence_bounds fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * product_with_bool_split y := by
  obtain ⟨l₀, restrict_theta_to_j⟩ := existence_of_bounded_code
  refine ⟨l₀ + 1, by omega, fun {_ dual_pair_separation T h i W W' N j k τ τ' w p} Q J _ _ hQ left_kernel_of_one_minus_eps hN hW h_witness_153 hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have relative_measure_of_cell_submodule : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, good_function_structure_probabilistic_independence_bounds, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := restrict_theta_to_j T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (left_kernel_of_one_minus_eps.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW h_witness_153 hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have atom_2 : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨good_function_structure_probabilistic_independence_bounds, a3, Box.use (a_le_t_minus_invR_times_J_with_Q.mono (Nat.mul_le_mul atom_2 (by simp; omega)) le_rfl
    (Nat.mul_le_mul atom_2 (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_step
