module
public import Proofs.circuit_complexity_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

theorem box_decomposition_existence : ∃ l, 1 ≤ l ∧ ∀ [Val] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : box_parameter} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
      Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : bool_vec T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          of_submodule (good_function_structure_probabilistic_independence_bounds fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * product_with_bool_split y := by
  obtain ⟨c, hc⟩ := main_decomposition_existence_circuit_complexity_encoding
  refine ⟨c + 1, Nat.le_add_left 1 c, ?_⟩
  intro _ dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i W W' N j k τ τ' w p Q J _ _ hQ left_kernel_of_one_minus_eps hN h_kernel_bound h_witness_78 h_j_not_mem_t h_degree_le_n h_mul_vec_eq_zero h_nk_plus_k_bound j_ratio_eq hW' theta_in_nonunits
  obtain ⟨Q', J', _, _, good_function_structure_probabilistic_independence_bounds, hJ', hQ', h_bounded, hR⟩ := hc T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (by simpa only [mul_assoc] using left_kernel_of_one_minus_eps) (by rw [pow_add]; norm_num; omega) h_kernel_bound h_witness_78 h_j_not_mem_t
    (by simp only [Fintype.card_fin]; nlinarith)
  have hQW : card Q' ≤ W' := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (c + 1) * (j + 1) * 2 ^ j * 64)
    calc (c + 1) * (j + 1) * 2 ^ j * 64 * card Q' = (c + 1) * (j + 1) * 64 * (2 ^ j * card Q') := by ring
      _ ≤ (c + 1) * (j + 1) * 64 * (c * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ hQ'
      _ = 64 * (c + 1) * (j + 1) ^ 5 * W * c := by ring
      _ ≤ 64 * (c + 1) * (j + 1) ^ 5 * W * (c + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * (c + 1) ^ 2 * (j + 1) ^ 5 * W := by ring
      _ ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * W' := hW'
  have h_commute : card J' ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * N :=
    hJ'.trans (by
      rw [show c * (j + 1) * 2 ^ j * (64 * N) = ((j + 1) * 2 ^ j * 64 * N) * c by ring,
        show (c + 1) * (j + 1) * 2 ^ j * 64 * N = ((j + 1) * 2 ^ j * 64 * N) * (c + 1) by ring]
      exact Nat.mul_le_mul_left _ (by omega))
  have hR' := hR.mono (s' := (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w)) (α' := 0)
    (a' := (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w))
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + (k + 6) + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + (k + 6) + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (3 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w) := by ring)
    le_rfl
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (2 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w) := by ring)
  exact ⟨good_function_structure_probabilistic_independence_bounds, h_bounded, Box.use hR' (theta_in_nonunits Q' J' (Fin j ⊕ Fin τ) (Fin w) hQW h_commute (by simp; omega) (by simp))⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
