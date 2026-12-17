module
public import Proofs.gauss_sum_matrix_identities
public import Proofs.matrix_scalar_property
public import Proofs.matrix_power_fixed_points

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Matrix
open scoped Classical

theorem anti_commuting_matrix_cover_holds : anti_commuting_matrix_cover := by
  intro p _ J d left_kernel_of_one_minus_eps hp hd
  have hp2 : p ≠ 2 := by omega
  obtain ⟨K, h_det_nonzero_3, k_j_eq_j, h_exists_17, h_anticommuting_k, anticommuting_k, h_anticommuting⟩ := trace_zero_nonsingular_det.exists_anticommuting_K_for_prime_ge_5 left_kernel_of_one_minus_eps hp
  refine ⟨⟨K, h_det_nonzero_3, k_j_eq_j⟩, ?_⟩
  set T : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧
    ∃ m ∈ Finset.Icc 1 d, is_scalar_matrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) with hT
  refine ⟨{1 + J, 1 + K} ∪ T.image (fun t => (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J), ?_, ?_, ?_⟩
  · have hTcard : T.card ≤ d * (6 * d) := by
      have hsub : T ⊆ (Finset.Icc 1 d).biUnion (fun m => Finset.univ.filter fun t : ZMod p =>
          is_scalar_matrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) := by
        intro t ht
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨_, m, hm, hs⟩ := ht
        exact Finset.mem_biUnion.2 ⟨m, hm, by simpa using hs⟩
      have valuation_bound_estimate_discriminant_solution_decomposition : ∀ m ∈ Finset.Icc 1 d, (Finset.univ.filter fun t : ZMod p =>
          is_scalar_matrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))).card ≤ 6 * d := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact (trace_zero_nonsingular_det.fixed_points_of_matrix_power_bounded left_kernel_of_one_minus_eps hp2 (by omega) (by omega)).trans (by omega)
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 d, 6 * d := Finset.sum_le_sum valuation_bound_estimate_discriminant_solution_decomposition
        _ = d * (6 * d) := by simp
    calc _ ≤ ({1 + J, 1 + K} : Finset _).card + (T.image _).card := Finset.card_union_le _ _
      _ ≤ 2 + T.card := add_le_add Finset.card_le_two Finset.card_image_le
      _ ≤ 6 * d ^ 2 + 2 := by nlinarith
  · intro φ hφ
    rcases Finset.mem_union.1 hφ with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact trace_zero_nonsingular_det.one_plus_J_det_trace_nonzero left_kernel_of_one_minus_eps hp2
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨h_exists_17, h_anticommuting_k, anticommuting_k⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact trace_zero_nonsingular_det.det_trace_nonzero_and_not_scalar_for_shifted_matrix left_kernel_of_one_minus_eps hp2 (Finset.mem_filter.1 ht).2.1
  · intro α m _ hcomm hns hm1 h_half_dim eval2_homogeneous_scaling_compatible_embedding_lifting
    rcases hcomm with hc | ha
    · obtain ⟨x, y, rfl⟩ := trace_zero_nonsingular_det.commuting_matrix_is_linear_combination_of_J left_kernel_of_one_minus_eps hc
      have hy : y ≠ 0 := by
        rintro rfl
        exact hns ⟨x, by simp⟩
      by_cases hx : x = 0
      · subst hx
        refine ⟨1 + K, by simp, ?_⟩
        simpa using h_anticommuting y
      · refine ⟨(-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J,
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨x / y, ?_, rfl⟩),
          trace_zero_nonsingular_det.adjugate_times_matrix_trace_zero left_kernel_of_one_minus_eps hy⟩
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨div_ne_zero hx hy, m, Finset.mem_Icc.2 ⟨hm1, h_half_dim⟩, (trace_zero_nonsingular_det.scalar_normalization_preserves_power_property hy _).1 eval2_homogeneous_scaling_compatible_embedding_lifting⟩
    · exact ⟨1 + J, by simp, trace_zero_nonsingular_det.adjugate_trace_anti_commute_J left_kernel_of_one_minus_eps ha⟩

end valuation_height_bounds_4.entropy_structure
