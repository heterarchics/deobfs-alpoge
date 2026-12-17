module

public import Proofs.quantum_group_graded_data

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_2
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem weight_sup_additive_bound {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, finite_strict_complete_distance.log_cubed_bound (A j) ≤ c) : finite_strict_complete_distance.log_cubed_bound (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [finite_strict_complete_distance.rank_sup_le_sum (A j) (s.sup A), h j]

namespace graded_ring_structure_probabilistic_independence_bounds
variable (S : graded_ring_structure_probabilistic_independence_bounds M) (N : ℕ)

def tail_sum_nnreal : M.Sub Unit := ⨆ i, ((S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N).map_algEndo (S.u 1)).map_algEndo (S.π i)

theorem as_positive_sup : S.tail_sum_nnreal N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, sub_of_unit (S.U m * S.π l) := S.positive_sign_instance.sup_decomposition _

theorem as_negative_sup : S.tail_sum_nnreal N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, sub_of_unit (S.V m * S.π l) := by
  rw [tail_sum_nnreal, S.join]
  exact S.negative_sign_instance.sup_decomposition _

theorem is_nonzero [Infinite K] : S.filter_structure_shift_lift_convexity (S.tail_sum_nnreal N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [as_positive_sup]
    exact (S.positive_sign_instance.stab_of_supremum_over_indexed_family _).1 i
  · rw [as_positive_sup]
    exact (S.positive_sign_instance.stab_of_supremum_over_indexed_family _).2 l
  · rw [as_negative_sup]
    exact (S.negative_sign_instance.stab_of_supremum_over_indexed_family _).2 l

theorem tower_le_torus_unit_group_action_2 : S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N ≤ S.tail_sum_nnreal N := by
  rw [as_positive_sup]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem tower_neg_le_torus_unit_group_action_2 : S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-N) ≤ S.tail_sum_nnreal N := by
  rw [as_negative_sup]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.V_at_zero_is_zero_cone_energy_and_norm_expansion, one_mul])

theorem tower_norm_symmetry (i : ℤ) : finite_strict_complete_distance.log_cubed_bound (S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-i)) = finite_strict_complete_distance.log_cubed_bound (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i) := by
  rw [← unit_cardinality_invariance (S.negative_sign_instance.mem_and_inv_mem_implies_reduction_nonzero 1), ← unit_cardinality_invariance (S.positive_sign_instance.mem_and_inv_mem_implies_reduction_nonzero 1) (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i)]
  exact congrArg finite_strict_complete_distance.log_cubed_bound (S.join i).symm

theorem norm_bound_torus_unit_group_action : finite_strict_complete_distance.log_cubed_bound (S.tail_sum_nnreal N) ≤ (2 * N + 2) * finite_strict_complete_distance.log_cubed_bound (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N).map_algEndo (S.u 1)).map_algEndo (S.π i)
  have le : S.tail_sum_nnreal N ≤ S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N ⊔ S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ sub_of_unit (S.π i) := Sub.sub_map_le_of_le _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_le_stab_sup (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_le_stab_sup (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := weight_sup_additive_bound (Finset.Ico (-N : ℤ) N) P fun i =>
    (finite_strict_complete_distance.rank_comap_le_rank _ _).trans (finite_strict_complete_distance.rank_comap_le_rank _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [finite_strict_complete_distance.rank_mono_2 le, finite_strict_complete_distance.rank_sup_le_sum (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N ⊔ S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    finite_strict_complete_distance.rank_sup_le_sum (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N) (S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-N)), S.tower_norm_symmetry N]

theorem norm_tends_to_zero {ε : ℝ} (hε : 0 < ε) : ∃ N, finite_strict_complete_distance.log_cubed_bound (S.tail_sum_nnreal N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_filtration_norm_tendsto_zero.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N)
  exact ⟨N, by nlinarith [S.norm_bound_torus_unit_group_action N]⟩
end graded_ring_structure_probabilistic_independence_bounds
end entropy_decomposition_determinant.probabilistic_independence_bounds
