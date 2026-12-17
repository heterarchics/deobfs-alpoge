module
public import Proofs.quantum_group_sign_data

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_4
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem sup_weight_subadditivity {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, finite_strict_complete_distance.theta_log_map (A j) ≤ c) : finite_strict_complete_distance.theta_log_map (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finite_strict_complete_distance.rank_bot_zero]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [finite_strict_complete_distance.rank_sup_le_sum (A j) (s.sup A), h j]

namespace filtered_module_structure
variable (S : filtered_module_structure M) (N : ℕ)

def computable_list_tail : M.Sub Unit := ⨆ i, ((S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N).sub_map_by_endomorphism (S.u 1)).sub_map_by_endomorphism (S.π i)

theorem supremum_representation : S.computable_list_tail N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, proj_first_component (S.U m * S.π l) := by
  rw [computable_list_tail, S.toorthogonal_decomposition_probabilistic_independence_bounds.eq_Ici_filter, S.u_one_sign_condition.sup_pi_u_decomposition]

theorem as_sup_of_products : S.computable_list_tail N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, proj_first_component (S.V m * S.π l) := by
  rw [computable_list_tail, S.join, S.toorthogonal_decomposition_probabilistic_independence_bounds.eq_Iio_filter, S.v_minus_one_sign_condition.sup_pi_u_decomposition]

theorem is_nonneg [Infinite K] : S.filter_structure_shift_lift_convexity (S.computable_list_tail N) := by
  have hU := S.u_one_sign_condition.stab_sup_U_pi (Set.Ici (N : ℤ))
  have hV := (S.v_minus_one_sign_condition.stab_sup_U_pi (Set.Iio (-N : ℤ))).2
  exact ⟨fun i => S.supremum_representation N ▸ hU.1 i, fun l => ⟨S.supremum_representation N ▸ hU.2 l, S.as_sup_of_products N ▸ hV l⟩⟩

theorem tower_le_torus_unit_group_action_3 : S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N ≤ S.computable_list_tail N := by
  rw [supremum_representation]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Ici.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.U_zero, one_mul]

theorem tower_neg_le_torus_unit_group_action_3 : S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-N) ≤ S.computable_list_tail N := by
  rw [as_sup_of_products]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Iio.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.V_at_zero_is_zero_cone_energy_and_norm_expansion, one_mul]

theorem tower_norm_symmetry (i : ℤ) : finite_strict_complete_distance.theta_log_map (S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-i)) = finite_strict_complete_distance.theta_log_map (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i) := by
  rw [← unit_action_preserves_card (S.v_minus_one_sign_condition.lift_mul_invariance 1), ← unit_action_preserves_card (S.u_one_sign_condition.lift_mul_invariance 1) (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i)]
  exact congrArg finite_strict_complete_distance.theta_log_map (S.join i).symm

theorem bounded_torus_unit_group_action : finite_strict_complete_distance.theta_log_map (S.computable_list_tail N) ≤ (2 * N + 2) * finite_strict_complete_distance.theta_log_map (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N) := by
  set P := (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N).sub_map_by_endomorphism (S.u 1)
  have hP : ∀ i, finite_strict_complete_distance.theta_log_map (P.sub_map_by_endomorphism (S.π i)) ≤ finite_strict_complete_distance.theta_log_map (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N) := fun i =>
    (finite_strict_complete_distance.rank_annihilator_le_rank _ _).trans (finite_strict_complete_distance.rank_annihilator_le_rank _ _)
  have le : S.computable_list_tail N ≤ S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N ⊔ S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-N) ⊔
      (Finset.Ico (-N : ℤ) N).sup fun i => P.sub_map_by_endomorphism (S.π i) := by
    refine iSup_le fun i => ?_
    by_cases h₁ : (N : ℤ) ≤ i
    · exact le_sup_of_le_left (le_sup_of_le_left ((sub_norm_le_global_norm _ _).trans (S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_le_upper_tail h₁)))
    by_cases h₂ : i < -N
    · exact le_sup_of_le_left
        (le_sup_of_le_right ((sub_norm_le_global_norm _ _).trans (S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_le h₂)))
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => P.sub_map_by_endomorphism (S.π i)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  have card : ((Finset.Ico (-N : ℤ) N).card : ℝ) = 2 * N := by
    rw [Int.card_Ico, show ((N : ℤ) - -N).toNat = 2 * N by omega]
    push_cast
    ring
  calc finite_strict_complete_distance.theta_log_map (S.computable_list_tail N) ≤ _ := finite_strict_complete_distance.rank_monotone_in_naturals le
    _ ≤ finite_strict_complete_distance.theta_log_map (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N) + finite_strict_complete_distance.theta_log_map (S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-N)) +
        (Finset.Ico (-N : ℤ) N).card * finite_strict_complete_distance.theta_log_map (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N) :=
      (finite_strict_complete_distance.rank_sup_le_sum _ _).trans (add_le_add (finite_strict_complete_distance.rank_sup_le_sum _ _) (sup_weight_subadditivity _ _ hP))
    _ = _ := by rw [card, S.tower_norm_symmetry]; ring

theorem tends_to_zero_torus_unit_group_action {ε : ℝ} (hε : 0 < ε) : ∃ N, finite_strict_complete_distance.theta_log_map (S.computable_list_tail N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((S.toorthogonal_decomposition_probabilistic_independence_bounds.tendsto_n_times_norm_zero.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  refine ⟨N, (S.bounded_torus_unit_group_action N).trans (le_trans ?_ h₂)⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup N))]
end filtered_module_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds
