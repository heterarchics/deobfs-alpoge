module

public import Proofs.bounded_sum_subobject
public import Proofs.val_preserving_map_projection

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.weighted_bound_inequality_submodule_filtration_floor_decomposition (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.common_fixed_set h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    valued_lattice.join_meet_val_diff (F.full_step_window_sub (-x) (F.full_step_window_sub w' Y)) (F.full_step_window_sub c' (F.full_step_window_sub (-x) (F.full_step_window_sub w Y))) ≤ 4 * val (F.E B) +
      2 * (sum_val_inf (fun n => F.E {k | n ≤ (-x) k}) s (F.full_step_window_sub (-x) (F.full_step_window_sub w' Y)) -
        sum_val_inf (fun n => F.E {k | n ≤ (-x) k}) s (F.full_step_window_sub (-x) (F.full_step_window_sub w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have of_target := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.sort_composition_distance_bound hY H
  have dist_bound_exact := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.sort_composition_distance_bound hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.diameter_nonexpansive (-x) _ _).trans of_target
  have h₂ := F.commutator_bound_central_idempotent_projection (-x) w' (F.full_step_window_sub w Y) s hs
  have h₃ := (sum_val_inf_diff_le (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left of_target card)
  have h₄ := (sum_val_inf_diff_le (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left dist_bound_exact card)
  have h₅ := F.sum_val_inf_monotone_lim w (F.full_step_window_sub w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.sort_invariant_under_order_preserving_reindex (F.sort_neg_sort_is_compatible x _) hc', F.sum_val_inf_lim_eq_at_Z, F.sum_val_inf_lim_eq_at_Z]
  rw [valued_lattice.dist_comm_modular_lattice_metric_2] at h₁
  linarith [valued_lattice.triangle_inequality_relation (F.full_step_window_sub (-x) (F.full_step_window_sub w' Y)) (F.full_step_window_sub (-x) (F.full_step_window_sub w' (F.full_step_window_sub w Y)))
    (F.full_step_window_sub w' (F.full_step_window_sub (-x) (F.full_step_window_sub w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def frobenius_power_element (i : ℕ) : chain_threshold_structure K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem frobenius_shift_identity (f i : ℕ) (s : OnePoint K) :
    (frobenius_power_element K p i).up 1 ((chain_threshold_structure.iterated_frobenius K p).tensor_decomposition_full (f + i) s) = (chain_threshold_structure.iterated_frobenius K p).tensor_decomposition_full f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem frobenius_zero_maps_to_zero (f : ℕ) : (chain_threshold_structure.iterated_frobenius K p).tensor_decomposition_full f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem teichmuller_up_one_zero (i : ℕ) : (frobenius_power_element K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem ghost_map_pull_commute (f i : ℕ) {X : integral_element_structure M} (hX : X.bdd_above_condition) (c : matrix_step_filtration_foundations.pair_with_step_bound M) :
    type_c.val_preserving_map_choice (f + i) (0 : K) c (type_c.gen (chain_threshold_structure.iterated_frobenius K p) f X hX) = (X.pull (frobenius_power_element K p i)).proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (0 : K)) c := by
  have det : (one_point_to_matrix_matrix_step_filtration_foundations ((0 : K) : OnePoint K)).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  have hX' : (X.pull (frobenius_power_element K p i)).bdd_above_condition := (X.pull_scales _).2.1.2 hX
  have e : type_c.gen (chain_threshold_structure.iterated_frobenius K p) f X hX = type_c.gen (chain_threshold_structure.iterated_frobenius K p) (f + i + 0) _ hX' := type_c.ext fun s => by
    change X.support_pair _ = (X.pull (frobenius_power_element K p i)).support_pair _
    rw [integral_element_structure.pull_map_point _ _ _ (pair_s_one_ne_zero _), ← chain_threshold_structure.up_decomposition, add_zero, frobenius_shift_identity]
  rw [e, type_c.gen_shift_compatibility, frobenius_zero_maps_to_zero]
  exact integral_element_structure.proj_map_z_equiv_invariance det _ c det (one_smul K _).symm _ 0 (by simp [pair_with_step_bound.smul]) (by simp [pair_with_step_bound.smul])
theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.ghost_map_decomposition_submodule_filtration_floor_decomposition {F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : integral_element_structure M}
    (hX : X.bdd_above_condition) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : matrix_step_filtration_foundations.pair_with_step_bound M}
    (hc : F.homogeneous_eval_membership_relation c fun k => (p ^ i : ℕ) * x k + w k) : type_c.val_preserving_map_choice (f + i) (0 : K) c (type_c.gen (chain_threshold_structure.iterated_frobenius K p) f X hX) =
      F.full_step_window_sub (-x) (F.full_step_window_sub w (F.bounded_sum_sub x R (X.truncation_submodule (one_point_to_matrix_matrix_step_filtration_foundations (0 : K)) _))) := by
  rw [ghost_map_pull_commute, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.pull_smul_commutes hx X (frobenius_power_element K p i) _ hw hc, teichmuller_up_one_zero]
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
