module

public import Proofs.submodule_filtration_membership
public import Proofs.valuation_preserving_map

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.weighted_sum_bound_via_shifts (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit}
    (hY : F.common_eigenspace_of_embedding h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    valued_lattice.D1_lt_d (F.to_onnf_abbrev (-x) (F.to_onnf_abbrev w' Y)) (F.to_onnf_abbrev c' (F.to_onnf_abbrev (-x) (F.to_onnf_abbrev w Y))) ≤ 4 * val (F.E B) +
      2 * (sum_val_inf (fun n => F.E {k | n ≤ (-x) k}) s (F.to_onnf_abbrev (-x) (F.to_onnf_abbrev w' Y)) -
        sum_val_inf (fun n => F.E {k | n ≤ (-x) k}) s (F.to_onnf_abbrev (-x) (F.to_onnf_abbrev w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.argmin_congr (F.argmin_negation x _) hc']
  rw [F.sum_subunit_argmin_eq, F.sum_subunit_argmin_eq]
  refine (valued_lattice.edist_triangle_inequality _ (F.to_onnf_abbrev (-x) (F.to_onnf_abbrev w' (F.to_onnf_abbrev w Y))) _).trans ?_
  have Z_satisfies_relation := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.argmin_nest_distance_bound hY H
  have r := sum_subunit_lipschitz (fun n => F.E {k | n ≤ (-x) k}) s
  linarith [(F.dist_diam_le_dist (-x) _ _).trans ((valued_lattice.dist_comm_modular_lattice_metric_3 _ _).trans_le Z_satisfies_relation),
    F.argmin_commute_bound _ w' (F.to_onnf_abbrev w Y) _ hs,
    r (F.to_onnf_abbrev w' (F.to_onnf_abbrev w Y)) (F.to_onnf_abbrev w' Y), r (F.to_onnf_abbrev w (F.to_onnf_abbrev w₀ Y)) (F.to_onnf_abbrev w Y),
    mul_le_mul_of_nonneg_left Z_satisfies_relation s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.argmin_nest_distance_bound hY H₀) s.card.cast_nonneg,
    F.sum_subunit_argmin_monotone w (F.to_onnf_abbrev w₀ Y) s fun n => {k | n ≤ (-x) k}]
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def frobenius_power_element (i : ℕ) : chain_threshold_structure K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem shift_compatibility_one_point (f i : ℕ) (s : OnePoint K) :
    (frobenius_power_element K p i).up 1 ((chain_threshold_structure.main_conclusion_under_induction K p).factorization_exponent_stability_result (f + i) s) = (chain_threshold_structure.main_conclusion_under_induction K p).factorization_exponent_stability_result f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem iterate_fixes_zero (f : ℕ) : (chain_threshold_structure.main_conclusion_under_induction K p).factorization_exponent_stability_result f (0 : K) = (0 : K) :=
  congrArg _ (show (frobeniusEquiv K p).symm^[f] 0 = 0 from Function.iterate_fixed (map_zero _) f)
theorem up_one_fixes_zero (i : ℕ) : (frobenius_power_element K p i).up 1 (0 : K) = (0 : K) :=
  by simpa only [iterate_fixes_zero] using shift_compatibility_one_point p 0 i ((0 : K) : OnePoint K)
variable [Infinite K]
theorem gen_pull_identity (f i : ℕ) {X : integral_element_structure M} (hX : X.bdd_above_condition) (c : matrix_step_filtration_foundations.pair_with_step_bound M) :
    transfer_structure_embedding_tower_proportionality.val_preserving_map_choice (f + i) (0 : K) c (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX) =
      (X.pull (frobenius_power_element K p i)).proj_map_x (one_point_matrix_matrix_step_filtration_foundations (0 : K)) c := by
  have hY := (X.pull_scales_by_q (frobenius_power_element K p i)).2.1.2 hX
  have e : transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX = transfer_structure_embedding_tower_proportionality.gen _ (f + i) _ hY :=
    transfer_structure_embedding_tower_proportionality.ext fun s => by
      show X.box_sum_over_finite_set (scaled_y0 _) = (X.pull _).box_sum_over_finite_set (scaled_y0 _)
      rw [integral_element_structure.pull_map_point _ _ _ (one_point_coord_nonzero _), ← chain_threshold_structure.up_one_decomposition, shift_compatibility_one_point]
  have hc : c.smul ((chain_threshold_structure.main_conclusion_under_induction K p).q ^ 0) = c := by
    cases c
    simp [matrix_step_filtration_foundations.pair_with_step_bound.smul]
  have g := transfer_structure_embedding_tower_proportionality.gen_shift_compatibility (Λ := chain_threshold_structure.main_conclusion_under_induction K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, iterate_fixes_zero, hc] at g
  exact e ▸ g
theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.decomposition_with_bounds {F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ)
    {X : integral_element_structure M} (hX : X.bdd_above_condition) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : matrix_step_filtration_foundations.pair_with_step_bound M}
    (hc : F.structure_lt_m c fun k => (p ^ i : ℕ) * x k + w k) :
    transfer_structure_embedding_tower_proportionality.val_preserving_map_choice (f + i) (0 : K) c (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX) =
      F.to_onnf_abbrev (-x) (F.to_onnf_abbrev w (F.bounded_sum_sub x R (X.cons_vector (one_point_matrix_matrix_step_filtration_foundations (0 : K)) _))) := by
  rw [gen_pull_identity, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.pull_smul_identity hx X (frobenius_power_element K p i) (0 : K) hw hc, up_one_fixes_zero]
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
