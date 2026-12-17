module

public import Proofs.box_approximation_existence
public import Proofs.transport_cost_energy_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

section step_function_structure_matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem condition_transfer_equidistribution_approximation {z : M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : step_function_bounded_support_probabilistic_independence_bounds z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem dist_bound_via_approximation_equidistribution_approximation (hM : M.top_val = 1) (R : ℕ) (z : M.F) : dist z (matrix_step_filtration_foundations.step_function_truncate R z) ≤ dist z (z.truncate_step R) + 1 := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.truncate_step R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, matrix_step_filtration_foundations.step_function_truncate] using step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos (z.truncate_step R)

def construct_divisor_data {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (c v : OnePoint K)
  det v := shear_matrix_det_nonzero (c v)
  reduced_matrix_construction := shear_matrix_cross_product_nonzero h
  z v := matrix_step_filtration_foundations.step_function_truncate R (z v)
  R _ := R
  int v := matrix_step_filtration_foundations.exists_bounded_of_nat R (z v)

variable [Infinite K] {hM : M.top_val = 1}

theorem divisor_height_bound_equidistribution_approximation (hM : M.top_val = 1) {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) : D.mk_step_function_data.sup_value ≤ (D.total_rank_sum : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := norm_from_origin (D.mk_step_function_data.ef (0, 1))
  have fib : ∀ p ≠ 0, norm_from_origin (D.mk_step_function_data.ef p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _), ← D.mk_step_function_data.self_cross_ratio_is_square hp, ← D.mk_step_function_data.self_cross_ratio_is_square pt]
  have con : ∀ v, D.mk_step_function_data.local_energy_density (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (matrix_step_filtration_foundations.limUnder_bounded_by (D.det v) D.mk_step_function_data _ _ (D.int v)).2.trans ((le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((condition_transfer_equidistribution_approximation (D.int v)).bounded_z_le_R hM).1 (norm_nonneg_normed_cone_structure_2 _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.defect_equals_self_pairing
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.filtered_ring_structure_witt_verschiebung_filtration, D.mk_step_function_data.self_cross_ratio_is_square pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum] at sum
  nlinarith [sq_nonneg (D.total_rank_sum - 2 * N)]

theorem exists_good_character_with_height_bound (L : valuation_extension_structure M hM) {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) : ∃ h : step_function_structure_entropy_decomposition_determinant L.S,
    (∀ s, L.eval_at_point_integrated_degree_energy s h = D.mk_step_function_data.ef (s, 1)) ∧ step_function_bounded_support_probabilistic_independence_bounds h D.total_rank_sum ∧ L.integrated_degree h ≠ ∞ ∧ (L.integrated_degree h).toReal ≤ (D.total_rank_sum : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.eval_at_point_integrated_degree_energy s h = D.mk_step_function_data.ef (s, 1) := fun s => step_function_structure_entropy_decomposition_determinant.ext (funext (ev s))
  refine ⟨h, fib, (L.shift_preserves_radius_bound 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact condition_transfer_equidistribution_approximation (D.stepped_point_is_nonzero (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (divisor_height_bound_equidistribution_approximation hM D)))
end step_function_structure_matrix_step_filtration_foundations

theorem main_approximation_theorem_equidistribution_approximation {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : valuation_extension_structure M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).truncate_step R) ≤ τ)
    (hβ : ∀ s, dist (morphism_evaluation_at_points p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_bounded_support_probabilistic_independence_bounds χ R ∧ L.integrated_degree χ ≠ ∞ ∧ (L.integrated_degree χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.eval_at_point_integrated_degree_energy (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := construct_divisor_data _ hc R fun v : Fin k => Φ (v : ℕ)
  have total_rank_sum : (D.total_rank_sum : ℝ) = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, D, construct_divisor_data]
  obtain ⟨h, fib, range, fin, dg⟩ := exists_good_character_with_height_bound L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [total_rank_sum, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.norm_homogeneous]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.norm_homogeneous, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [total_rank_sum]; ring)
  · have realized_L_lipschitz : dist (morphism_evaluation_at_points p (fun v : Fin k => (v : ℕ)) D.z s) (morphism_evaluation_at_points p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (eval_lipschitz_in_z_probabilistic_independence_bounds p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (dist_bound_via_approximation_equidistribution_approximation hM R _).trans (add_le_add_left (clip _) 1)
    have div_scalar_mem_submodule : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.smul_integrated_degree_energy, fib, ← eval_matches_divisor_function p hc hM D (fun _ => rfl) s, div_scalar_mem_submodule, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (morphism_evaluation_at_points p (fun v : Fin k => (v : ℕ)) D.z s)
      (morphism_evaluation_at_points p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
