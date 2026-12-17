module

public import Proofs.valuation_step_function_energy
import Proofs.quadratic_form_optimality
import Proofs.shift_measure_integrability

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

private theorem valuation_sup_inf_inequality_probabilistic_independence_bounds (x y : iteration_data (chain_threshold_structure.one_2 K) M) (T : Finset K) :
    iteration_data.bound_sum_involving_T6 (x ⊔ y) + iteration_data.bound_sum_involving_T6 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (iteration_data.ev (s : OnePoint K) x ⊓ iteration_data.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ iteration_data.bound_sum_involving_T6 x + iteration_data.bound_sum_involving_T6 y := by
  have h := iteration_data.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h

private def push (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := M) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) :
    BoundedLatticeHom (iteration_data (chain_threshold_structure.one_2 K) M) (iteration_data (chain_threshold_structure.one_2 K) M) where
  toFun := iteration_data.hom φ hφ
  map_sup' := iteration_data.hom_preserves_join_complete_lattice_valuation_rank_2 φ hφ
  map_inf' := iteration_data.hom_preserves_meet_complete_lattice_valuation_rank_2 φ hφ
  map_top' := iteration_data.hom_maps_top_to_top φ hφ
  map_bot' := valued_complete_lattice.val_nonpos_eq_bot (by rw [iteration_data.hom_preserves_val_complete_lattice_valuation_rank_2, valued_complete_lattice.val_bot])

private theorem step_evaluation_commutes (c : step_function_structure_matrix_step_filtration_foundations M) (s : K) (a : ℝ) :
    iteration_data.ev (s : OnePoint K) ((c.martingale_from_chain (chain_threshold_structure.one_2 K) 0).step a) = (c.ef (s, 1)).step a := rfl

private theorem integral_step_bound_probabilistic_independence_bounds (c : step_function_structure_matrix_step_filtration_foundations M) :
    ∫⁻ a, iteration_data.bound_sum_involving_T6 ((c.martingale_from_chain (chain_threshold_structure.one_2 K) 0).step a) ≤ ENNReal.ofReal c.bound_sum_involving_T6 := by
  obtain ⟨fin, le⟩ := c.transformed_element_satisfies_properties (Λ := chain_threshold_structure.one_2 K) 0
  rw [chain_threshold_structure.Q_trivial_eq_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem evaluation_meets_submodule (s : OnePoint K) (U : M.Sub Unit) (x : iteration_data (chain_threshold_structure.one_2 K) M) :
    iteration_data.congruence_bound s (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) x = val (U ⊓ iteration_data.ev s x) := by
  rw [iteration_data.step_top_bot_reduction s (a := 0) (step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U le_rfl)
    (fun b hb => step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by simpa using hb)), step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_comm]
  rfl

private theorem sum_valuation_bound_probabilistic_independence_bounds {k : ℕ} (D : matrix_step_function_data_structure M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) (hg : ∀ v, D.g v = one_point_to_matrix_matrix_step_filtration_foundations (c v : OnePoint K)) {x : iteration_data (chain_threshold_structure.one_2 K) M}
    (hx : iteration_data.bound_sum_involving_T6 x ≠ ∞) : ∑ v, val (U v ⊓ iteration_data.ev (c v : OnePoint K) x) - (iteration_data.bound_sum_involving_T6 x).toReal ≤
      inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) (D.horner_eval.martingale_from_chain (chain_threshold_structure.one_2 K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.reduced_matrix_construction ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.linear_map_preserves_reduction v (scaled_y0 (nd v)) = 0 := fun v => by simp [matrix_step_function_data_structure.linear_map_preserves_reduction, hg, nd, one_point_to_matrix_matrix_step_filtration_foundations, scaled_y0]
  have H := D.neg_at_zero (chain_threshold_structure.one_2 K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.optimality_dual_bound hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, evaluation_meets_submodule] at h
  exact h

theorem nonempty_admissible_structure {K : Type} [Field K] [Infinite K] (M : finite_strict_complete_distance.{0} K) (hM : M.top_val = 1) :
    Nonempty (valuation_extension_structure M hM) :=
  ⟨{ S := iteration_data (chain_threshold_structure.one_2 K) M
     top_val_eq_one := iteration_data.val_eq_M_val.trans hM
     ev := fun s => iteration_data.ev (s : OnePoint K)
     x1_val_eq := fun s => iteration_data.x1_val_eq (s : OnePoint K)
     ev_spec_iso_inv_eq_ring_hom := fun s => iteration_data.top_eval_is_top_complete_lattice_valuation_rank_2 (s : OnePoint K)
     const_nat_is_pred := iteration_data.unit_submodule_bounded_lattice_hom _ M
     ev_nat_seq_eq := fun _ _ => rfl
     dg := iteration_data.bound_sum_involving_T6
     norm_of_trivial_submodule := iteration_data.norm_of_trivial_submodule
     limit_bound := iteration_data.limit_bound
     drop := valuation_sup_inf_inequality_probabilistic_independence_bounds
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), iteration_data.hom_preserves_val_complete_lattice_valuation_rank_2 φ (hφ Unit), fun _ _ => rfl, iteration_data.hom_decreases_rank φ (hφ Unit)⟩
     hn := fun D => ⟨D.horner_eval.martingale_from_chain (chain_threshold_structure.one_2 K) 0, step_evaluation_commutes D.horner_eval, integral_step_bound_probabilistic_independence_bounds D.horner_eval,
       fun U c hz hg _ hx => sum_valuation_bound_probabilistic_independence_bounds D U c hz hg hx⟩ }⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
