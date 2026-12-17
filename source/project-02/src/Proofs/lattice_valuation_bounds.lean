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

private theorem valuation_sup_inf_inequality_probabilistic_independence_bounds (x y : type_c (chain_threshold_structure.multiset_nil K) M) (T : Finset K) :
    type_c.sup_value (x ⊔ y) + type_c.sup_value (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (type_c.ev (s : OnePoint K) x ⊓ type_c.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ type_c.sup_value x + type_c.sup_value y := by
  have h := type_c.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h

private def push (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.neg_log (M := M) (φ.app Unit A) = finite_strict_complete_distance.neg_log A) :
    BoundedLatticeHom (type_c (chain_threshold_structure.multiset_nil K) M) (type_c (chain_threshold_structure.multiset_nil K) M) where
  toFun := type_c.hom φ hφ
  map_sup' := type_c.hom_preserves_join_complete_lattice_valuation_rank_2 φ hφ
  map_inf' := type_c.hom_preserves_meet_complete_lattice_valuation_rank_2 φ hφ
  map_top' := type_c.hom_maps_top_to_top φ hφ
  map_bot' := valued_complete_lattice.val_nonpos_eq_bot (by rw [type_c.poly_val_map_commute, valued_complete_lattice.val_bot])

private theorem step_evaluation_commutes (c : step_function_structure_matrix_step_filtration_foundations M) (s : K) (a : ℝ) :
    type_c.ev (s : OnePoint K) ((c.martingale_from_chain (chain_threshold_structure.multiset_nil K) 0).step a) = (c.ef (s, 1)).step a := rfl

private theorem integral_step_bound_probabilistic_independence_bounds (c : step_function_structure_matrix_step_filtration_foundations M) :
    ∫⁻ a, type_c.sup_value ((c.martingale_from_chain (chain_threshold_structure.multiset_nil K) 0).step a) ≤ ENNReal.ofReal c.sup_value := by
  obtain ⟨fin, le⟩ := c.transformed_element_satisfies_properties (Λ := chain_threshold_structure.multiset_nil K) 0
  rw [chain_threshold_structure.Q_trivial_eq_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem evaluation_meets_submodule (s : OnePoint K) (U : M.Sub Unit) (x : type_c (chain_threshold_structure.multiset_nil K) M) :
    type_c.congruence_bound s (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) x = val (U ⊓ type_c.ev s x) := by
  rw [type_c.step_top_bot_reduction s (a := 0) (step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U le_rfl)
    (fun b hb => step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by simpa using hb)), step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_comm]
  rfl

private theorem sum_valuation_bound_probabilistic_independence_bounds {k : ℕ} (D : matrix_step_function_data_structure M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) (hg : ∀ v, D.g v = one_point_to_matrix_matrix_step_filtration_foundations (c v : OnePoint K)) {x : type_c (chain_threshold_structure.multiset_nil K) M}
    (hx : type_c.sup_value x ≠ ∞) : ∑ v, val (U v ⊓ type_c.ev (c v : OnePoint K) x) - (type_c.sup_value x).toReal ≤
      inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) (D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.multiset_nil K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.union_translated_tiles ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.valuation_eventually_max v (scaled_y0 (nd v)) = 0 := fun v => by simp [matrix_step_function_data_structure.valuation_eventually_max, hg, nd, one_point_to_matrix_matrix_step_filtration_foundations, scaled_y0]
  have H := D.neg_at_zero (chain_threshold_structure.multiset_nil K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.optimality_dual_bound hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, evaluation_meets_submodule] at h
  exact h

theorem nonempty_admissible_structure {K : Type} [Field K] [Infinite K] (M : finite_strict_complete_distance.{0} K) (hM : M.top_val = 1) :
    Nonempty (valuation_extension_structure M hM) :=
  ⟨{ S := type_c (chain_threshold_structure.multiset_nil K) M
     top_val_eq_one := type_c.val_eq_M_val.trans hM
     ev := fun s => type_c.ev (s : OnePoint K)
     x1_val_eq := fun s => type_c.x1_val_eq (s : OnePoint K)
     ev_spec_iso_inv_eq_ring_hom := fun s => type_c.top_eval_is_top_complete_lattice_valuation_rank_2 (s : OnePoint K)
     card_le_pow_self := type_c.unit_submodule_bounded_lattice_hom _ M
     ev_nat_seq_eq := fun _ _ => rfl
     dg := type_c.sup_value
     norm_of_trivial_submodule := type_c.norm_of_trivial_submodule
     limit_bound := type_c.limit_bound
     drop := valuation_sup_inf_inequality_probabilistic_independence_bounds
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), type_c.poly_val_map_commute φ (hφ Unit), fun _ _ => rfl, type_c.hom_decreases_rank φ (hφ Unit)⟩
     hn := fun D => ⟨D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.multiset_nil K) 0, step_evaluation_commutes D.mk_step_function_data, integral_step_bound_probabilistic_independence_bounds D.mk_step_function_data,
       fun U c hz hg _ hx => sum_valuation_bound_probabilistic_independence_bounds D U c hz hg hx⟩ }⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
