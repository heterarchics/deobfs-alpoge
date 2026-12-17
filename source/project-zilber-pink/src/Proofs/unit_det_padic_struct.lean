import Proofs.witt_vector_properties

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair transported_element)

namespace unit_det_p_adic_equality

variable {p : ℕ} [Fact p.Prime]

theorem unit_det_implies {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_over_Zp p))
    (hM : IsUnit M.det) : matrix_factorization_of_submodule M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem ultrametric_separation (h_intro_24 : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.positive_valuation_set p)} {x y : M.F}
    (h : ∀ ε > 0, witt_congruence_pair x y ε) : x = y := by
  have hx : cauchy_seq_witt_vector p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using module_map_teichmuller.witt_congruence_pair.identity_2 x le_rfl⟩
  have hy : cauchy_seq_witt_vector p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_intro_24 p M (fun _ => x)).2.1 x y hx hy

end unit_det_p_adic_equality

open unit_det_p_adic_equality in
theorem main_struct_instance_witt_vector_teichmuller_main_properties : unit_det_p_adic_equality := by
  intro h_intro_24 p _ _ W n ζ ξ κ _ _ _ h_sum_filter hT σ _ _ M a hM hbase A _ _ Z w one_point_weighted_sum_probabilistic_independence_bounds hw
  obtain ⟨E, hE, box_extension_bound⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) one_point_weighted_sum_probabilistic_independence_bounds hw
    (fun b => by cases b
                 · exact unit_det_implies 1 (by simp)
                 · exact unit_det_implies M hM)
  have joint_condition_transfer : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_sum_filter.base E a hE).symm
  refine ultrametric_separation h_intro_24 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := box_extension_bound (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [joint_condition_transfer] at top
  simpa using (top.symm.trans bot)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
