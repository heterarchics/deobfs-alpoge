module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.probabilistic_independence
public import Proofs.step_function_symmetry

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

namespace unit_det_p_adic_equality

variable {p : ℕ} [Fact p.Prime]

theorem unit_det_implies {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_over_Zp p))
    (hM : IsUnit M.det) : matrix_linear_independent M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem ultrametric_separation (h_intro_8 : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {x y : M.F}
    (h : ∀ ε > 0, corner_distance_structure x y ε) : x = y := by
  have hx : cauchy_seq_witt_vector p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using module_map_teichmuller.corner_distance_structure.norm_self_le x le_rfl⟩
  have hy : cauchy_seq_witt_vector p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_intro_8 p M (fun _ => x)).2.1 x y hx hy

end unit_det_p_adic_equality

open unit_det_p_adic_equality in
theorem main_struct_instance_witt_vector_teichmuller_main_properties : unit_det_p_adic_equality := by
  intro h_intro_8 p _ _ W n ζ ξ κ _ _ _ h_sum_filter hT σ _ _ M a hM hbase A _ _ Z w one_point_weighted_sum_probabilistic_independence_bounds hw
  obtain ⟨E, hE, box_extension_bound⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) one_point_weighted_sum_probabilistic_independence_bounds hw
    (fun b => by cases b
                 · exact unit_det_implies 1 (by simp)
                 · exact unit_det_implies M hM)
  have T_r_injective : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_sum_filter.base E a hE).symm
  refine ultrametric_separation h_intro_8 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := box_extension_bound (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [T_r_injective] at top
  simpa using (top.symm.trans bot)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
