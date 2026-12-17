module
public import Proofs.periodic_norm_bounds
public import Proofs.step_function_operations
public import Proofs.witt_vector_frobenius

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.truncation_asymptotic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M}

theorem truncation_preserves_bound {D : ℕ} {c : ℝ} {y : M.F} (h : N.bounded_lattice_approximation p D c y) (A : ℝ≥0) :
    N.bounded_lattice_approximation p D (max c 0) (y.is_rat_trunc A) := by
  intro f hf hper a
  have hs := (h.mono (le_max_left c 0)) f hf hper
  have h0 : 0 ≤ max c 0 / (p : ℝ) ^ D := div_nonneg (le_max_right c 0) (pow_nonneg (Nat.cast_nonneg p) D)
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs <;> first
    | exact le_top
    | exact hs a
    | exact (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot _).le.trans bot_le
    | (exfalso; linarith)

theorem scalar_mul_commutes_truncation (u : (weighted_family M)ˣ) (A : ℝ≥0) (y : M.F) :
    units_to_order_iso_sub u • y.is_rat_trunc A = (units_to_order_iso_sub u • y).is_rat_trunc A := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [val_preserving_equiv_subgroup.smul_step_eq_apply, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, val_preserving_equiv_subgroup.smul_step_eq_apply]
  split_ifs <;> first
    | rfl
    | exact OrderIso.map_top _
    | exact OrderIso.map_bot _

theorem truncation_preserves_relation {L : Type} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {c : ℝ} (hc : 0 ≤ c) (h : corner_distance_structure x y c)
    (A : ℝ≥0) : corner_distance_structure (x.is_rat_trunc A) (y.is_rat_trunc A) c := by
  have key : ∀ {z w : step_function_structure_entropy_decomposition_determinant L}, (∀ a, z.step a ≤ w.step (a - c)) →
      ∀ a, (z.is_rat_trunc A).step a ≤ (w.is_rat_trunc A).step (a - c) := by
    intro z w hzw a
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs <;> first
      | exact le_top
      | exact bot_le
      | exact hzw a
      | (exfalso; linarith)
  exact ⟨key h.1, key h.2⟩

end spectral_character_approximation.cone_evaluation_bounds.truncation_asymptotic_bounds
