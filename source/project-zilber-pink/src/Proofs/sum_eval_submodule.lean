module
public import Proofs.fixed_submodule_decomposition
public import Proofs.step_indicator_integrals

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace inner_product_step_eval
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem sum_eval_eq_value {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.is_fixed_decomposition k A) (x : h.W.M.F) :
    ∑ j, fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) = x.step_mean := by
  have hj : ∀ j, fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) =
      ∫ a, (entropy_decomposition_determinant.valued_lattice.val (A j ⊓ x.step a) - if a ≤ 0 then entropy_decomposition_determinant.valued_lattice.val (A j) else 0) := by
    intro j
    rw [normed_smul_metric_space.hermitian_trace_form_symmetric]
    exact entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_of_set (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.lattice_meet_integrable (A j) x)]
  rw [← entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.eval_top_equals_norm x, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_of_set]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, entropy_decomposition_determinant.valued_lattice.val (A j ⊓ x.step a) = entropy_decomposition_determinant.valued_lattice.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [finite_strict_complete_distance.val_unfold, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, entropy_decomposition_determinant.valued_lattice.val (A j) = entropy_decomposition_determinant.valued_lattice.val (⊤ : h.W.M.Sub Unit) := by
    simp only [finite_strict_complete_distance.val_unfold]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end inner_product_step_eval

end additive_combinatorics_sieve.Field
