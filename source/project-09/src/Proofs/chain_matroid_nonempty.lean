module

public import Proofs.tau_nonnegativity
import Proofs.shift_submodule_lattice

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

theorem integer_matroid_realization.nonempty_given_rank {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (R : τ.integer_matroid_realization) : Nonempty τ.chain_matroid_realization := by
  have hO : ∀ φ, R.product_measure_structure.construct_metric_structure.shifted_tail φ Unit = R.computable_with_exp_bound φ := fun φ => (R.eq_shift_neg_pow φ Unit).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.product_measure_structure.construct_metric_structure.shifted_tail p.2 Unit) = R.product_measure_structure.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.product_measure_structure.construct_metric_structure, R.chain_from_atTop_convergence, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.product_measure_structure.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.product_measure_structure.shift_univ_eq_sigma ϑ (l, φ) _
  · rw [R.eq_shift_neg_pow]
    exact R.product_measure_rel_eq_tau_r_minus_card φ v l
theorem nonempty_given_rank : Nonempty τ.chain_matroid_realization := τ.tau_type_nonempty.elim integer_matroid_realization.nonempty_given_rank
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
