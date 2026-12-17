module
public import Proofs.matroid_realization_tau
import Proofs.matrix_span_and_shift_action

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

theorem integer_matroid_realization.type_family_nonempty {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (R : τ.integer_matroid_realization) : Nonempty τ.chain_matroid_realization := by
  have hO (φ : ℝ) : R.def_vertical_submodule_shift_measure.structured_instance.shifted_tail φ Unit = R.computable_with_exp_bound φ := by rw [R.eq_pow_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.def_vertical_submodule_shift_measure.structured_instance.shifted_tail p.2 Unit) = R.def_vertical_submodule_shift_measure.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.def_vertical_submodule_shift_measure.structured_instance.span_relation_cone_pairing_decomposition fun p : T × ℝ => R.U p.1 ⊔ R.def_vertical_submodule_shift_measure.structured_instance.shifted_tail p.2 Unit :=
    (congrArg (R.def_vertical_submodule_shift_measure.structured_instance.span_relation_cone_pairing_decomposition (A := T × ℝ)) hatom).mpr R.def_vertical_submodule_shift_measure.gen
  exact ⟨{
    N := R.def_vertical_submodule_shift_measure.structured_instance
    to_witness := R.to_witness
    U := R.U
    mono := R.mono
    h_shift_eq := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.def_vertical_submodule_shift_measure.structured_instance.L Unit) = ⟨_, R.def_vertical_submodule_shift_measure.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact (R.def_vertical_submodule_shift_measure.shift_single_index ϑ (l, φ) _).trans (R.shift_decomposition_vertical_submodule_shift_measure_3 ϑ (l, φ))
    value := fun φ ρ κ _ _ v l => by rw [R.eq_pow_x]; exact R.eq_tau_r_minus_card φ v l }⟩

theorem type_family_nonempty : Nonempty τ.chain_matroid_realization :=
  τ.integer_matroid_realization_nonempty.elim fun R => R.type_family_nonempty
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
