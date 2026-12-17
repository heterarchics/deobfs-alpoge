import Proofs.transcendence_bounded_freeness_7
import Proofs.good_elements_subfield
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_bounded_freeness.matrix_bound_from_data
open height_chain_conjectures MvPolynomial Module IntermediateField Filter reduction_valuation_roth E291425 ENNReal
noncomputable section

def valuation_to_abs_value (σ : ultrafilter_limit_structure_reduction_valuation_roth) : canonical_height_and_annihilator_conjectures.growth_param_conditions.field_structure_def where
  σ := σ
  K _ := ⟨⊥, inferInstance⟩
  neg _ := (σ.limit_of_eventually_constant _).trans (σ.upper_density_const_zero ofReal_ne_top)
theorem abs_value_iff_characterization (σ : ultrafilter_limit_structure_reduction_valuation_roth) (a : σ.Q) : (valuation_to_abs_value σ).closure_under_ops_analytic_closure_operations a ↔ poly_roots_set a ∧ σ.norm_tuple ![1, a] ≠ ⊤ :=
  and_congr_left fun _ => eventually_congr (.of_forall fun _ => IntermediateField.mem_bot.trans (exists_congr fun _ => eq_comm))
theorem taylor_map_existence (σ : ultrafilter_limit_structure_reduction_valuation_roth) : ∃ T : Subfield σ.Q, ∀ a, a ∈ T ↔ poly_roots_set a ∧ σ.norm_tuple ![1, a] ≠ ⊤ :=
  (valuation_to_abs_value σ).good_elements_form_subfield.imp fun _ h a => (h a).trans (abs_value_iff_characterization σ a)
theorem nonzero_family_not_top (σ : ultrafilter_limit_structure_reduction_valuation_roth) {ι : Type} [Fintype ι] (a : ι → σ.Q) (h : ∀ i, poly_roots_set (a i) ∧ σ.norm_tuple ![1, a i] ≠ ⊤) : σ.norm_tuple a ≠ ⊤ :=
  (valuation_to_abs_value σ).nonzero_family_not_top a fun i => (abs_value_iff_characterization σ _).2 (h i)

end
end transcendence_bounded_freeness.matrix_bound_from_data
