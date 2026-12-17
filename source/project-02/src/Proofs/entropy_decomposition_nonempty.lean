module

public import Proofs.embedding_measure_convergence
public import Proofs.ultrafilter_convergence_bound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem valuation_model_structure_entropy_decomposition_determinant.nonempty_entropy_decomposition_determinant_2 (P : valuation_model_structure_entropy_decomposition_determinant) : Nonempty valuation_filter_convergence_property := by
  obtain ⟨W, hW, pow⟩ := ultrafilter_convergence_existence
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exists_J_delta_satisfying_property W (hyperfilter ℕ)
  have h := hl.J_delta_satisfy h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.adjoin_root_element_decomposition is_closed_entropy_decomposition_determinant_3
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.finprod_2 h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.lift_distance_preserved h𝒰 hW r⟩,
    hl.normal_form h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end entropy_decomposition_determinant
