module

public import Proofs.measure_convergence_transform
public import Proofs.ultrafilter_weight_convergence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem valuation_model_structure_entropy_decomposition_determinant.nonempty_entropy_decomposition_determinant_3 (P : valuation_model_structure_entropy_decomposition_determinant) : Nonempty normalization_structure := by
  obtain ⟨W, hW, phi_from_scaled⟩ := exists_good_weight_sequence
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.existence_of_J_and_delta W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.J_delta_satisfy_property h hW).tov_nonempty is_entropy_decomposition_determinant_3
  obtain ⟨h_l_times_q_pow, l_degree⟩ := phi_from_scaled P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.J_delta_satisfy_property h hW, r, gen, hl.height_prod_le h hW r, hl.add h hW r, hl.lift h hW r,
    hl.lift_distance_isometry h hW r⟩, hl.normal_form_exists h hW r, h_l_times_q_pow, l_degree⟩⟩
end entropy_decomposition_determinant
