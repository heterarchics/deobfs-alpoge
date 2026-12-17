module

public import Proofs.weighted_log_bound
public import Proofs.log_ratio_asymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_asymptotics
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : place_type_measure_minkowski_constructions} {u v w : ℕ → ℕ}

theorem eventually_bounded_by_upper (h_intro_var_12 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.summand_weight i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [h_intro_var_12.1] with i hu
  cases 𝔭 with
  | fin u => simp [place_type_measure_minkowski_constructions.summand_weight, place_type_measure_minkowski_constructions.u]
  | inf u => simpa [place_type_measure_minkowski_constructions.summand_weight] using one_le_two.trans hu

variable (W : main_structure_measure_minkowski_constructions R a b c)

end entropy_decomposition_determinant.measure_minkowski_constructions.log_asymptotics
