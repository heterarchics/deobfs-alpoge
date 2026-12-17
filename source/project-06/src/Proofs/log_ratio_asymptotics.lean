module

public import Proofs.ultrafilter_height_convergence
public import Proofs.place_type_minkowski
public import Proofs.tensor_table_approximation_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_asymptotics
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data}

theorem log_over_x_tendsto_zero_log_asymptotics_2 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ultrafilter_J_tendsto_atTop

theorem linear_log_ratio_tendsto_s (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (log_over_x_tendsto_zero_log_asymptotics_2 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [entropy_asymptotic_bounds.J_eventually_positive] with i left_kernel_of_one_minus_eps
  field_simp

variable {A B : indexed_integer_family_abbrev} {x y : ℕ → ℝ}

end entropy_decomposition_determinant.measure_minkowski_constructions.log_asymptotics
