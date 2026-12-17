import Proofs.mv_poly_local_bound
import Proofs.meromorphic_pole_approximation

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

open meromorphic_pole_approximation in
theorem covering_chart_analytic_properties_implication : implication_prop_b_covering_map_analytic_foundations := by
  intro sh upper_half_digit de X _ C k β e σ r hC h
  exact ⟨fun f i hf => differentiable_on_composition_meromorphic_pole_approximation sh hC h hf i,
    fun f hf => ⟨meromorphic_at_composition sh hC h, meromorphic_function_chart sh hC h hf⟩,
    fun φ i hφ => approximation_integer_witness_for_valued sh hC h hφ i, fun φ i hφ => approximation_real_witness_for_function sh hC h hφ i,
    (de X C k β e σ r hC h).1, (de X C k β e σ r hC h).2, upper_half_digit X C k β e σ r hC h⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
