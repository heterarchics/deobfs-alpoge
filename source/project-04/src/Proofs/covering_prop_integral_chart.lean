import Proofs.det_fiber_integral_identity
import Proofs.fiber_sum_integral

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

theorem prop_implies_two_hypotheses_result : covering_props_and_polynomial_bound_implies_finite_integral_chart := by
  intro sh _ X _ C k β e σ r hC h g hg
  have hρ : 0 < r / 2 := half_pos h.1
  have hρr : r / 2 ≤ r := half_le_self h.1.le
  have key := fun i => change_of_variables_fiber_integral_2.change_of_variables_fiber_integral (f := branch_map (β i) (e i))
    (h := fun s => (g (σ i s) : ℝ≥0∞)) (punctured_disk_root_topology.punctured_disk_is_open (e i) (r / 2))
    (fun s hs => (punctured_disk_root_topology.opaque_function_differentiable_at_nonzero _ _ hs.1).differentiableWithinAt)
    (fun s hs => punctured_disk_root_topology.opaque_function_deriv_nonzero _ (h.2.2.1 i).1 hs.1)
    (ENNReal.continuous_coe.comp_continuousOn (hg.comp ((h.2.2.1 i).2.2.1.mono (punctured_disk_root_topology.punctured_disk_monotone_in_radius _ hρr))
      fun s hs => ((h.2.2.1 i).2.2.2 s (punctured_disk_root_topology.punctured_disk_monotone_in_radius _ hρr hs)).1))
  have hm := (punctured_disk_root_topology.complement_set_is_open C.Δ (r / 2)).measurableSet
  rw [change_of_variables_fiber_integral_2.fiber_sum_integral_formula, ← lintegral_add_compl _ hm, ← lintegral_indicator hm, ENNReal.add_lt_top,
    and_iff_left (change_of_variables_fiber_integral_2.fiber_sum_complement_finite sh hC hρ hg),
    lintegral_congr (change_of_variables_fiber_integral_2.fiber_sum_indicator_decomposition h hρ hρr fun x => g x),
    lintegral_finsetSum _ fun i _ => (key i).1, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_const, fun i => (key i).2]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
