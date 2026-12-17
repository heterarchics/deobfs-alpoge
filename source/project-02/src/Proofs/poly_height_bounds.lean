import Proofs.diophantine_approx_instance
import Proofs.diophantine_approximation_transfer
import Proofs.poly_height_bound
import Proofs.iterated_ackermann_height_bound

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2
open V.algebraic_independence_bounding

theorem iterated_ackermann_computability_and_bound : computability_and_bound_for_iter23 := by
  have good : good_function_structure_probabilistic_independence_bounds (iterated_ackermann_composite_height_bound_conjectures_3 22) := by
    rw [iterated_ackermann_composite_succ_recurrence 21, iterated_ackermann_composite_succ_recurrence 20]
    exact Cone.cone_iter20_satisfies_property.iterated_99_composition.iterated_99_composition
  rw [computability_and_bound_for_iter23, iterated_ackermann_composite_succ_recurrence 22]
  exact ⟨computability_preservation_result _ computability_and_growth_bound_iter22.1, fun _ _ three le =>
    diophantine_approximation_main.diophantine_approx_from_height diophantine_approximation_main.full_implies_reduced.2.2.1 good computability_and_growth_bound_iter22.2 three le⟩

theorem log_height_bound_for_roots_height_bound_conjectures_3 : log_height_bound_for_roots_field_extension_valuation := diophantine_approximation_main.diophantine_approx_main iterated_ackermann_computability_and_bound.2

theorem homogeneous_poly_height_bound_with_exp (s δ : ℕ) (three : 3 ≤ δ) (le : δ ≤ s) :
    homogeneous_poly_height_bound_height_bound_conjectures_3 δ (1 / (s + 1)) (Real.exp (iterated_ackermann_composite_height_bound_conjectures_3 23 s)) :=
  height_bound_from_hypothesis_height_bound_conjectures_3 three (by omega) (by positivity) (iterated_ackermann_computability_and_bound.2 s δ three le)

theorem uniform_boundedness_holds : finitely_many_exceptional_places := diophantine_approximation_main.full_implies_reduced.2.2.2.2

theorem subalgebra_degree_bound (s g : ℕ) (pos : 0 < g) (le : g ≤ s) (F : Type) [Field F] [NumberField F] (hF : finrank ℚ F ≤ s)
    (A : Subalgebra F F⸨X⸩) (hA : smooth_subalgebra_with_pole_count g A) : dependent_height_comparison_bound g A ((1 + 1 / (s + 1)) *
      (sum_log_abs_norm_places {w : FinitePlace F | ¬ height_bounds_product_formula g A w.1} + Real.log |(discr F : ℝ)|) + iterated_ackermann_composite_height_bound_conjectures_3 22 s) := by
  have fin := uniform_boundedness_holds F g A pos hA
  have h := computability_and_growth_bound_iter22.2 s g pos le F hF A fin.toFinset hA fun w hw =>
    not_not.1 fun bad_locus => hw (fin.mem_toFinset.2 bad_locus)
  rwa [fin.coe_toFinset] at h

end bounded_height_framework.height_bound_conjectures_2
