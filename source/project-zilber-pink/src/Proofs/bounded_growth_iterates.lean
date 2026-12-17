import Proofs.cyclotomic_height_bounds
import Proofs.self_referential_existence
import Proofs.ackermann_iterate_monotone

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework
open almost_complex_lattice_automorphic gl_scaling_invariance
def bounded_growth_on_sets (F : ℕ → ℕ) (S : zeta_measure_structure) : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → both_parts_in_set F (S.C D) (F R)
def triple_iterate_bounded_growth : Prop := ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → diophantine_approximation_and_covering.matrix_entrywise_bounded_analytic F → approximation_data_main.valuation_pair_statement F → approximation_data_main.main_axiom_system F S → approximation_data_main.coefficient_bound_instance F S → bounded_growth_on_sets (iterate_99^[3] F) S
variable {F : ℕ → ℕ} {S : zeta_measure_structure}
theorem double_iterate_property (submatrix_2 : Ab_condition_def) (g : fast_growing_structure F) (i : bounded_growth_on_sets F S) : X.condition_one_x (iterate_99 (iterate_99 F)) S := fun D R s => by
  obtain ⟨ζ, a, z, m, l, c, l', h⟩ := submatrix_2 F g D _ _ (i D R s)
  have e : iterate_99 F (F R) ≤ iterate_99 (iterate_99 F) R := ((J.g_implies_g_iterated g).mono (J.operator_increases_value g R)).trans (J.iterated_ack5_le_ack6 (J.g_implies_g_iterated g) (a := 2) (b := 99) (by decide) R)
  exact ⟨ζ, monotone_nat_index a e, z, m, l.trans e, c, l'.trans e, h⟩
theorem single_iterate_property (fiber_norm_scaling : m_def_14) (g : fast_growing_structure F) (i : bounded_growth_on_sets F S) : X.m_def_14 (iterate_99 F) S := fun D R k s f =>
  (fiber_norm_scaling F D _ _ k (i D R s) f).imp fun _ h => ⟨monotone_nat_index h.1 (A_compose_function_bound g (by decide)), h.2⟩
end fast_growing_bounds_algebraic.transcendence_flatness_framework
