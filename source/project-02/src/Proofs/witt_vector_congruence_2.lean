import Proofs.witt_vector_point_relation

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace componentwise_congruence_transitivity

theorem congruence_transitive {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : witt_vector_finsupp p} (huv : u.sub_module_monotone_structure n v)
    (hvw : v.sub_module_monotone_structure n w) : u.sub_module_monotone_structure n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end componentwise_congruence_transitivity

theorem witt_vector_equivalence : componentwise_congruence_transitivity := by
  intro h_intro_130 h_intro_assumption_2 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_intro_assumption_2 p m w hw
  exact (h_intro_130 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (componentwise_congruence_transitivity.congruence_transitive huw hc))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
