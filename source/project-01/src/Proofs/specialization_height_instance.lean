import Proofs.specialization_height_bound_4
import Proofs.specialization_discriminant_bound
import Proofs.specialization_height_chain
import Proofs.minimal_prime_finset
import Proofs.automorphism_cardinality_bound
import Proofs.transcendence_bounded_freeness_4
import Proofs.discriminant_galois_bound
import Proofs.ideal_cardinality_bound
import Proofs.computable_height_bound
import Proofs.gauge_height_discriminant_bound

namespace ideal_saturation_main_theorems.L

theorem instance_specialization_height_bounds : specialization_implication_chain_structure where
  spec_height_bound_fn := structure_gauge_implies_specialization_height_bound
  h_chain := specialization_discriminant_bound_chain
  ideal_height_spectrum_bound := chained_implication_specialization_height_bounds
  finite_ideals := implication_chain_three_props_specialization_height_bounds
  gauge_to_cardinality := structure_gauge_data_implies_automorphism_cardinality_bound
  galois_bound := implies_condition_L
  spec_implication_chain := lemma_L
  countP := main_implication_chain_for_ideal_bounds
  holds := computable_height_bound_from_gauge_data

end ideal_saturation_main_theorems.L

theorem ideal_saturation_main_theorems.computable_height_bound.holds : ideal_saturation_main_theorems.computable_height_bound.effective_bounded_finiteness :=
  have o := ideal_saturation_main_theorems.K.theorem_K_g
  have q := ideal_saturation_main_theorems.K.instance_K_g
  have l := q.to_skeleton o
  have c := q.chartAt o l
  ideal_saturation_main_theorems.L.main_implication_theorem ideal_saturation_main_theorems.K.gauge_data_property_holds ideal_saturation_main_theorems.K.extended_data_property_holds ideal_saturation_main_theorems.K.full_framework_gauge_exists ideal_saturation_main_theorems.L.instance_specialization_height_bounds (ideal_saturation_main_theorems.E.instance_C0.search ideal_saturation_main_theorems.E.analytic_data_instance) ideal_saturation_main_theorems.B.transcendence_degree_valuation_existence_holds ideal_saturation_main_theorems.K.K_prop
    ideal_saturation_main_theorems.K.height_bound_adjoin_top_holds ideal_saturation_main_theorems.K.primitive_recursive_height_discriminant_bound ideal_saturation_main_theorems.F.valuation_subring_transfer_property_effective_nullstellensatz_implication_chain (q.main_implication_21 o l c (q.valuation_monotone o l c))
    (q.valuation_ring_inclusion o l c (q.valuation_monotone o l c) (q.valuation_tools o) (q.integral_membership o)) (q.inter_implication_j o l) (q.pick o)
