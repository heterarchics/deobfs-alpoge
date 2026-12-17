module

public import Proofs.witt_vector_decomposition
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace componentwise_congruence_transitivity

theorem congruence_transitive {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : witt_vector_finsupp p} (huv : u.SubmoduleRelation n v)
    (hvw : v.SubmoduleRelation n w) : u.SubmoduleRelation n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end componentwise_congruence_transitivity

theorem witt_vector_equivalence : componentwise_congruence_transitivity := by
  intro h_intro_58 h_intro_assumption p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_intro_assumption p m w hw
  exact (h_intro_58 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (componentwise_congruence_transitivity.congruence_transitive huw hc))

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
