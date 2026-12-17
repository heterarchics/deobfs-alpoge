import Proofs.valuation_intermediate_field
import Proofs.transcendence_basis_embedding_2
import Proofs.trace_integral_valuation
set_option autoImplicit false
namespace derivation_approximation_framework.trace_integral_valuation
theorem den (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : derivation_approximation_framework.valuation_span_membership := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg G_composition gt_implies_trivial_gt
  have t := transcendence_basis_transfer_trace_integral_valuation j G_composition.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (main_result_6_2 k K fg σ z t).1
  refine index_type_constructor j t fg G_composition.tb G_composition.fg fr.1 g fun O o a b scalar_mul_filtration_step => ?_
  obtain ⟨u, hu, e⟩ := gt_implies_trivial_gt O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D u) ≤ 1 := half_rank O _ fun p q => scalar_mul_filtration_step (D p) (fun y => ⟨_, (derivation_approximation_framework.dvr_transcendence_basis_embedding.swap_sum_components j t d0.dual G_composition.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end derivation_approximation_framework.trace_integral_valuation
