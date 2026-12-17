import Proofs.valuation_intermediate_field
import Proofs.transcendence_basis_embedding
import Proofs.trace_integral_valuation
set_option autoImplicit false
namespace derivation_approximation_framework.trace_integral_valuation
theorem den (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : derivation_approximation_framework.valuation_span_membership := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg teichmuller_rep_eval kernel_induced_distance
  have t := transcendence_basis_transfer_trace_integral_valuation j teichmuller_rep_eval.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (lifted_char_poly_eval k K fg σ z t).1
  refine combined_construction j t fg teichmuller_rep_eval.tb teichmuller_rep_eval.fg fr.1 g fun O o a b derivation_value_valuation_bound => ?_
  obtain ⟨u, hu, e⟩ := kernel_induced_distance O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (transcendence_bounded_freeness.dual_pair_separation.J.wronskian_det_derivation_valuation_bounds_6 D u) ≤ 1 := quotient_finite_rank O _ fun p q => derivation_value_valuation_bound (D p) (fun y => ⟨_, (derivation_approximation_framework.dvr_transcendence_basis_embedding.swap_sum_components j t d0.dual teichmuller_rep_eval.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end derivation_approximation_framework.trace_integral_valuation
