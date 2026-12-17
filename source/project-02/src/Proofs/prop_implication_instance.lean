import Proofs.discriminant_fiber_multiplicity
import Proofs.coordinate_valuation_branches
import Proofs.root_multiplicity_decomposition
import Proofs.disconnected_components_nearby

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem prop_implication_chain_a_instance : lattice_reduction_implication_chain_a := by
  intro hL hP hE hF hD hG B γ k d φ f u D β hB hk hφ hf he hN hdis
  obtain ⟨b, hb⟩ := (hF B γ k φ f hB hk hφ hf).1
  obtain ⟨Δ, x, H⟩ := existence_of_witness_tuple_discriminant_fiber_algebra hL hF hG hB hk hφ hf he hN hb
  obtain ⟨c, hc, hg⟩ := (hD B γ k φ f hB hk hφ hf).2.2.1 D b hdis hb
  refine and_assoc.1 ⟨?_, fun p hp p' hp' kernel_nonzero h ε hε => H.togood_parametrization_structure.disconnected_components_nearby hp hp' kernel_nonzero h hε⟩
  by_cases hβ : (u.F β).Separable
  · have hn := H.togood_parametrization_structure.branch_cardinality_equality hβ
    have hD0 : ¬ D.IsRoot β := fun h0 => hb.discriminant_nonzero_for_basis hk hn (by rw [hg β hn, h0.eq_zero, mul_zero])
    rw [hn, rootMultiplicity_eq_zero hD0, zero_add]
    exact ⟨H.separable_fiber_multiplicity_k hL hE hβ, rfl⟩
  · obtain ⟨ι, _, e, σ, r, hloc, commutator_in_r⟩ := H.nonseparable_fiber_multiplicity_bound hL hE hβ
    rw [hloc.branch_cardinality_equality H hL.weakly_differentiable_of_norm_bounded]
    exact ⟨commutator_in_r, hloc.root_multiplicity_plus_card_eq_degree H hL.weakly_differentiable_of_norm_bounded hP.det_limit_noetherian hc hg⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
