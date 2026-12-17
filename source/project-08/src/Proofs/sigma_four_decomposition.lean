module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

theorem sigma_four_decomposition_chain_result : sigma_four_decomposition_chain := by
  intro hS hC Λ Λ' p t z hmem hdist hz
  rw [← (hS Λ' z hz).tsum_eq, tsum_mul_left, hC Λ Λ' p t z hmem hdist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have null_space_span_bound_bounded_integral_element : z - k * t ∉ Λ.lattice := fun h => hz ((hmem z).2 ⟨k, Finset.mem_range.1 hk, h⟩)
  rw [← (hS Λ (z - k * t) null_space_span_bound_bounded_integral_element).tsum_eq, tsum_mul_left]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
