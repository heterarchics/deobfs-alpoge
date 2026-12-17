import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem trivial_lattice_approximation_construction : sum_decomposition_by_erase := by
  intro p _ _ W _ σ Γ _ _ Z x s i one_point_weighted_sum_probabilistic_independence_bounds hx hi
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family one_point_weighted_sum_probabilistic_independence_bounds hx
  rw [← weighted_avg_insert_decompose cone_indep_bounds (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end bounded_height_framework.E.lattice_approximation_construction
