module
public import Proofs.bivariate_poly_density
public import Proofs.auxiliary_height_bounds
public import Proofs.diophantine_height_bounds

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

def evaluation_bounds_and_jacobian : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ), bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable e C → wronskian_subgrowth_bound

def counting_bound_implies_zero_set_cardinality_prop : Prop := ∀ K : ℕ → ℕ, valuation_height_bounds_4.diophantine_counting_height_bounds.bounded_counting_function K → subvariety_point_count_bound

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
