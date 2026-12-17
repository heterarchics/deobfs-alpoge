import Proofs.root_height_bounds_3

namespace bounded_height_framework_2.D

def computability_of_root_height_bounds_3 : Prop :=
  ∀ (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (continuous_sum_fderiv_complex_part_sq : ℕ → ℕ → ℕ → ℕ), Computable B → Computable combined_degree_bound_bounded_height_framework →
    Computable (fun q : ℕ × ℕ × ℕ => continuous_sum_fderiv_complex_part_sq q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => constructed_bound B combined_degree_bound_bounded_height_framework continuous_sum_fderiv_complex_part_sq q.1 q.2.1 q.2.2)

end bounded_height_framework_2.D
