import Proofs.root_height_bounds_3

namespace bounded_height_framework.D

def computability_of_root_height_bounds_3 : Prop :=
  ∀ (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ), Computable B → Computable combined_degree_bound_bounded_height_framework →
    Computable (fun q : ℕ × ℕ × ℕ => sigma_embedding_s_component q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => galois_representation_data B combined_degree_bound_bounded_height_framework sigma_embedding_s_component q.1 q.2.1 q.2.2)

end bounded_height_framework.D
