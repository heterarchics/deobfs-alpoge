import Proofs.weighted_solution_construction

open scoped NNReal
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding

variable [size_parameter_class]

theorem tau_bound_from_solution_combinatorial_weight_encoding_3 : tau_bound_from_solution_combinatorial_weight_encoding_2 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ size_parameter_class.sz k := by have := size_parameter_class.lam_ge_100 k; omega
  have hM : ∀ m : ι, normalized_vertex_weight x m ≤ 1 := fun m => by
    unfold normalized_vertex_weight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show vertex_weight_fn x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
