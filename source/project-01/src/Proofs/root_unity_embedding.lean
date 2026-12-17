module
public import Proofs.theta_function_bidegree_pair

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem root_of_unity_in_embedding_range_gaussian_theta_transformations_2 : root_of_unity_in_embedding_range_gaussian_theta_transformations_3 := by
  intro M L _ i ζ hζ x hx
  have hle : cyclotomic_subfield M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end bounded_height_framework_2.gaussian_theta_transformations
