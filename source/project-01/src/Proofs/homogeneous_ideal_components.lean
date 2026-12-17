module
public import Proofs.ideal_flat_base_transfer

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem ideal_is_homogeneous_of_components {ι R : Type} [CommRing R]
    {I : Ideal (MvPolynomial ι R)} (h : ∀ H ∈ I, ∀ m, homogeneousComponent m H ∈ I) :
    I.IsHomogeneous (homogeneousSubmodule ι R) := fun i r hr => by
  convert h r hr i using 1
  exact decomposition.decompose'_apply r i

theorem homogeneous_ideal_preserved_under_ring_hom : homogeneous_ideal_preserved_under_map := by
  intro B T ι _ _ φ 𝔞 depth_dist_bound
  have hI := (ideal_is_homogeneous_of_components depth_dist_bound).toIdeal_homogeneousCore_eq_self
  have left_kernel_of_one_minus_eps : (𝔞.map (MvPolynomial.map φ)).IsHomogeneous (homogeneousSubmodule ι T) := by
    rw [← hI]
    change (Ideal.span _).map _ |>.IsHomogeneous _
    rw [Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨a, d, hd⟩, -, rfl⟩, rfl⟩
    exact ⟨d, (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d a).1 hd).map φ)⟩
  exact fun H hH m => homogeneousComponent_mem_of_mem left_kernel_of_one_minus_eps hH m

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
