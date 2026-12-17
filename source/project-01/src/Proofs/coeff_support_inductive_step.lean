module
public import Proofs.graded_complex_coefficient_chain

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

private theorem coeff_support_erase_membership {ι B κ : Type*} [LinearOrder ι]
    [CommRing B] {c : Finset ι → κ → add_monoid_algebra_int_indexed ι B} {J : Finset ι} {l : κ} {a : ι → ℤ}
    (ha : a ∈ (alternating_sum_over_subsets c J l).coeff.support) :
    ∃ j ∈ J, a ∈ (c (J.erase j) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha
  simp only [alternating_sum_over_subsets, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at ha
  obtain ⟨j, hj, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨j, hj, Finsupp.mem_support_iff.2 fun h => kernel_nonzero (by simp [h])⟩

theorem inductive_step_property_holds_graded_flatness_complex : inductive_step_property_graded_flatness_complex := by
  intro ι B κ _ _ _ n μ c
  refine ⟨fun hc => ⟨fun J left_kernel_of_one_minus_eps => ?_, fun J l a ha i hi => ?_⟩, fun hc J l a ha => ?_⟩
  · unfold alternating_sum_over_subsets at left_kernel_of_one_minus_eps
    obtain ⟨j, hj, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero left_kernel_of_one_minus_eps
    rw [← Finset.card_erase_add_one hj, hc.card_eq _ fun h => kernel_nonzero (by simp [h])]
  · obtain ⟨j, -, ha⟩ := coeff_support_erase_membership ha
    exact hc.atom_in_empty_support _ l a ha i fun hi' => hi (Finset.mem_of_mem_erase hi')
  · obtain ⟨j, -, ha⟩ := coeff_support_erase_membership ha
    exact hc _ l a ha

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
