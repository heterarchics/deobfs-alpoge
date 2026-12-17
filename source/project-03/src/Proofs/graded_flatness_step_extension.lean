module
public import Proofs.graded_complex_homotopy

@[expose] public section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open graded_complex

private lemma zero_image_has_finite_support {ι B : Type*} [CommRing B] (J : Finset ι) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (0 : add_monoid_algebra_int_indexed ι B) := by
  simp [renaming_disjoint_stabilizer_probabilistic_independence_bounds_2]

private lemma zero_image_has_degree_property {ι B : Type*} [Fintype ι] [CommRing B] (m : ℤ) :
    coeff_support_sum_eq m (0 : add_monoid_algebra_int_indexed ι B) := by
  simp [coeff_support_sum_eq]

theorem base_implies_step_extension_graded_flatness_complex_2 : base_implies_step_extension_graded_flatness_complex_3.{u} := by
  intro boolean_component_weight ι B _ _ _ C j n m e he hhom
  classical
  have hlift := fun J => boolean_component_weight ι B C j J m (e J) (he.atom_in_empty_support J) (hhom J)
  refine ⟨fun J => if J.card = n then (hlift J).choose else 0, ⟨fun J left_kernel_of_one_minus_eps => ?_, fun J l => ?_⟩,
    fun J l => ?_, funext fun J => ?_⟩
  · by_contra h
    exact left_kernel_of_one_minus_eps (by simp [h])
  · split_ifs
    · exact (hlift J).choose_spec.1 l
    · exact zero_image_has_finite_support J
  · dsimp only
    split_ifs
    · exact (hlift J).choose_spec.2.1 l
    · exact zero_image_has_degree_property _
  · by_cases h : J.card = n
    · simp only [apply_diff_matrix, h, reduceIte]
      exact (hlift J).choose_spec.2.2
    · have he0 : e J = 0 := by
        by_contra h0
        exact h (he.card_eq J h0)
      simp [apply_diff_matrix, h, he0]

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
