module
public import Proofs.weighted_homogeneous_reduction_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem weight_positive_vanishing_implies_nonvanishing : main_implication_chain_2_graded_kernel_cone := by
  intro h_intro_var_47 𝒞 p _ k _ x g w P hI hP hg kernel_nonzero hw
  by_contra! house_zero_eq_zero_house_function_and_theta_polynomials
  have hpos : ∀ y, 0 < 𝒞.wt y → (x (.inr y)).coeff 0 = 0 :=
    h_intro_var_47 𝒞 k (fun l => (x l).coeff 0) (fun G hG => aeval_coeff_zero_vanishing_graded_kernel_cone (hI G hG)) house_zero_eq_zero_house_function_and_theta_polynomials
  rw [P.as_sum, map_sum] at kernel_nonzero
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
  rw [ev, aeval_monomial] at hsne
  have complex_sign_to_zmod2 : ∀ v ∈ s.support, (x v.1.1).coeff v.1.2 ≠ 0 := fun v boolean_component_weight h0 => hsne <| by
    rw [Finsupp.prod, Finset.prod_eq_zero boolean_component_weight (by rw [h0, zero_pow (Finsupp.mem_support_iff.mp boolean_component_weight)]),
      mul_zero]
  have h_inv_weight_sq : ∀ v ∈ s.support, 𝒞.action_2 v.1.1 * p ^ v.1.2 = p * v.1.2 := by
    intro v boolean_component_weight
    rcases cone_depth_classification v with ⟨m | y, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (house_zero_eq_zero_house_function_and_theta_polynomials m) (complex_sign_to_zmod2 _ boolean_component_weight)
    · have hy : 𝒞.wt y = 0 := by
        by_contra h
        exact complex_sign_to_zmod2 _ boolean_component_weight (hpos y (Nat.pos_of_ne_zero h))
      simp [ghost_var_zero, Cone.action_2, hy]
    · simp [ghost_var_one, Cone.action_2]
  have hw' : w = p * Finsupp.weight (fun v : tree_node_tree_pullback_submodule 𝒞.depth => v.1.2) s := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    rw [smul_eq_mul, smul_eq_mul, h_inv_weight_sq v boolean_component_weight, mul_left_comm]
  have hle := (le_weightedTotalDegree _ hs).trans hg
  rcases hw with hdvd | hlt
  · exact hdvd ⟨_, hw'⟩
  · rw [hw'] at hlt
    exact absurd hlt (not_lt.mpr (Nat.mul_le_mul_left p hle))

end bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main
