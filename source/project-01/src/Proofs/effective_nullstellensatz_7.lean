module
public import Proofs.effective_nullstellensatz_14

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

theorem effective_nullstellensatz_implication_instance : effective_nullstellensatz_implication_gaussian_theta_transformations_3 := by
  intro h_homogeneous_in_set exp_nilpotent_intertiner total_coeff_degree ι _ _ V
  obtain ⟨T, p₁, hT⟩ := exp_nilpotent_intertiner ι V.dependent V.eqn V.Δ
  obtain ⟨C, p₂, hC⟩ := total_coeff_degree ι V.dependent V.eqn
  refine ⟨T, C + T * V.Δ.totalDegree, max p₁ p₂, fun p _ hp K _ _ f hf => ?_⟩
  have hmem := hT p (lt_of_le_of_lt (le_max_left _ _) hp) K f (h_homogeneous_in_set ι V K f hf)
  obtain ⟨c, total_degree_bound_9, hc⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) K _ hmem
  refine ⟨c, fun i => ?_, hc⟩
  have h1 : (map (Int.castRingHom K) V.Δ ^ T * f).totalDegree ≤
      T * V.Δ.totalDegree + f.totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_mono (support_map_subset _ _)
  have := total_degree_bound_9 i
  omega

end bounded_height_framework_2.gaussian_theta_transformations
