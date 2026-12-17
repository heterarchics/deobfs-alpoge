module
public import Proofs.cone_rank_bound
public import Proofs.growth_divisibility_bounds
public import Proofs.degree_bound_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.gaussian_theta_transformations Fintype
open scoped Nat TensorProduct

theorem lift_preserves_cone_existence_simultaneous_vanishing_lift_3 : lift_preserves_simultaneous_vanishing_lift_5 := by
  intro G G' h_iso hT bounded_submodule_family g M s T cone_satisfaction_2 hs
  obtain ⟨N, F, hN₀, h_family_bound_2, ht_result, hrank, group_convolution_form, hcard, hypothesis_name, ⟨hF⟩⟩ := bounded_submodule_family g M s T cone_satisfaction_2 hs
  obtain ⟨hg2, -⟩ := cone_satisfaction_2
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_family_bound_2 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := lifted_growth_divisibility_bound h_iso hgs h_family_bound_2 ht_result hrank group_convolution_form hN₀
  refine ⟨_, hb.1, ?_⟩
  have hA := cone_rank_bound h_iso.1 hT T hs hg hN hN₀ h_family_bound_2 hF hypothesis_name hcard
  have hη : card T.cone.η ≤ s := by
    obtain ⟨_, _, _, _, weighted_monomial_function⟩ := hs.sized
    have := weighted_monomial_function.2.1
    simp only [Fintype.card_sum] at this
    omega
  have hc : T.cone.cone_bounded_degree_monic_family (s * s) := by
    obtain ⟨f, hf, -, hq, -⟩ := hs.lift_coefficient_tuple
    refine uniform_filtration_lift_structure.cone_monopoly_property hη fun y => ?_
    obtain ⟨q, hqm, hqb, h_q_bound_4⟩ := hq y
    refine ⟨q, hqm, hqb.1, ?_⟩
    exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1) h_q_bound_4
  exact uniform_filtration_lift_structure.cone_approx_seq_monotone (fun _ => hb.2) (uniform_filtration_lift_structure.cone_property_monotone_graded_kernel_cone hg hA hc le_rfl)

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
