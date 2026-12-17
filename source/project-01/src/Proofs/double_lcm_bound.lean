module
public import Proofs.theta_uniform_bounds
public import Proofs.symplectic_transitivity_result

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

private theorem double_lcm_bound_positive {L L' : ℕ → ℕ} {g : ℕ} (hL : 0 < L g) (hL' : 0 < L' g) :
    0 < double_lcm_bound L L' g :=
  Nat.mul_pos two_pos (Nat.lcm_pos (by norm_num) (Nat.lcm_pos hL hL'))

private theorem divisibility_from_relation {L L' : ℕ → ℕ} {g M : ℕ}
    (h : double_lcm_bound L L' g ∣ M) :
    2 ∣ M ∧ 4 ∣ M ∧ L g ∣ M ∧ L' g ∣ M := by
  have hl : Nat.lcm 4 (Nat.lcm (L g) (L' g)) ∣ M := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h
  have h_reg_cond : Nat.lcm (L g) (L' g) ∣ M := (Nat.dvd_lcm_right _ _).trans hl
  exact ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_lcm_left _ _).trans hl,
    (Nat.dvd_lcm_left _ _).trans h_reg_cond, (Nat.dvd_lcm_right _ _).trans h_reg_cond⟩

theorem lcm_bound_satisfies_property_gaussian_theta_transformations : lcm_bound_satisfies_property_height_discriminant_degree_bounds := by
  intro intro_hypothesis_5 hprime trans_degree_exact h_theta_transformations_2 L L' hB hS g
  obtain ⟨hdesc, gaussian_transformations⟩ := main_composite_theorem_gaussian_theta_transformations alternative_main_conclusion
    main_structural_result_proved main_convergence_prop_gaussian_theta_transformations_2 main_result_21
    galois_equivariance_implies_polynomial_action_gaussian_theta_transformations_3 main_result_gaussian_theta_transformations_24
    (fun g M => main_result_gaussian_theta_transformations_17 (g := g) (M := M)) main_result_gaussian_theta_transformations_18
    fourier_uniqueness_theorem (fun g M => main_result_gaussian_theta_transformations_2 (g := g) (M := M))
    subfield_span_property_holds main_theorem_gaussian_theta_transformations_3 main_result_97
  refine ⟨double_lcm_bound_positive (hB g).1 (hS g).1, fun M hM hdvd => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact base_case_twisted_period_equivalence_at_zero M hM
  obtain ⟨h_derivation_kernel, h4, h_theta_6, finrank_le_d_3⟩ := divisibility_from_relation hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_derivation_kernel
  exact main_implication_g_positive_gaussian_theta_transformations_3 scaling_invariance_of_vanishing_gaussian_theta_transformations_3 hprime trans_degree_exact
    prime_ideal_equality_from_independence_gaussian_theta_transformations_3 algebraic_independence_preserved_under_ring_iso_gaussian_theta_transformations_3 g M hM hg h2 h_derivation_kernel
    (intro_hypothesis_5 nonvanishing_on_divisible_level_holds finset_preservation_under_sigma_permutation h_theta_transformations_2 instance_gaussian_theta_transformations_6 g M hM h4
      ((hB g).2 M hM h_theta_6) ((hS g).2 M hM finrank_le_d_3)
      (main_implication_vanishing_gaussian_theta_transformations_2 closure_under_ring_maps_and_twists_gaussian_theta_transformations_2 g M hM (hdesc g M)
        (gaussian_transformations g M hM)))

end bounded_height_framework_2.gaussian_theta_transformations
