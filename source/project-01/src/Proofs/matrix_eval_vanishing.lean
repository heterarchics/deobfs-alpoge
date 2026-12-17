module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private theorem matrix_eval_vanishing_equivalence {g M : ℕ} (hM : 0 < M)
    (hfin : finite_solution_set_gaussian_theta_transformations g M) (exp_nilpotent_intertiner : polynomial_summability g M)
    (huniq : rational_matrix_uniqueness g) (h_det_bound : denominator_bound_property_gaussian_theta_transformations g M)
    (R : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      eval (sum_elim_theta_map M τ z) R = 0) ↔ ∀ A v, mv_poly_theta_eval R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun galois_representation_structure_sigma_decomposition_and_lattice => mv_poly_theta_eval R galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ kernel_nonzero
      have hne' : ∑ m ∈ R.support, R.coeff m * theta_series_at_point m A' v' ≠ 0 := kernel_nonzero
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (h_det_bound hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := exp_nilpotent_intertiner hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := exp_nilpotent_intertiner hM R τ z hτ
    have h0 : HasSum (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        mv_poly_theta_eval R galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem main_structural_result_proved : main_conclusion_gaussian_theta_transformations_3 := by
  intro g M hM hcomp hfin exp_nilpotent_intertiner huniq h_det_bound h_deg htc φ k hk hφ σ hσ P h_proj_3
  have key := fun R => matrix_eval_vanishing_equivalence hM hfin exp_nilpotent_intertiner huniq h_det_bound R
  calc P ∈ vanishing_ideal_gaussian_theta_transformations_2 g M
      ↔ ∀ d e A v, mv_poly_theta_eval (double_weighted_homogeneous_component d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, mv_poly_theta_eval (double_weighted_homogeneous_component d e
          (permuted_aeval_hom σ (twisting_factor M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, h_deg φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ permuted_aeval_hom σ (twisting_factor M k) (P.map (φ : ℂ →+* ℂ)) ∈ vanishing_ideal_gaussian_theta_transformations_2 g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end bounded_height_framework_2.gaussian_theta_transformations

end
