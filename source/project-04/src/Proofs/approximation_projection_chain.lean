import Proofs.sieve_approximation_implications

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.approximation_projection_chain_implications
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem prop_a_implies_b_implies_c_implies_d_approximation_projection_chain_implications : axioms_hypotheses_projection_imply_negation_invariance := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have h1 := hq P hP theta_in_nonunits E hE
  have hm : (S.ζ P E a).step_mean = 0 := (S.weighted_sum_is_homomorphism P hP).mean E a hE.1
  have hc : (S.ζ P E a).shift_by_neg_mean = S.ζ P E a := by
    simp only [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, hm, neg_zero, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem prop_a_implies_b_implies_e_restriction_embedding : axioms_hypotheses_imply_embedding_restriction := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have h_k_exists_2 := hComp _ Z E p hE i
  have h1 := hq P hP theta_in_nonunits (E ∘ i) h_k_exists_2
  dsimp only at h1 ⊢
  rwa [(S.weighted_sum_is_homomorphism P hP).sub E i a hE.1 ha]

theorem implies_prop_a_implies_b_implies_e : axioms_hypotheses_imply_nonneg_scalar_invariance := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have h1 := hq P hP theta_in_nonunits E hE
  dsimp only at h1 ⊢
  rw [adelic_structure.proj_smul_x, (S.weighted_sum_is_homomorphism P hP).smul E ξ a hE.1, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem implies_implication_prop_a : axioms_hypotheses_imply_sparse_to_approx_bound_transfer := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have h1 := hq P hP theta_in_nonunits E hE
  have h2 := S.of_target P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.res_functorial_map P y) (S.ζ' P E a)
      ≤ dist (A.res_functorial_map P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.approximation_projection_chain_implications
