import Proofs.sieve_approximation_implications
import Proofs.evaluation_lipschitz_scaling
import Proofs.submodule_vanishing_filter

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.single_coordinate_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem single_coordinate_approximation_from_axioms (hV : all_axioms_conjunction_approximation_framework) (threshold_bound : zeta_distance_bounds) : single_coordinate_approximation := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_fiber_prop, -, -, -, eval_linear_fiber_at_infinity, h_eval_property, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz morphism_evaluation_at_points hp
  have norm_nonneg_z : 0 ≤ z α := S.sizes_nonneg _ hz
  obtain ⟨g, hg⟩ := h_fiber_prop (Z α) (z α) π morphism_evaluation_at_points norm_nonneg_z
  obtain ⟨fL, lL, lie_algebra_map_abbrev, hL⟩ := S.h_chain_threshold (z α) hz j
  obtain ⟨y, successor_x, vanishing_on_invertible_R_matrices, ny, ly⟩ := asymptotic_bounds_and_scaling.kernel_eq_image_pi_smul d (fL.map_scalar_mult g) ξ
  refine ⟨y, successor_x, ly _ (asymptotic_bounds_and_scaling.group_action_preserves_predicate lL g), ?_, ?_⟩
  · rw [d.degree_invariant_under_torsor g fL] at vanishing_on_invertible_R_matrices
    exact vanishing_on_invertible_R_matrices.trans (mul_le_mul_of_nonneg_left lie_algebra_map_abbrev ξ.coe_nonneg)
  intro P hP E hE
  have h_bound_23 := S.weighted_sum_is_homomorphism P hP
  obtain ⟨schwarz_lemma_monotonicity, h_e_eq_zero, h_remaining_2⟩ := hL P hP
  have loc : Loc (probabilistic_independence_bounds.shifted_exp_index (z α) 0) := ⟨_, probabilistic_independence_bounds.depends_on_finite_set_probabilistic_independence_bounds_2 (z α) 0⟩
  have h1 := h_eval_property _ _ _ _ h_e_eq_zero (fun _ => loc) g
  have hoff : twisted_all_steps_in_complement (transformed_process g fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index (z α) 0) (fun _ : Unit => Z α) π := by
    unfold twisted_all_steps_in_complement transformed_process
    simpa using hg
  have h_coeff_eq_9 := eval_linear_fiber_at_infinity _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (zeta_function_truncation.only α)
  have of_target := threshold_bound S (fun _ : Unit => Z α) P (fun u => loc_rename g (schwarz_lemma_monotonicity u)) (E ∘ zeta_function_truncation.only α) (S.threshold_value + π) p
    (Pi.single ((), j) 1) hP h_coeff_eq_9 h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at of_target
  have aeval_valuation_one_preserved : g • S.ζ P schwarz_lemma_monotonicity (Pi.single ((), j) 1) = S.ζ P (fun u => loc_rename g (schwarz_lemma_monotonicity u)) (Pi.single ((), j) 1) :=
    h_bound_23.r_equivariance_under_sl2z schwarz_lemma_monotonicity _ g h_e_eq_zero.1
  have G_C_H_product_vanishing : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ zeta_function_truncation.only α) (Pi.single ((), j) 1) :=
    zeta_function_truncation.zeta_single_decompose h_bound_23 hE.1 (α, j) 1
  have char_coeff_map_range : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← h_bound_23.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.res_functorial_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (S.lift (z α) j)) =
      ξ • (A.res P).map_scalar_mult g (A.res_functorial_map P (S.lift (z α) j)) := by
    rw [adelic_structure.proj_smul_x, adelic_structure.equivariant_under_to]
  have t1 : dist (A.res_functorial_map P y) (A.res_functorial_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (S.lift (z α) j))) ≤ 2 :=
    ((adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).map_scalar_mult g (A.res_functorial_map P (S.lift (z α) j))) (g • S.ζ P schwarz_lemma_monotonicity (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, ((A.res P).action_isometry_admissible_group_action g).dist_eq]
    exact h_remaining_2
  have t2 : dist ((A.res P).map_scalar_mult g (A.res_functorial_map P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.mutual_info_fano_bound_fintype (S.threshold_value + π + p) := by
    rw [G_C_H_product_vanishing]
    calc _ ≤ dist ((A.res P).map_scalar_mult g (A.res_functorial_map P (S.lift (z α) j))) (g • S.ζ P schwarz_lemma_monotonicity (Pi.single ((), j) 1)) +
          dist (g • S.ζ P schwarz_lemma_monotonicity (Pi.single ((), j) 1)) (S.ζ P (E ∘ zeta_function_truncation.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.mutual_info_fano_bound_fintype (S.threshold_value + π + p) := by
          exact add_le_add iso (by rw [aeval_valuation_one_preserved]; exact of_target)
  calc dist (A.res_functorial_map P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.res_functorial_map P y) (A.res_functorial_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (S.lift (z α) j))) +
        dist (A.res_functorial_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.mutual_info_fano_bound_fintype (S.threshold_value + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, char_coeff_map_range, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.mutual_info_fano_bound_fintype (S.threshold_value + π + p)) + 2 := by ring

theorem prop_implication_9_unconditional : prop_implication_9 := fun hV _ threshold_bound _ => single_coordinate_approximation_from_axioms hV threshold_bound

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.single_coordinate_approximation
