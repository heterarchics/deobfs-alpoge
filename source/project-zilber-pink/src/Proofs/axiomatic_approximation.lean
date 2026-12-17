import Proofs.sieve_approximation_implications
import Proofs.step_function_lipschitz_2
import Proofs.submodule_coloring_predicate

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.structure_lt_m.polynomial_function_family.single_coordinate_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m

theorem single_coordinate_approximation_from_axioms (hV : all_axioms_conjunction_approximation_framework) (threshold_bound_5 : zeta_distance_bounds) : single_coordinate_approximation := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_fiber_prop, -, -, -, eval_linear_fiber_at_infinity, h_eval_property, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz one_point_weighted_sum_probabilistic_independence_bounds hp
  have norm_nonneg_z : 0 ≤ z α := S.sizes_nonneg _ hz
  obtain ⟨g, hg⟩ := h_fiber_prop (Z α) (z α) π one_point_weighted_sum_probabilistic_independence_bounds norm_nonneg_z
  obtain ⟨fL, lL, lie_algebra_map_abbrev, hL⟩ := S.h_chain_threshold (z α) hz j
  obtain ⟨y, successor_x, vanishing_on_invertible_R_matrices, ny, ly⟩ := asymptotic_bounds_and_scaling.scaling_approximation_existence d (fL.map_submodule_by_linear g) ξ
  refine ⟨y, successor_x, ly _ (asymptotic_bounds_and_scaling.group_action_preserves_bounded lL g), ?_, ?_⟩
  · rw [d.degree_invariant_under_torsor g fL] at vanishing_on_invertible_R_matrices
    exact vanishing_on_invertible_R_matrices.trans (mul_le_mul_of_nonneg_left lie_algebra_map_abbrev ξ.coe_nonneg)
  intro P hP E hE
  have h_bound_44 := S.property_row_ops_weighted_comb P hP
  obtain ⟨mu_prime_at_base, h_e_eq_zero, h_remaining_3⟩ := hL P hP
  have loc : Loc (probabilistic_independence_bounds.shifted_index_map (z α) 0) := ⟨_, probabilistic_independence_bounds.depends_on_finite_set_probabilistic_independence_bounds_3 (z α) 0⟩
  have h1 := h_eval_property _ _ _ _ h_e_eq_zero (fun _ => loc) g
  have hoff : bounded_prime_predicate (transformed_process g fun _ : Unit => probabilistic_independence_bounds.shifted_index_map (z α) 0) (fun _ : Unit => Z α) π := by
    unfold bounded_prime_predicate transformed_process
    simpa using hg
  have h_coeff_eq_15 := eval_linear_fiber_at_infinity _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (zeta_function_truncation.only α)
  have Z_satisfies_relation := threshold_bound_5 S (fun _ : Unit => Z α) P (fun u => loc_action g (mu_prime_at_base u)) (E ∘ zeta_function_truncation.only α) (S.threshold_value + π) p
    (Pi.single ((), j) 1) hP h_coeff_eq_15 h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at Z_satisfies_relation
  have equiv_preserves_unit_coordinate : g • S.ζ P mu_prime_at_base (Pi.single ((), j) 1) = S.ζ P (fun u => loc_action g (mu_prime_at_base u)) (Pi.single ((), j) 1) :=
    h_bound_44.r_equivariance_under_sl2z mu_prime_at_base _ g h_e_eq_zero.1
  have span_inclusion : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ zeta_function_truncation.only α) (Pi.single ((), j) 1) :=
    zeta_function_truncation.xi_zeta_conversion h_bound_44 hE.1 (α, j) 1
  have submatrix_2 : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← h_bound_44.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.field_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g (S.lift (z α) j)) =
      ξ • (A.res P).map_submodule_by_linear g (A.field_map P (S.lift (z α) j)) := by
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, matroid_structure_entropy_decomposition_determinant_3.restriction_commutes_with_map]
  have t1 : dist (A.field_map P y) (A.field_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g (S.lift (z α) j))) ≤ 2 :=
    ((matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).map_submodule_by_linear g (A.field_map P (S.lift (z α) j))) (g • S.ζ P mu_prime_at_base (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ((A.res P).action_isometry_admissible_group_action g).dist_eq]
    exact h_remaining_3
  have t2 : dist ((A.res P).map_submodule_by_linear g (A.field_map P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.mutual_info_fano_fintype (S.threshold_value + π + p) := by
    rw [span_inclusion]
    calc _ ≤ dist ((A.res P).map_submodule_by_linear g (A.field_map P (S.lift (z α) j))) (g • S.ζ P mu_prime_at_base (Pi.single ((), j) 1)) +
          dist (g • S.ζ P mu_prime_at_base (Pi.single ((), j) 1)) (S.ζ P (E ∘ zeta_function_truncation.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.mutual_info_fano_fintype (S.threshold_value + π + p) := by
          exact add_le_add iso (by rw [equiv_preserves_unit_coordinate]; exact Z_satisfies_relation)
  calc dist (A.field_map P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.field_map P y) (A.field_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g (S.lift (z α) j))) +
        dist (A.field_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.mutual_info_fano_fintype (S.threshold_value + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, submatrix_2, normed_smul_metric_space.dist_smul_nnreal]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.mutual_info_fano_fintype (S.threshold_value + π + p)) + 2 := by ring

theorem prop_implication_9_unconditional : prop_implication_9 := fun hV _ threshold_bound_5 _ => single_coordinate_approximation_from_axioms hV threshold_bound_5

end bounded_height_framework.E.structure_lt_m.polynomial_function_family.single_coordinate_approximation
