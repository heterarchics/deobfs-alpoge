module

public import Proofs.diagram_eval_lipschitz
public import Proofs.empty_module_15
import Proofs.submodule_vanishing_filter
import Proofs.setoid_kernel_refinement

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem zeta_function_identity {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (hM : M.top_val = 1) {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v)) {s : K × K} (hs : s ≠ 0) :
    mackey_point_evaluation hM N D.z s = (D.h hM).support_pair s :=
  diagram_eval_eq_hom hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def three_by_three_integer_matrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem norm_of_construction_eq_companion (K : Type) [Field K] (v : Fin 3) : matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (projective_three_points K v) = matrix_map_int_to_ring K (three_by_three_integer_matrices v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [projective_three_points, matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations, three_by_three_integer_matrices, matrix_map_int_to_ring]
theorem det_eq_one_measure_minkowski_constructions_2 (v : Fin 3) : (three_by_three_integer_matrices v).det = 1 := by
  fin_cases v <;> simp [three_by_three_integer_matrices]
theorem lift_matrix_height_bound (v : Fin 3) : matrix_max_abs_entry (three_by_three_integer_matrices v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [three_by_three_integer_matrices]
theorem pair_zero_one_ne_zero_measure_minkowski_constructions_2 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : adelic_structure} {Γ : Type} {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} {l : ℝ≥0} {ρ : ℕ}
theorem map_commutes_with_tower_measure_minkowski_constructions (P : Nat.Primes) (h : Loc Z) : A.res_functorial_map P (approximation_step_frobenius_approximation_convergence A.toadmissible_structure_entropy_decomposition_determinant l Z) = approximation_step_frobenius_approximation_convergence (A.res P) l Z := by
  rw [approximation_step_frobenius_approximation_convergence, adelic_structure.proj_smul_x, adelic_structure.F_eq_res_F P (probabilistic_independence_bounds.kernel_F_is_valid_point h), approximation_step_frobenius_approximation_convergence]
theorem map_commutes_with_measure_minkowski_constructions_2 (P : Nat.Primes) (y : A.M.F) : A.res_functorial_map P (frobenius_power_apply ρ y) = frobenius_power_apply ρ (A.res_functorial_map P y) := by
  rw [frobenius_power_apply, frobenius_power_apply, adelic_structure.proj_dilation, adelic_structure.projection_commutes_with_map_lattice_configuration_box_element]

theorem depends_on_bound_and_step_property {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) (hl : l ≠ 0) (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    A.finite_step_range_condition (frobenius_power_apply ρ (approximation_step_frobenius_approximation_convergence A.toadmissible_structure_entropy_decomposition_determinant l Z)) ∧
    d.D (frobenius_power_apply ρ (approximation_step_frobenius_approximation_convergence A.toadmissible_structure_entropy_decomposition_determinant l Z)) ≤ C * (normed_smul_metric_space.norm_from_origin (approximation_step_frobenius_approximation_convergence A.toadmissible_structure_entropy_decomposition_determinant l Z) + 1) ∧
    ∀ a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) Unit ((frobenius_power_apply ρ (approximation_step_frobenius_approximation_convergence A.toadmissible_structure_entropy_decomposition_determinant l Z)).step a) := by
  have on := path_x.F_preserves_support (probabilistic_independence_bounds.depends_on_iff_ker_containment.1 h)
  have h_valid_index := on.loc_scale (ξ := l) (by positivity)
  rw [approximation_step_frobenius_approximation_convergence, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.ring_component_def _ 1 0 one_pos ρ ⟨I, h_valid_index⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [frobenius_power_apply, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top _, .gen ⟨_, _, ⟨I, h_valid_index⟩, h_valid_index, rfl⟩, .bot _]

theorem local_implies {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) (h : Loc Z) : A.finite_step_range_condition (frobenius_power_apply ρ (approximation_step_frobenius_approximation_convergence A.toadmissible_structure_entropy_decomposition_determinant l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [approximation_step_frobenius_approximation_convergence, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
    exact (adelic_structure.finite_step_range_condition.zero_2.quantize_step 0 one_pos).truncate_step ρ
  · exact (depends_on_bound_and_step_property hA hl h.choose_spec).1

theorem mass_bound_by_reduced_mass {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.finite_step_range_condition (y v))
    (hρ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) ρ) (P : Nat.Primes) : normed_smul_metric_space.norm_from_origin (mackey_point_evaluation A.mass (projective_three_points ℚ) y (0, 1)) ≤
      normed_smul_metric_space.norm_from_origin (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (projective_three_points _) (fun v => A.res_functorial_map P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := diagram_data_existence (M := A.M) injective_of_embedding (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := diagram_data_existence (M := (A.res P).M) injective_of_embedding (ρ := fun _ => ρ)
    fun v => adelic_structure.preserved_under_submodule_elimination_and_entropy_2 P (hρ v)
  let E : adelic_structure.bounded_matrix_family A 3 := ⟨D, three_by_three_integer_matrices, fun v => (hg v).trans (norm_of_construction_eq_companion ℚ v), det_eq_one_measure_minkowski_constructions_2, hf, 1, lift_matrix_height_bound⟩
  obtain ⟨total_coefficient_gap, h0, -, hP⟩ := hA.goodReduction E
  have distance_p1X_2L := (hP P D' ⟨fun v => (hg' v).trans (norm_of_construction_eq_companion _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ) (pair_zero_one_ne_zero_measure_minkowski_constructions_2 _)
  rw [← zeta_function_identity _ D' hg' (pair_zero_one_ne_zero_measure_minkowski_constructions_2 _), ← zeta_function_identity _ D hg (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ), hz'] at distance_p1X_2L
  rw [eq_measure_minkowski_constructions_2 (A.res P).mass P injective_of_embedding fun v => ⟨ρ, adelic_structure.preserved_under_submodule_elimination_and_entropy_2 P (hρ v)⟩]
  exact le_of_sq_le_sq (distance_p1X_2L.ge.trans' (by linarith [h0 P])) (norm_nonneg_normed_cone_structure_2 _)

end entropy_decomposition_determinant.measure_minkowski_constructions
