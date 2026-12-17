module

public import Proofs.diagram_eval_lipschitz
public import Proofs.empty_module_12
import Proofs.step_filtration_morphism
import Proofs.stepped_point_degree_decomposition
import Proofs.pi_submodule_lattice
import Proofs.orthogonal_pair_projection

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {M : finite_strict_complete_distance.{0} ℚ} {a c : ℕ}

private theorem height_bound_from_approximation_measure_minkowski_constructions (hM : M.top_val = 1) {z : M.F} {ρ : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z ρ) : normed_smul_metric_space.norm_from_origin z ≤ ρ := by
  obtain ⟨-, low, high⟩ := bounded_iff.2 h
  have sq := step_function_structure_entropy_decomposition_determinant.second_moment_bound_by_R low high
  rw [show entropy_decomposition_determinant.top_val (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_2 z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

def construct_4x4_matrix_data (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  reduced_matrix_construction v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

theorem first_column_of_matrix (z : Fin 4 → M.F) (ρ h) : (fun v => (construct_4x4_matrix_data ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem linear_combination_property_measure_minkowski_constructions (z : Fin 4 → M.F) (ρ h) : (construct_4x4_matrix_data ha hac z ρ h).twisted_all_steps_in_complement (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, construct_4x4_matrix_data, this.ne']

theorem height_inequality_four_elements (hM : M.top_val = 1) {z₀ z₁ gamma_in_level3_implies y : M.F} (ρ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies, y] v) (ρ v)) :
    normed_smul_metric_space.norm_from_origin ((construct_4x4_matrix_data ha hac _ ρ h).ef (1, -1)) ≤
      normed_smul_metric_space.norm_from_origin (mackey_point_evaluation hM (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] (0, 1)) + normed_smul_metric_space.norm_from_origin y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have z3_satisfies_property_R1 : ∀ v : Fin 3, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have is_step_fn_filtration : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := diagram_data_existence (injective_of_embedding (K := ℚ)) z3_satisfies_property_R1
  have drop : (construct_4x4_matrix_data ha hac _ ρ is_step_fn_filtration).mk_step_function_data.ef (1, -1) = D.mk_step_function_data.ef (1, -1) := by
    have e := matrix_step_filtration_foundations.scaling_under_embedding_shift D (construct_4x4_matrix_data ha hac _ ρ is_step_fn_filtration) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [construct_4x4_matrix_data, projective_three_points, matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations]
    · rw [hz]
      fin_cases v <;> simp [construct_4x4_matrix_data]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : normed_smul_metric_space.norm_from_origin (D.mk_step_function_data.ef (1, -1)) = normed_smul_metric_space.norm_from_origin (mackey_point_evaluation hM (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] (0, 1)) := by
    have e : mackey_point_evaluation hM (projective_three_points ℚ) D.z (1, -1) = D.mk_step_function_data.ef (1, -1) := diagram_eval_eq_hom hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact diagram_eval_norm_independent hM injective_of_embedding (fun v => ⟨_, z3_satisfies_property_R1 v⟩) p0 (by simp)
  have realized_L_lipschitz := matrix_step_filtration_foundations.eval_distance_le_sum_of_distances (construct_4x4_matrix_data ha hac _ ρ h) (construct_4x4_matrix_data ha hac _ ρ is_step_fn_filtration) rfl (1, -1) p0
  rw [drop, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points _ (linear_combination_property_measure_minkowski_constructions ha hac _ ρ h)] at realized_L_lipschitz
  have sum : ∑ v, dist (![z₀, z₁, gamma_in_level3_implies, y] v) (![z₀, z₁, gamma_in_level3_implies, 0] v) = normed_smul_metric_space.norm_from_origin y := by
    simp [Fin.sum_univ_four, normed_smul_metric_space.norm_from_origin]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left realized_L_lipschitz _)

theorem approximation_of_linear_combination_measure_minkowski_constructions (z : Fin 4 → M.F) (ρ h) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((construct_4x4_matrix_data ha hac z ρ h).ef (1, -1)) (∑ v, ρ v) :=
  matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points _ (linear_combination_property_measure_minkowski_constructions ha hac z ρ h) ▸ (construct_4x4_matrix_data ha hac z ρ h).stepped_point_is_nonzero (by simp)

theorem main_inequality_four_elements {A : adelic_structure} {d : entropy_structure A} {C : ℝ} (select_local_pick_structure : d.descent_inequality C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ gamma_in_level3_implies y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_q_pow_le_rho : 1 ≤ ρ₀) (h_psi_prop_4 : 1 ≤ ρ₁)
    (fin : ∀ v, A.finite_step_range_condition (![z₀, z₁, gamma_in_level3_implies, y] v)) (int : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : adelic_structure.geometric_data A) : ∃ h' : A.M.F, A.finite_step_range_condition h' ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations h' (3 * ρ₀ + ρ₁) ∧
      normed_smul_metric_space.norm_from_origin h'.shift_by_neg_mean ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.deficiency_minus_weighted_log ν y + A.defect_term a y z₀ + A.defect_term b y z₁ + A.defect_term c y gamma_in_level3_implies + d.cross_entropy_sum y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (normed_smul_metric_space.norm_from_origin y.shift_by_neg_mean * (normed_smul_metric_space.norm_from_origin (mackey_point_evaluation A.mass (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] (0, 1)) + normed_smul_metric_space.norm_from_origin y) +
          9 * ρ₁ ^ 2) + (d.deficiency_minus_weighted_log ν z₀ + d.deficiency_minus_weighted_log ν z₁ + d.deficiency_minus_weighted_log ν gamma_in_level3_implies) - d.deficiency_minus_weighted_log ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, frobenius_composition⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have approximation_step_frobenius_approximation_convergence := range ▸ approximation_of_linear_combination_measure_minkowski_constructions ha hac _ _ int
  have shift_by_neg_mean := step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (L := A.M.Sub Unit) A.mass ((construct_4x4_matrix_data ha hac _ _ int).ef (1, -1))
  refine ⟨_, adelic_structure.mass_le_height_all_rational_points _ fin _, approximation_step_frobenius_approximation_convergence, shift_by_neg_mean.trans (height_bound_from_approximation_measure_minkowski_constructions A.mass approximation_step_frobenius_approximation_convergence), fun hν => ?_⟩
  have ub := select_local_pick_structure a b c (construct_4x4_matrix_data ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc frobenius_composition h_q_pow_le_rho h_psi_prop_4 fin rfl (first_column_of_matrix ha hac _ _ int) hν
  rw [show (construct_4x4_matrix_data ha hac _ _ int).total_rank_sum = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (shift_by_neg_mean.trans (height_inequality_four_elements ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (norm_nonneg_normed_cone_structure_2 y.shift_by_neg_mean))
  refine ub.trans ?_
  change _ * normed_smul_metric_space.norm_from_origin y.shift_by_neg_mean * _ + _ + (d.deficiency_minus_weighted_log ν z₀ + d.deficiency_minus_weighted_log ν z₁ + d.deficiency_minus_weighted_log ν gamma_in_level3_implies) - _ + _ ≤ _
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions
