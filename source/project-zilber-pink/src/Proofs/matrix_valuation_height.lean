module
public import Proofs.diagram_dual_map_bounds
public import Proofs.empty_module_14
import Proofs.step_function_transforms
import Proofs.step_projection_volume
import Proofs.pi_map_submodule_rank
import Proofs.projection_orth_decomp

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {M : finite_strict_complete_distance.{0} ℚ} {a c : ℕ}

def four_R_le_A1R (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  reduced_matrix_construction v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

private theorem valuation_bound_by_rho (hM : M.lift_sum_formula = 1) {z : M.F} {ρ : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z ρ) : normed_smul_metric_space.p_adic_norm_formula z ≤ ρ :=
  have m := bounded_at_one_iff.2 h
  (sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 z) ρ.cast_nonneg).1 <|
    (step_function_structure_entropy_decomposition_determinant.step_bounded_by_radius m.2.1 m.2.2).trans (mul_le_of_le_one_right (sq_nonneg _) hM.le)

theorem explicit_matrix_computation (z : Fin 4 → M.F) (ρ h) : (fun v => (four_R_le_A1R ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> rfl

theorem eval_at_one_minus_one (z : Fin 4 → M.F) (ρ h) : (four_R_le_A1R ha hac z ρ h).bounded_prime_predicate (1, -1) := by
  have hc : (0 : ℚ) < c + a := by positivity
  refine ⟨by simp, fun v => ?_⟩
  fin_cases v <;> (simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, four_R_le_A1R]; try linarith)

theorem height_bound_with_mass (hM : M.lift_sum_formula = 1) {z₀ z₁ gamma_in_level3_implies y : M.F} (ρ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies, y] v) (ρ v)) :
    normed_smul_metric_space.p_adic_norm_formula ((four_R_le_A1R ha hac _ ρ h).box_sum_over_finite_set (1, -1)) ≤
      normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation hM (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] (0, 1)) + normed_smul_metric_space.p_adic_norm_formula y := by
  have h0 : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2.mono (Nat.zero_le _)]
  set E := four_R_le_A1R ha hac _ ρ h
  set E₀ := four_R_le_A1R ha hac _ ρ h0
  have hp : ((1 : ℚ), (-1 : ℚ)) ≠ 0 := by simp
  have minimizer_stability : dist (E.prime_power_vanishing.box_sum_over_finite_set (1, -1)) (E₀.prime_power_vanishing.box_sum_over_finite_set (1, -1)) ≤ normed_smul_metric_space.p_adic_norm_formula y := by
    refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances E E₀ rfl (1, -1) hp).trans_eq ?_
    simp [Fin.sum_univ_four, E, E₀, four_R_le_A1R, normed_smul_metric_space.p_adic_norm_formula]
  obtain ⟨D, hg, hz, -⟩ := diagram_data_existence (injective_of_embedding (K := ℚ)) (z := ![z₀, z₁, gamma_in_level3_implies])
    (ρ := fun v => ρ (Fin.castSucc v)) fun v => by
      fin_cases v
      exacts [h 0, h 1, h 2]
  have drop : E₀.prime_power_vanishing.box_sum_over_finite_set (1, -1) = D.prime_power_vanishing.box_sum_over_finite_set (1, -1) := by
    have := matrix_step_filtration_foundations.shift_under_embedding D E₀ Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] using this
    · rw [hg]
      fin_cases v
      exacts [⟨1, by ext i; fin_cases i <;> simp [E₀, four_R_le_A1R, matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, projective_three_points]⟩,
        ⟨-1, by ext i; fin_cases i <;> simp [E₀, four_R_le_A1R, matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, projective_three_points]⟩,
        ⟨1, by ext i; fin_cases i <;> simp [E₀, four_R_le_A1R, matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, projective_three_points]⟩]
    · rw [hz]
      fin_cases v <;> simp [E₀, four_R_le_A1R, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    · fin_cases w
      exacts [(hw ⟨0, rfl⟩).elim, (hw ⟨1, rfl⟩).elim, (hw ⟨2, rfl⟩).elim, rfl]
  have integrable_mollified_shifted_derivative : ∀ v, ∃ r, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies] v) r := fun v => ⟨_, hz ▸ D.int v⟩
  have coeff_matrix_eigenvector_relation : ∀ {s : ℚ × ℚ}, s ≠ 0 → mackey_point_evaluation hM (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] s = D.prime_power_vanishing.box_sum_over_finite_set s := fun hs => by
    rw [← hz]
    exact eq_dual_map hM D (projective_three_points ℚ) (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
  have joint_condition_transfer := diagram_eval_norm_independent hM injective_of_embedding integrable_mollified_shifted_derivative hp (s' := (0, 1)) (by simp)
  rw [coeff_matrix_eigenvector_relation hp] at joint_condition_transfer
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ (eval_at_one_minus_one ha hac _ ρ h), ← joint_condition_transfer, ← drop]
  linarith [dist_triangle (E.prime_power_vanishing.box_sum_over_finite_set (1, -1)) (E₀.prime_power_vanishing.box_sum_over_finite_set (1, -1)) 0,
    show normed_smul_metric_space.p_adic_norm_formula (E.prime_power_vanishing.box_sum_over_finite_set (1, -1)) = dist (E.prime_power_vanishing.box_sum_over_finite_set (1, -1)) 0 from rfl,
    show normed_smul_metric_space.p_adic_norm_formula (E₀.prime_power_vanishing.box_sum_over_finite_set (1, -1)) = dist (E₀.prime_power_vanishing.box_sum_over_finite_set (1, -1)) 0 from rfl]

theorem integrality_of_component (z : Fin 4 → M.F) (ρ h) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((four_R_le_A1R ha hac z ρ h).box_sum_over_finite_set (1, -1)) (∑ v, ρ v) := by
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ (eval_at_one_minus_one ha hac z ρ h)]
  exact matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity _ (by simp)

theorem main_inequality_with_coprime {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} (select_local_pick_structure : d.descent_inequality C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ gamma_in_level3_implies y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_q_pow_le_rho : 1 ≤ ρ₀) (h_psi_prop_4 : 1 ≤ ρ₁)
    (fin : ∀ v, A.finite_step_range_condition (![z₀, z₁, gamma_in_level3_implies, y] v)) (int : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![z₀, z₁, gamma_in_level3_implies, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) : ∃ h' : A.M.F, A.finite_step_range_condition h' ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations h' (3 * ρ₀ + ρ₁) ∧
      normed_smul_metric_space.p_adic_norm_formula h'.is_rat_of ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.corrected_integral_def ν y + A.power_param a y z₀ + A.power_param b y z₁ + A.power_param c y gamma_in_level3_implies + d.cross_entropy_sum y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (normed_smul_metric_space.p_adic_norm_formula y.is_rat_of * (normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation A.mass (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] (0, 1)) + normed_smul_metric_space.p_adic_norm_formula y) +
          9 * ρ₁ ^ 2) + (d.corrected_integral_def ν z₀ + d.corrected_integral_def ν z₁ + d.corrected_integral_def ν gamma_in_level3_implies) - d.corrected_integral_def ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hsum, hcop⟩ := h
  have hac : a < c := by omega
  set E := four_R_le_A1R ha hac _ _ int
  set h' := E.box_sum_over_finite_set (1, -1)
  have h_matrix_eq : E.is_real_vector = 3 * ρ₀ + ρ₁ := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, E, four_R_le_A1R, Fin.sum_univ_four]
    ring
  have scaled_ker_projection : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations h' (3 * ρ₀ + ρ₁) := by
    have := integrality_of_component ha hac _ _ int
    simp only [Fin.sum_univ_four] at this
    convert this using 1
    simp
    ring
  have h_norm_triangle : normed_smul_metric_space.p_adic_norm_formula h' ≤ normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation A.mass (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] (0, 1)) + normed_smul_metric_space.p_adic_norm_formula y :=
    height_bound_with_mass ha hac A.mass _ int
  have ideal_inequality_between_valuations : normed_smul_metric_space.p_adic_norm_formula h'.is_rat_of ≤ normed_smul_metric_space.p_adic_norm_formula h' := step_function_structure_entropy_decomposition_determinant.le_R (L := A.M.Sub Unit) A.mass _
  refine ⟨h', matroid_structure_entropy_decomposition_determinant_3.field_element_property E fin _, scaled_ker_projection, ideal_inequality_between_valuations.trans (valuation_bound_by_rho A.mass scaled_ker_projection), fun hν => ?_⟩
  have key : -d.corrected_integral_def ν y + A.power_param a y z₀ + A.power_param b y z₁ + A.power_param c y gamma_in_level3_implies + d.cross_entropy_sum y z₀ ρ₁ ρ₀ (c / a) ≤
      Real.log c * normed_smul_metric_space.p_adic_norm_formula y.is_rat_of * normed_smul_metric_space.p_adic_norm_formula h'.is_rat_of + 9 * ρ₁ ^ 2 * Real.log c +
        (d.corrected_integral_def ν z₀ + d.corrected_integral_def ν z₁ + d.corrected_integral_def ν gamma_in_level3_implies) - d.corrected_integral_def ν h' + C * E.is_real_vector ^ 3 * Real.log (2 * E.is_real_vector) :=
    select_local_pick_structure a b c E ρ₀ ρ₁ ν ha hab hsum hcop h_q_pow_le_rho h_psi_prop_4 fin rfl (explicit_matrix_computation ha hac _ _ _) hν
  rw [h_matrix_eq] at key
  have grow_function : Real.log c * normed_smul_metric_space.p_adic_norm_formula y.is_rat_of * normed_smul_metric_space.p_adic_norm_formula h'.is_rat_of ≤
      Real.log c *
        (normed_smul_metric_space.p_adic_norm_formula y.is_rat_of * (normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation A.mass (projective_three_points ℚ) ![z₀, z₁, gamma_in_level3_implies] (0, 1)) + normed_smul_metric_space.p_adic_norm_formula y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ideal_inequality_between_valuations.trans h_norm_triangle) (norm_nonneg_normed_cone_structure_3 _))
      (Real.log_natCast_nonneg c)
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions
