module
public import Proofs.triple_index_evaluation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3}
abbrev mass_construction (A : matroid_structure_entropy_decomposition_determinant_3) (y : Fin 3 → A.M.F) : A.M.F := mackey_point_evaluation A.mass (projective_three_points ℚ) y (0, 1)
abbrev reduction_mod_p_construction (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (projective_three_points _) w (0 : AlgebraicClosure (ZMod P))
def error_bound_expression_measure_minkowski_constructions (d : entropy_structure A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

private theorem diagonal_existence_with_constraints {y : Fin 3 → A.M.F} {ρ : ℕ} (hρ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) ρ) :
    ∃ D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 3, (∀ v, D.g v = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (projective_three_points ℚ v)) ∧ D.z = y ∧ D.R = (fun _ => ρ) ∧
      mass_construction A y = (D.h A.mass).box_sum_over_finite_set (0, 1) := by
  obtain ⟨D, hg, hz, hR⟩ := diagram_data_existence (M := A.M) (injective_of_embedding (K := ℚ)) (ρ := fun _ => ρ) hρ
  exact ⟨D, hg, hz, hR, hz ▸ height_eq_divisor_height A.mass D hg (pair_zero_one_ne_zero_measure_minkowski_constructions_3 ℚ)⟩

theorem diagonal_approximation_error_bound {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.finite_step_range_condition (y v))
    (hρ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) ρ) :
    A.finite_step_range_condition (mass_construction A y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (mass_construction A y) (3 * ρ) ∧ d.D (mass_construction A y) ≤ error_bound_expression_measure_minkowski_constructions d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ error_bound_expression_measure_minkowski_constructions d C y ρ) ∧
      ∀ P, dist (A.field_map P (mass_construction A y)) (reduction_mod_p_construction A P fun v => A.field_map P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, hz, hR, fib⟩ := diagonal_existence_with_constraints hρ
  obtain ⟨E, rfl, h_cond, hH⟩ : ∃ E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A 3, E.tomatrix_step_function_data_structure = D ∧ E.parameterized_level_map = three_by_three_integer_matrices ∧ E.H = 1 :=
    ⟨⟨D, three_by_three_integer_matrices, fun v => (hg v).trans (embed_fin3_to_matrix_eq ℚ v), det_eq_one_measure_minkowski_constructions_3, hz ▸ hf, 1,
      fun v => by simpa using lift_matrix_height_bound v⟩, rfl, rfl, rfl⟩
  have is_real_vector : E.is_real_vector = 3 * ρ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hR]
  have bound : d.local_height_error_bound C E (0, 1) = error_bound_expression_measure_minkowski_constructions d C y ρ := by
    simp only [entropy_structure.local_height_error_bound, error_bound_expression_measure_minkowski_constructions, ht, is_real_vector, hH, hz]
    norm_num
  obtain ⟨fin, hD, err, h_coprime_4, errs, red⟩ := hA.node E (0, 1) isCoprime_one_right
  refine ⟨fib ▸ fin, ?_, fib ▸ bound ▸ hD, err, h_coprime_4, fun s => bound ▸ errs s, fun P => ?_⟩
  · rw [fib, ← is_real_vector]
    exact E.bound_at_infinity (by simp)
  obtain ⟨E', hg', hz', hR'⟩ := diagram_data_existence (K := AlgebraicClosure (ZMod P)) (M := (A.res P).M)
    (injective_of_embedding) (ρ := fun _ => ρ) fun v => matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P (hρ v)
  have isRed : E.matrix_family_local_compat P E' :=
    ⟨fun v => by rw [hg', h_cond, embed_fin3_to_matrix_eq], fun v => by rw [hz', hz], hR'.trans hR.symm⟩
  have eval_mod_p_with_shift : reduction_mod_p_construction A P (fun v => A.field_map P (y v)) = (E'.h (A.res P).mass).box_sum_over_finite_set (0, 1) := by
    rw [reduction_mod_p_construction, eq_measure_minkowski_constructions_3 (A.res P).mass P injective_of_embedding (fun v => ⟨ρ, matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P (hρ v)⟩),
      ← hz']
    exact height_eq_divisor_height (A.res P).mass E' hg' (matrix_step_filtration_foundations.one_point_coord_nonzero _) |>.trans (by simp [matrix_step_filtration_foundations.scaled_y0])
  have := red P E' isRed
  simp only [is_real_vector, imag_det_def, Int.cast_zero, Int.cast_one] at this
  rw [fib, eval_mod_p_with_shift]
  exact this.trans_eq (by push_cast; ring)

theorem diagonal_additivity_disjoint {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) ρ) (hf : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (f v) ρ)
    {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hI' : Disjoint I I')
    (rotated_exponential : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure A.F I) Unit ((y v).step a))
    (wf : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure A.F I') Unit ((f v).step a)) :
    mass_construction A (fun v => y v ⊞₂ f v) = mass_construction A y ⊞₂ mass_construction A f := by
  obtain ⟨E, hg, hz, -, e⟩ := diagonal_existence_with_constraints hy
  obtain ⟨E', hg', hz', -, e'⟩ := diagonal_existence_with_constraints hf
  obtain ⟨E'', h_in_radical, h_trace_eq_3, -, e''⟩ := diagonal_existence_with_constraints fun v => (hy v).box (hf v)
  rw [e, e', e'']
  exact A.height_additivity_on_disjoint_supports E E' E'' I I' hI' (hz ▸ rotated_exponential) (hz' ▸ wf)
    ⟨funext fun v => (hg' v).trans (hg v).symm, funext fun v => (h_in_radical v).trans (hg v).symm⟩
    (fun v => by rw [hz, hz', h_trace_eq_3]) _ (pair_zero_one_ne_zero_measure_minkowski_constructions_3 ℚ)

theorem sum_pairing_le_sum_of_three {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (f v) ρ) (u : A.M.F) :
    ∑ v, normed_smul_metric_space.fin_sum_inclusion (f v) u ≤ normed_smul_metric_space.fin_sum_inclusion (mass_construction A f) u := by
  obtain ⟨D, -, hz, -, e⟩ := diagonal_existence_with_constraints hf
  rw [e, ← hz]
  exact matrix_step_filtration_foundations.to_nat_primrec D _ (pair_zero_one_ne_zero_measure_minkowski_constructions_3 ℚ) u

end entropy_decomposition_determinant.measure_minkowski_constructions
