import Proofs.implication_chain_framework

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.polynomial_function_family.theta_structure_torus_fourier_theta_series
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m bounded_height_framework.E.implication_chain_framework

theorem solution_element_property_solution_existence_and_fibration : solution_element_property_implication_chain_framework := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [imag_det_def] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = matrix_map_int_to_ring ℚ (shear_update_and_product_bounds.negated_fin_embedding (N v)) := by rw [F.E.cast v, F.parameterized_level_map v]
  have hl := shear_update_and_product_bounds.determinant_expansion_single_entry F.E.tomatrix_step_function_data_structure hg s.1 s.2
  change F.E.tomatrix_step_function_data_structure.linear_combination_of_evaluations v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem theorem_implication_d_solution_existence_and_fibration : theorem_implication_d_implication_chain_framework := fun _ _ _ => solution_element_property_solution_existence_and_fibration

theorem Z_update_trivial {σ : Type} [DecidableEq σ] (Z : σ → integer_valued_function) (α γ : σ) : unit_from_truncation Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [unit_from_truncation]
  · simp [unit_from_truncation, Function.update_of_ne h]

theorem nonempty_solution_with_pi_bound_solution_existence_and_fibration (hV : all_axioms_conjunction_approximation_framework) : nonempty_solution_with_pi_bound_implication_chain_framework := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_approx_monotone, h_destructure, h_poly_comb_prop⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (unit_from_truncation Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := h_destructure Z z π hC α γ hαγ (N v)
    have norm_times_unit : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have exp_nilpotent_intertiner := Real.exp_pos (z γ - z α)
    have h2 := h_approx_monotone _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right norm_times_unit exp_nilpotent_intertiner.le])
    obtain ⟨g, hg⟩ := h_poly_comb_prop Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose g_at_base hg0 using key
  let g : Fin k → exists_renaming_subgroup := fun v => if N v = 0 then 1 else g_at_base v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k :=
    { g := fun v => matrix_map_int_to_ring ℚ (shear_update_and_product_bounds.negated_fin_embedding (N v))
      det := fun v => by simp [matrix_map_int_to_ring, Matrix.det_fin_two]
      reduced_matrix_construction := fun v w hvw e => hvw (hinj (by
        simp [matrix_map_int_to_ring] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => asymptotic_bounds_and_scaling.group_action_preserves_bounded (A := A.toadmissible_structure_entropy_decomposition_determinant) hint (g v)
      parameterized_level_map := fun v => shear_update_and_product_bounds.negated_fin_embedding (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.map_submodule_by_linear (g v)
      H := H
      bound := fun v => by
        unfold matrix_max_abs_entry
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [shear_update_and_product_bounds.negated_fin_embedding, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [probability_x]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, Z_update_trivial]
    change probability_x (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [probability_x] using h0
  · have e : g v = g_at_base v := if_neg h
    rw [e]
    exact hg0 v

theorem theorem_implication_c_solution_existence_and_fibration : theorem_implication_c_implication_chain_framework := fun hV _ _ => nonempty_solution_with_pi_bound_solution_existence_and_fibration hV

end bounded_height_framework.E.implication_chain_framework.polynomial_function_family.theta_structure_torus_fourier_theta_series
