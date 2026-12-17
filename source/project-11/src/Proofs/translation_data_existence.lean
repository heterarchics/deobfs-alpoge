import Proofs.siegel_lattice_approximation
import Proofs.shear_matrix_discriminant
import Proofs.divisor_sum_height_ineq
import Proofs.entropy_swap_bounds
import Proofs.renaming_approximate_coupling

noncomputable section

namespace multivariate_polynomial_homogeneous.density_approximation_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space multivariate_polynomial_homogeneous.lattice_approximation

variable {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ]

structure translation_data_structure (Z : σ → integer_field_index) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → exists_renaming_subgroup
  translation_trivial : ∀ v, N v = 0 → translation v = 1
  cur_D_applied_to_toF : ∀ v, disagreement_probability_le (apply_function_to_family (translation v) Z) (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (N v)) π'
  construct_matrix_family_sieve_approximation_bounds_2 : adelic_structure.bounded_matrix_family A k
  degree_shifted_map_2 : ∀ v, construct_matrix_family_sieve_approximation_bounds_2.degree_shifted_map v = shear_update_and_product_bounds.pair_index_to_nat (N v)
  translation_eq : ∀ v, construct_matrix_family_sieve_approximation_bounds_2.z v = translation v • y
  r_formula_explicit_invariants : ∀ v, construct_matrix_family_sieve_approximation_bounds_2.R v = ρ
  H_eq_via_subtype : construct_matrix_family_sieve_approximation_bounds_2.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace translation_data_structure

variable {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : translation_data_structure Z α γ y ρ k N H π')

def extract_z_component (s : ℤ × ℤ) : A.M.F := F.construct_matrix_family_sieve_approximation_bounds_2.support_pair (int_pair_to_rat_pair s)

def valid_params_structure (_F : translation_data_structure Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def height_bound_expression_translation_point_helpers (_F : translation_data_structure Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) :
    ℝ :=
  k * d.D y + S.degree_bound_formula_smooth_frame_approximation_height_bounds * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end translation_data_structure

omit [Fintype σ] in
private lemma base_case_zero_offset (Z : σ → integer_field_index) (α γ : σ) : linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [linear_combination_update_multivariate_polynomial_homogeneous]
  · simp [linear_combination_update_multivariate_polynomial_homogeneous, Function.update_of_ne h]

def existence_of_translation_data : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.finite_step_range_condition y →
        matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ →
    Nonempty (translation_data_structure Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem main_result_existence_of_translation_data : existence_of_translation_data := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : exists_renaming_subgroup, (N v = 0 → g = 1) ∧
      disagreement_probability_le (apply_function_to_family g Z) (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := prove_additive_coupling_composition Z _ z π _ hC
        (entropy_swap_bound_proved Z z π hC α γ hαγ (N v))
    have norm_times_unit : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : disagreement_probability_le (apply_function_to_family g Z) (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right norm_times_unit (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, base_case_zero_offset]
      change probability_x (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [probability_x] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : adelic_structure.bounded_matrix_family A k :=
    { g := fun v => matrix_map_int_to_ring ℚ (shear_update_and_product_bounds.pair_index_to_nat (N v))
      det := fun v => by simp [matrix_map_int_to_ring, Matrix.det_fin_two]
      reduced_matrix_construction := fun v w hvw e => hvw (hinj (by simpa [matrix_map_int_to_ring] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => asymptotic_bounds_and_scaling.group_action_preserves_predicate (A := A.toadmissible_structure_entropy_decomposition_determinant) hint (g v)
      degree_shifted_map := fun v => shear_update_and_product_bounds.pair_index_to_nat (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.map_scalar_mult (g v)
      H := H
      bound := fun v => by
        unfold matrix_max_abs_entry
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [shear_update_and_product_bounds.pair_index_to_nat] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def key_property_statement : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π') (s : ℤ × ℤ), F.valid_params_structure s →
        F.construct_matrix_family_sieve_approximation_bounds_2.twisted_all_steps_in_complement (int_pair_to_rat_pair s)

theorem key_property_holds : key_property_statement := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [int_pair_to_rat_pair] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.construct_matrix_family_sieve_approximation_bounds_2.g v = matrix_map_int_to_ring ℚ (shear_update_and_product_bounds.pair_index_to_nat (N v)) := by
    rw [F.construct_matrix_family_sieve_approximation_bounds_2.cast v, F.degree_shifted_map_2 v]
  change F.construct_matrix_family_sieve_approximation_bounds_2.linear_2 v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [shear_update_and_product_bounds.shear_matrix_action F.construct_matrix_family_sieve_approximation_bounds_2.tomatrix_step_function_data_structure hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end multivariate_polynomial_homogeneous.density_approximation_sieve
