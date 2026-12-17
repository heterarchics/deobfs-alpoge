module

public import Proofs.triple_index_construction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {A : adelic_structure}
abbrev mass_construction (A : adelic_structure) (y : Fin 3 → A.M.F) : A.M.F := mackey_point_evaluation A.mass (projective_three_points ℚ) y (0, 1)
abbrev reduction_mod_p_construction (A : adelic_structure) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (projective_three_points _) w (0 : AlgebraicClosure (ZMod P))
def error_bound_expression_measure_minkowski_constructions (d : entropy_structure A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

theorem mass_approximation_theorem {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.finite_step_range_condition (y v))
    (hρ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) ρ) :
    A.finite_step_range_condition (mass_construction A y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (mass_construction A y) (3 * ρ) ∧ d.D (mass_construction A y) ≤ error_bound_expression_measure_minkowski_constructions d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ error_bound_expression_measure_minkowski_constructions d C y ρ) ∧
      ∀ P, dist (A.res_functorial_map P (mass_construction A y)) (reduction_mod_p_construction A P fun v => A.res_functorial_map P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := diagram_data_existence (M := A.M) injective_of_embedding (ρ := fun _ => ρ) hρ
  let E : adelic_structure.bounded_matrix_family A 3 := ⟨D, three_by_three_integer_matrices, fun v => (hg v).trans (norm_of_construction_eq_companion ℚ v), det_eq_one_measure_minkowski_constructions_2, hf, 1, lift_matrix_height_bound⟩
  have total_rank_sum : D.total_rank_sum = 3 * ρ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hR]
  have e : mass_construction A D.z = (D.h A.mass).ef (int_pair_to_rat_pair (0, 1)) := by
    rw [show int_pair_to_rat_pair (0, 1) = (0, 1) by simp [int_pair_to_rat_pair]]
    exact zeta_function_identity _ D hg (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ)
  have eβ : d.local_height_error_bound C E (0, 1) = error_bound_expression_measure_minkowski_constructions d C D.z ρ := by
    simp [entropy_structure.local_height_error_bound, error_bound_expression_measure_minkowski_constructions, E, total_rank_sum, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [mass_construction, zeta_function_identity _ D hg (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ), ← total_rank_sum]
    exact D.stepped_point_is_nonzero (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := diagram_data_existence (M := (A.res P).M) injective_of_embedding (ρ := fun _ => ρ)
      fun v => adelic_structure.preserved_under_submodule_elimination_and_entropy_2 P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (norm_of_construction_eq_companion _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (reduction_mod_p_construction A P fun v => A.res_functorial_map P (D.z v)) =
        (D'.h (A.res P).mass).ef (((0 : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P)) := by
      rw [Int.cast_zero, Int.cast_one, ← zeta_function_identity _ D' hg' (pair_zero_one_ne_zero_measure_minkowski_constructions_2 _), hz']
      exact eq_measure_minkowski_constructions_2 (A.res P).mass P injective_of_embedding (fun v => ⟨ρ, adelic_structure.preserved_under_submodule_elimination_and_entropy_2 P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.total_rank_sum : ℝ) * _ = _
    rw [total_rank_sum]
    push_cast
    ring

theorem distributes_over_componentwise_op {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) ρ) (hf : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (f v) ρ)
    {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hI' : Disjoint I I')
    (weight_value_nonzero_at : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure A.F I) Unit ((y v).step a))
    (wf : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure A.F I') Unit ((f v).step a)) :
    mass_construction A (fun v => y v ⊞₂ f v) = mass_construction A y ⊞₂ mass_construction A f := by
  obtain ⟨D'', h_in_radical, h_trace_eq_2, -⟩ := diagram_data_existence (M := A.M) injective_of_embedding fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := diagram_data_existence (M := A.M) injective_of_embedding (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := diagram_data_existence (M := A.M) injective_of_embedding (ρ := fun _ => ρ) hf
  rw [← h_trace_eq_2, mass_construction, mass_construction, mass_construction, zeta_function_identity _ D hg (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ), zeta_function_identity _ D' hg' (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ),
    zeta_function_identity _ D'' h_in_radical (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ)]
  exact A.height_additive_under_join D D' D'' I I' hI' weight_value_nonzero_at wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (h_in_radical v).trans (hg v).symm⟩ (congrFun h_trace_eq_2) _ (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ)

theorem sum_le_measure_minkowski_constructions {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (f v) ρ) (u : A.M.F) :
    ∑ v, normed_smul_metric_space.inner_product_form (f v) u ≤ normed_smul_metric_space.inner_product_form (mass_construction A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := diagram_data_existence (M := A.M) injective_of_embedding (ρ := fun _ => ρ) hf
  rw [mass_construction, zeta_function_identity _ D hg (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ)]
  exact matrix_step_filtration_foundations.rank_by_counting_less D _ (pair_zero_one_ne_zero_measure_minkowski_constructions_2 ℚ) u

end entropy_decomposition_determinant.measure_minkowski_constructions
