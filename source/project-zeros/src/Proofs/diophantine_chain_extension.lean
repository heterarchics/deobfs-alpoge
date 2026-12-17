module
public import Proofs.energy_bound_induction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem extend_fin_fun {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (g' : Matrix (Fin 2) (Fin 2) ℚ) (hg' : g'.det ≠ 0)
    (hap : ∀ u, D.g u 0 0 * g' 0 1 ≠ D.g u 0 1 * g' 0 0) (y : A.M.F) (R : ℕ) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    ∃ D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧ (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧
      (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧ D'.g (Fin.last k) = g' ∧ D'.z (Fin.last k) = y ∧
      D'.R (Fin.last k) = R := by
  have det_bound_divisibility : ∀ v : Fin (k + 1), (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v).det ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simpa using hg'
    | cast u => simpa using D.det u
  have a_lt_p : Pairwise fun v w : Fin (k + 1) =>
      Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 0 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 1 ≠
        Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 1 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 0 := by
    intro v w hvw
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => exact absurd rfl hvw
      | cast u =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro h
        exact hap u (by linear_combination -h)
    | cast u =>
      induction w using Fin.lastCases with
      | last => simpa using hap u
      | cast u' =>
        simp only [Fin.snoc_castSucc]
        exact D.reduced_matrix_construction fun h => hvw (by rw [h])
  refine ⟨⟨Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g', det_bound_divisibility, a_lt_p, Fin.snoc (α := fun _ => A.M.F) D.z y,
    Fin.snoc (α := fun _ => ℕ) D.R R, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simpa using hy
    | cast u => simpa using D.int u
  all_goals first | (intro u; simp) | simp

theorem exists_basis_for_finite_type_map {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) : ∃ B : partition_block, B.Is Z := by
  have hloc : Loc (fun _ : product_finite_type => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep Z (fun _ : product_finite_type => ()) := by
    refine ⟨one_point_weighted_sum_probabilistic_independence_bounds.1, hloc, fun c z => ?_⟩
    simp [probability_x]
  obtain ⟨B, hB, -⟩ := one_point_weighted_sum_probabilistic_independence_bounds.indep_implies_exists_basis hind
  exact ⟨B, hB⟩

end spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6
