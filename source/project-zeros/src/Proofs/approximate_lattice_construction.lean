module

public import Proofs.approximation_rounding_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.lattice_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations spectral_character_approximation.global_zeta_properties

theorem approximate_lattice_construction (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (R : ℕ) (hR : ∀ u, D.R u = R)
    (X : Fin m → w.A.M.F) (t : Fin m → ℝ≥0) (ht : ∀ u, 1 ≤ t u) (ρ B o : Fin m → ℝ)
    (hX : ∀ u, w.approximation_sequence (X u) (ρ u) (B u) (o u)) (sieve_card_bound : ∀ u, t u * (ρ u + o u) + 4 ≤ R)
    (hz : ∀ u, D.z u = matrix_step_filtration_foundations.trunc_id_of_bounded R (t u • X u)) :
    ∃ D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m, D'.g = D.g ∧ D'.R = D.R ∧ (∀ u, w.A.finite_step_range_condition (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ t u * B u) ∧ (∀ u, dist (D'.z u) (t u • X u) ≤ t u * o u + 4) ∧
      ∀ p : ℚ × ℚ, p ≠ 0 → dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) ≤ ∑ u, (3 * (t u * o u) + 10) := by
  have hs := fun u => approximation_bounds_3.approximation_existence_with_bounds (hX u) (ht u) (sieve_card_bound u)
  choose z hzI h_factorization_2 h_fixed_point_3 h_extra_34 hzi using hs
  have hint : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z u) (D.R u) := fun u => by rw [hR u]; exact hzI u
  let D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m := ⟨D.g, D.det, D.reduced_matrix_construction, z, D.R, hint⟩
  have hg : D.g = D'.g := rfl
  refine ⟨D', rfl, rfl, h_factorization_2, h_fixed_point_3, h_extra_34, ?_⟩
  intro p hp
  refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' hg p hp).trans (Finset.sum_le_sum fun u _ => ?_)
  show dist (D.z u) (z u) ≤ _
  rw [hz u, dist_comm]
  exact hzi u

end spectral_character_approximation.global_zeta_properties.lattice_construction
