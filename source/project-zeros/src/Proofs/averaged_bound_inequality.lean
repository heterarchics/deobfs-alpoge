module

public import Proofs.shear_matrix_equidistribution
import Proofs.projection_orth_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.averaged_evaluation_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem averaged_bound_inequality {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds ν pt) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) (z : Fin k → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ)
    (y : w.A.M.F) (hy : y.step_mean = 0) :
    ((k : ℝ) * t)⁻¹ * ∑ v, inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) y ≤ inner_product_form ((matrix_word_data.to_multilinear_map hν pt t R z).Y X) y := by
  classical
  set D := matrix_word_data.construct_approximating_family hν t R z X with hD
  let nd : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ)
  have h_nd_injective : Function.Injective nd := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  let N : Finset (OnePoint ℚ) := Finset.univ.image nd
  let off_diagonal_block : OnePoint ℚ → w.A.M.F := fun u => if h : ∃ v, nd v = u then D.z h.choose else 0
  have z_decomposition : ∀ v, D.z v = off_diagonal_block (nd v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [off_diagonal_block, h, dite_true]
    rw [h_nd_injective h.choose_spec]
  have hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd := by
    intro u
    simp [N]
  have h_linear_map_2 : ∀ v, D.integral_step_def v (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := by
    intro v
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, D, matrix_word_data.construct_approximating_family, additive_combinatorics_sieve.build_diophantine_approx_data, matrix_word_data.matrix_from_fin3, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, nd]
  let Λ := matrix_step_filtration_foundations.chain_threshold_structure.stab_one ℚ
  have hHN := D.neg_at_zero Λ N off_diagonal_block nd hN h_linear_map_2 z_decomposition
  have h1 := hHN.le (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.c_of_sub_eval Λ y) (by
    unfold matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.martingale_integrable
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_norm_zero]
    simp)
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.energy_of_embedded] at h1
  have hoff : D.twisted_all_steps_in_complement (int_pair_to_rat_pair pt) := by
    refine additive_combinatorics_sieve.coprime_pair_in_kernel _ _ (Int.isCoprime_iff_gcd_eq_one.2 existence_special_eigenvector.1) (fun v => ?_) _ R _
    have := existence_special_eigenvector.2 v
    simp only [matrix_word_data.matrix_from_fin3]
    simp
    intro h
    apply this
    linarith
  obtain ⟨s, c, hc, hs⟩ := matrix_step_filtration_foundations.exists_zero_coordinate hoff.1
  have h2 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.c_of_sub_eval Λ y) (D.mk_step_function_data.martingale_from_chain Λ 0) s
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_projection_identity, matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula, matrix_step_filtration_foundations.chain_threshold_structure.down_zero_is_id] at h2
  have h3 : D.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s) = D.mk_step_function_data.support_pair (int_pair_to_rat_pair pt) := by
    rw [additive_combinatorics_sieve.proportional_vectors_same_value D (matrix_step_filtration_foundations.one_point_coord_nonzero s) hoff (by rw [hs]; simp; ring), matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid D hoff]
  have hsum : ∑ u ∈ N, inner_product_form (off_diagonal_block u) y = ∑ v, inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) y := by
    rw [Finset.sum_image (fun a _ b _ h => h_nd_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← z_decomposition]
    rfl
  have hyc : y.is_rat_of = y := by
    unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
    rw [hy, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  have h_val_ideal : inner_product_form (D.mk_step_function_data.support_pair (int_pair_to_rat_pair pt)).is_rat_of y = inner_product_form (D.mk_step_function_data.support_pair (int_pair_to_rat_pair pt)) y := by
    have e := step_function_structure_entropy_decomposition_determinant.proj_mul_sub (L := w.A.M.Sub Unit) (by exact w.A.mass) (D.mk_step_function_data.support_pair (int_pair_to_rat_pair pt)) y
    rw [hyc, hy, mul_zero, sub_zero] at e
    exact e
  have key : ∑ v, inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) y ≤ inner_product_form (D.mk_step_function_data.support_pair (int_pair_to_rat_pair pt)).is_rat_of y := by
    rw [h_val_ideal, inner_symm_normed_cone_structure, ← h3, ← hsum]
    exact h1.trans h2
  show ((k : ℝ) * t)⁻¹ * _ ≤ inner_product_form (((k : ℝ≥0) * t)⁻¹ • (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of) y
  rw [inner_smul_left_nnreal]
  push_cast
  exact mul_le_mul_of_nonneg_left key (by positivity)

end spectral_character_approximation.Filter.averaged_evaluation_bound
