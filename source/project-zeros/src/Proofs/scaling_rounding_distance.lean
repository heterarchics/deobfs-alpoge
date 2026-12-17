module

public import Proofs.approximation_transfer_2
import Proofs.sl2_approximation
import Proofs.step_projection_volume
import Proofs.projection_orth_decomp
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.normed_cone_structure
import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.scaled_lattice_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem truncation_idempotent_on_truncated {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (A : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ height_of_finite_family_nonneg, neg_mul, div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) height_of_finite_family_nonneg

theorem scaled_rounding_distance_bound {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_matrix_eq : R ≤ R') {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u y ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • y)) ≤ 2 * (t * o) + 2 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have inverse_complexity_factor : dist ((t • y).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • y).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h_dist_truncate : dist ((t • y).is_rat_trunc (R' : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • y)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • y).is_rat_trunc (R' : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [truncation_idempotent_on_truncated ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • y).is_rat_trunc (R' : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R' : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [truncation_idempotent_on_truncated ht h_matrix_eq hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have cc : dist ((t • y).is_rat_trunc (R : ℝ≥0)) ((t • y).is_rat_trunc (R' : ℝ≥0)) ≤ 2 * (t * o) := by
    have := dist_triangle ((t • y).is_rat_trunc (R : ℝ≥0)) (t • u) ((t • y).is_rat_trunc (R' : ℝ≥0))
    rw [dist_comm (t • u)] at this
    linarith
  have h4 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ((t • y).is_rat_trunc (R : ℝ≥0)) ((t • y).is_rat_trunc (R' : ℝ≥0))
    (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • y))
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ((t • y).is_rat_trunc (R : ℝ≥0))]

theorem lattice_point_map_distance {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_matrix_eq : R ≤ R')
    (z : Fin k → approximation_data_field_sieve_construction w Γ) {o : ℝ} (hz : ∀ v, approximable_by_ball (z v) (R / t) o) :
    corner_distance_structure (to_multilinear_map hν pt t R z) (to_multilinear_map hν pt t R' z) (4 * o + 4 / t) := by
  classical
  intro X hX
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have theorem_implies : (0 : ℝ) < k * t := mul_pos transition_matrix_existence height_of_finite_family_nonneg
  have hu0 : ∀ v, ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u (R / t) ∧ dist u ((z v).Y X) ≤ o := fun v => hz v X hX
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have almost_every : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (z v).Y X)) ≤
      2 * (t * o) + 2 := fun v => scaled_rounding_distance_bound ht h_matrix_eq (hu v) (hud v)
  obtain ⟨hg, -⟩ := existence_special_eigenvector
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = construct_approximating_family hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = construct_approximating_family hν t R' z X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_fixed_point_3 : ∀ v, D.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have d_prime_z_eq_truncate : ∀ v, D'.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (z v).Y X) := fun v => by rw [hD']; rfl
  have moller_column_decomposition := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' hgg _ zero_character_bounded_denominator
  have modular_difference_expression_derivative : ∑ v, dist (D.z v) (D'.z v) ≤ k * (2 * (t * o) + 2) := by
    calc _ ≤ ∑ _v : Fin k, (2 * ((t : ℝ) * o) + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_fixed_point_3, d_prime_z_eq_truncate]; exact almost_every v
      _ = k * (2 * (t * o) + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_poly_expr := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (Rx : ℕ) (formal_derivative_coefficientwise : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k), formal_derivative_coefficientwise = construct_approximating_family hν t Rx z X →
      (to_multilinear_map hν pt t Rx z).Y X = ((k : ℝ≥0) * t)⁻¹ • (formal_derivative_coefficientwise.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of := by
    intro Rx formal_derivative_coefficientwise h
    rw [h]
    rfl
  rw [hY R D hD, hY R' D' hD', entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  have h_in_base_range : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) = 2 * o + 2 / t := by
    field_simp
  have reduction_coordinate_height_dichotomy : (2 : ℝ) / t ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
  rw [h_in_base_range]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) :=
        mul_le_mul_of_nonneg_left (h_poly_expr.trans (moller_column_decomposition.trans modular_difference_expression_derivative)) (inv_nonneg.mpr theorem_implies.le)
    _ ≤ 4 * o + 4 / t := by rw [h5]; linarith

end spectral_character_approximation.scaled_lattice_approximation
