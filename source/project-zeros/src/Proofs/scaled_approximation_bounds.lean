module

public import Proofs.approximation_transfer_2
public import Proofs.mapped_points_distance_bound
import Proofs.step_projection_volume
import Proofs.diagram_dual_map_bounds
import Proofs.height_divisor_minkowski
import Proofs.normed_cone_structure
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.joint_measure_shifts
import Proofs.equidistribution_sieve_bounds
import Proofs.admissible_density_projection
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.scaled_lattice_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem injective_indexed_sum_equals_smul {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
      (fun _ => L) R (fun _ => hL)).mk_step_function_data.support_pair p = (k : ℝ≥0) • L := by
  set D := build_diophantine_approx_data (A := w.A) (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.top_val = 1 := submodule_index_one w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with card_def_x
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = matrix_step_filtration_foundations.matrix_from_fin3 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, build_diophantine_approx_data, matrix_from_fin3, matrix_step_filtration_foundations.matrix_from_fin3, N, ]
  have h_red : norm_from_origin (D.mk_step_function_data.support_pair p) ≤ k * norm_from_origin L := by
    have h1 := (measure_minkowski_constructions.lipschitz_and_norm_bound_measure_minkowski_constructions_2 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [measure_minkowski_constructions.height_eq_divisor_height hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, inner_product_form (D.z v) L ≤ inner_product_form (D.mk_step_function_data.support_pair p) L := matrix_step_filtration_foundations.u0_lower_bound D p hp L
  have hsum : ∑ v, inner_product_form (D.z v) L = k * norm_from_origin L ^ 2 := by
    have hz : ∀ v, inner_product_form (D.z v) L = norm_from_origin L ^ 2 := fun _ => norm_sq_eq_sq_norm L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_sq_expansion_normed_cone_structure (D.mk_step_function_data.support_pair p) ((k : ℝ≥0) • L)
  rw [norm_smul_nnreal, inner_smul_right_normed_cone_structure] at hd
  have hF0 := norm_nonneg_normed_cone_structure_3 (D.mk_step_function_data.support_pair p)
  have l_pos := norm_nonneg_normed_cone_structure_3 L
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2 ≤ (k * norm_from_origin L) ^ 2 := pow_le_pow_left₀ hF0 h_red 2
  have hle : dist (D.mk_step_function_data.support_pair p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.mk_step_function_data.support_pair p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.mk_step_function_data.support_pair p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem truncation_idempotent_on_truncated {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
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

private theorem distance_bound_under_scaling {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have inverse_complexity_factor : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • x).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncation_idempotent_on_truncated ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)), dist_comm (t • u) (t • x)]

theorem approximation_error_bound_scaled_lattice_approximation {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : approximation_data_field_sieve_construction w Γ) {o : ℝ}
    (hR : approximable_by_ball y (R / t) o) :
    corner_distance_structure (to_multilinear_map hν pt t R fun _ => y) y (2 * o + 22 / t) := by
  intro X hX
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨u, hu, hud⟩ := hR X hX
  have ho : 0 ≤ o := le_trans dist_nonneg hud
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := existence_special_eigenvector.1
    rw [e1, e2] at hg
    norm_num at hg
  set L := matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y.Y X) with hessian_def
  have hL : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations L R := matrix_step_filtration_foundations.trunc_satisfies_bound R _
  have last_component_7 := injective_indexed_sum_equals_smul hν L R hL zero_character_bounded_denominator
  have hY : (to_multilinear_map hν pt t R fun _ => y).Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L).is_rat_of := by
    rw [← last_component_7]
    rfl
  have h_sieve_weight_2 : (t • y.Y X).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, y.mean X hX, mul_zero]
  have h_val_ideal : (t • y.Y X).is_rat_of = t • y.Y X := by
    have h := probabilistic_independence_bounds.symmetry_extension.dist_eq_abs_val hm (t • y.Y X)
    rw [h_sieve_weight_2, abs_zero] at h
    exact dist_eq_zero.1 h
  have theorem_implies : ((k : ℝ≥0) * t) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') ht.ne'
  have h_dist : y.Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).is_rat_of) := by
    rw [h_val_ideal, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ theorem_implies, one_smul]
  rw [hY, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  calc dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.is_rat_of)) (y.Y X)
      = dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.is_rat_of))
          (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).is_rat_of)) := by rw [← h_dist]
    _ = (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * dist L.is_rat_of (t • y.Y X).is_rat_of) := by
        rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
    _ ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * (2 * (t * o) + 1)) := by
        gcongr
        exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm L (t • y.Y X)).trans (distance_bound_under_scaling ht hu hud)
    _ = 2 * o + 1 / t := by
        have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        field_simp
    _ ≤ 2 * o + 22 / t := by
        have : (1 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
        linarith

end spectral_character_approximation.scaled_lattice_approximation
