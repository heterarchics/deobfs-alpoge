module

public import Proofs.multicomplex_approximation
public import Proofs.predicate_height_bounds
import Proofs.rational_approximation_bounds_6
import Proofs.sl2_approximation
import Proofs.step_projection_volume
import Proofs.projection_orth_decomp
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.normed_cone_structure
import Proofs.admissible_density_projection
import Proofs.uniform_random_var_equiv
import Proofs.sieve_mass_height_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

variable {Γ : Type} [Fintype Γ]

theorem property_transfer_predicate_height_bounds (y : approximation_data_field_sieve_construction w Γ) (X₀ : product_finite_type → Γ) (h_x_nonneg : uniform_random_variable X₀) {R D o : ℝ}
    (h : w.approximation_sequence (y.Y X₀) R D o) : shift_invariance_bounds y R D o := by
  intro X hX
  obtain ⟨g, rfl⟩ := uniform_random_variable.conj h_x_nonneg hX
  obtain ⟨u, hu, hd⟩ := h
  rw [← y.eqv g X₀ h_x_nonneg]
  refine ⟨g • u, IsRat.g w.f_prime_additive hu g, ?_⟩
  rw [_root_.dist_smul]
  exact hd

theorem multi_point_approximation {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ} (hν : Function.Injective ν) {t : ℝ≥0}
    (ht : 1 ≤ t) {R₀ : ℕ} {z : Fin k → approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (h : ∀ v, shift_invariance_bounds (z v) R D o)
    (hR : t * (R + o) + 4 ≤ R₀) (X₀ : product_finite_type → Γ) (h_x_nonneg : uniform_random_variable X₀) :
    ∃ (shifted_argument : Fin k → w.A.M.F) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) R₀),
      (∀ v, w.A.finite_step_range_condition (shifted_argument v)) ∧ (∀ v, w.d.D (shifted_argument v) ≤ t * D) ∧
      (∀ v, dist (shifted_argument v) (t • (z v).Y X₀) ≤ t * o + 4) ∧
      ∀ pt : ℤ × ℤ, good_point_condition_predicate_height_bounds ν pt →
        shift_invariance_bounds (to_multilinear_map hν pt t R₀ z) (R₀ / t + o + 5 / t)
          (w.d.D ((mk_configured_data hν shifted_argument R₀ hz).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 10 / t) := by
  classical
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have height_of_finite_family_nonneg : (0 : ℝ) < t := lt_of_lt_of_le one_pos height_eq_one_when_in_ring
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have theorem_implies : (0 : ℝ) < k * t := mul_pos transition_matrix_existence height_of_finite_family_nonneg
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsRat w.d u R D ∧ dist u ((z v).Y X₀) ≤ o := fun v => h v X₀ h_x_nonneg
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg t.2 ho
  have option_equiv_eq : (t : ℝ) * R + 2 * 1 ≤ R₀ := by nlinarith
  have hr : ∀ v, ∃ y' : w.A.M.F, w.A.finite_step_range_condition y' ∧ step_function_is_staircase y' 1 (t * R + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u v) ≤ 2 * 1 ∧ |y'.step_mean| ≤ 2 * 1 := by
    intro v
    obtain ⟨y', h1, h2, h3, h4, h5, -, -⟩ := rational_approximation_parametric.rational_approximation_below w.f_prime_additive ((hu v).smul w.f_prime_additive t) one_pos
    exact ⟨y', h1, h2, h3, h4, h5⟩
  choose shifted_argument hfin h_shifted_arg_fin hD hdu h_sieve_weight_2 using hr
  have almost_every : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) R₀ := by
    intro v
    obtain ⟨m1, double_poly_map, implication_chain_3⟩ := h_shifted_arg_fin v
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · apply top_unique
      rw [← double_poly_map]
      exact (shifted_argument v).anti (by linarith)
    · apply implication_chain_3
      push_cast
      linarith
  have equivariant_data : ∀ v, (shifted_argument v).is_rat_trunc (R₀ : ℝ≥0) = shifted_argument v := by
    intro v
    obtain ⟨m1, double_poly_map, implication_chain_3⟩ := h_shifted_arg_fin v
    apply step_function_structure_entropy_decomposition_determinant.ext
    funext a
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs with h1 h2
    · symm
      apply top_unique
      rw [← double_poly_map]
      exact (shifted_argument v).anti (by push_cast at h1; linarith)
    · rfl
    · symm
      apply implication_chain_3
      push_cast at h2
      linarith
  have det_nonzero : ∀ v, dist (shifted_argument v) (t • (z v).Y X₀) ≤ t * o + 2 := by
    intro v
    calc dist (shifted_argument v) (t • (z v).Y X₀) ≤ dist (shifted_argument v) (t • u v) + dist (t • u v) (t • (z v).Y X₀) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
          exact add_le_add (hdu v) (mul_le_mul_of_nonneg_left (hud v) t.2)
      _ = t * o + 2 := by ring
  have shifted_arg_dist_bound : ∀ v, dist (shifted_argument v) (matrix_step_filtration_foundations.trunc_id_of_bounded R₀ (t • (z v).Y X₀)) ≤ t * o + 3 := by
    intro v
    set x := t • (z v).Y X₀ with hx
    have e1 : dist (x.is_rat_trunc (R₀ : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R₀ x) ≤ 1 := by
      have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (x.is_rat_trunc (R₀ : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have e2 : dist (shifted_argument v) (x.is_rat_trunc (R₀ : ℝ≥0)) ≤ dist (shifted_argument v) x := by
      calc dist (shifted_argument v) (x.is_rat_trunc (R₀ : ℝ≥0)) = dist ((shifted_argument v).is_rat_trunc (R₀ : ℝ≥0)) (x.is_rat_trunc (R₀ : ℝ≥0)) := by
            rw [equivariant_data v]
        _ ≤ dist (shifted_argument v) x := by simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R₀ : ℝ≥0)).dist_le_mul (shifted_argument v) x
    calc dist (shifted_argument v) (matrix_step_filtration_foundations.trunc_id_of_bounded R₀ x) ≤ dist (shifted_argument v) (x.is_rat_trunc (R₀ : ℝ≥0)) + dist (x.is_rat_trunc (R₀ : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R₀ x) :=
          dist_triangle _ _ _
      _ ≤ (t * o + 2) + 1 := add_le_add (e2.trans (det_nonzero v)) e1
      _ = t * o + 3 := by ring
  refine ⟨shifted_argument, almost_every, hfin, hD, fun v => (det_nonzero v).trans (by linarith), fun pt existence_special_eigenvector => ?_⟩
  obtain ⟨hg, hoff⟩ := existence_special_eigenvector
  have hcop : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have h_y_bound_2 : ∀ v, matrix_from_fin3 (ν v) 0 0 * pt.1 + matrix_from_fin3 (ν v) 0 1 * pt.2 ≠ 0 := by
    intro v h'
    apply hoff v
    simp [matrix_from_fin3] at h'
    linarith
  set E := mk_configured_data hν shifted_argument R₀ almost_every with hE
  have twisted_complement : E.twisted_all_steps_in_complement (int_pair_to_rat_pair pt) :=
    coprime_pair_in_kernel (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) hcop h_y_bound_2 shifted_argument R₀ almost_every
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := twisted_complement.1
  have hF : E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) = E.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) := matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E twisted_complement
  have h_fund_domain_finite : w.A.finite_step_range_condition (E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [hF]
    exact matroid_structure_entropy_decomposition_determinant_3.field_element_property E hfin _
  have h_matrix_eq : (E.total_rank_sum : ℝ) = k * R₀ := degree_eq_kR _ _ _ shifted_argument R₀ almost_every
  have h_extra_hypothesis_4 : step_function_threshold_probabilistic_independence_bounds (E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) (k * R₀) := by
    rw [← h_matrix_eq]
    exact integrality_transfer (matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E zero_character_bounded_denominator)
  have h_step_mean_bound_3 : |(E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).step_mean| ≤ 2 * k := by
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum E zero_character_bounded_denominator]
    calc |∑ v, (E.z v).step_mean| ≤ ∑ v, |(E.z v).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := h_sieve_weight_2 v
          exact le_trans this (by norm_num)
      _ = 2 * k := by simp [mul_comm]
  set ξ : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hξ
  have h_in_base_range : (ξ : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hξ]
    push_cast
    ring
  have log_height_rational_bound := (IsRat.is_rat_of w.f_prime_additive h_fund_domain_finite h_extra_hypothesis_4).smul w.f_prime_additive ξ
  apply property_transfer_predicate_height_bounds _ X₀ h_x_nonneg
  refine ⟨ξ • (E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of, log_height_rational_bound.mono ?_ ?_, ?_⟩
  · rw [h_in_base_range]
    have h1 : ((k : ℝ) * t)⁻¹ * (k * R₀ + |(E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).step_mean|) ≤
        ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr theorem_implies.le)
    have h2 : ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) = R₀ / t + 2 / t := by
      field_simp
    have h3 : (0 : ℝ) ≤ 3 / t := by positivity
    have h4 : (R₀ : ℝ) / t + o + 5 / t = R₀ / t + 2 / t + (o + 3 / t) := by ring
    rw [h4]
    linarith
  · apply le_of_eq
    rw [h_in_base_range, div_eq_inv_mul]
  · show dist (ξ • (E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of)
      (ξ • ((construct_approximating_family hν t R₀ z X₀).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of) ≤ o + 10 / t
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
    have moller_column_decomposition := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances E (construct_approximating_family hν t R₀ z X₀) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) zero_character_bounded_denominator
    have modular_difference_expression_derivative : ∑ v, dist (E.z v) ((construct_approximating_family hν t R₀ z X₀).z v) ≤ k * (t * o + 3) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => shifted_arg_dist_bound v
        _ = k * (t * o + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_poly_expr := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm (E.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((construct_approximating_family hν t R₀ z X₀).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
    have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) = o + 3 / t := by
      field_simp
    have reduction_coordinate_height_dichotomy : (3 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
    calc (ξ : ℝ) * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) := by
          rw [h_in_base_range]
          exact mul_le_mul_of_nonneg_left (h_poly_expr.trans (moller_column_decomposition.trans modular_difference_expression_derivative)) (inv_nonneg.mpr theorem_implies.le)
      _ ≤ o + 10 / t := by rw [h5]; linarith

end matrix_word_data

end spectral_character_approximation
