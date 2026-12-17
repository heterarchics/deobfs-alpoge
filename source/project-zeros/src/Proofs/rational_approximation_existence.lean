module

public import Proofs.zeta_approximation_sieve
public import Proofs.rational_approximation_bound
public import Proofs.multi_point_approximation
import Proofs.matrix_family_distance
import Proofs.projective_distance_sieve
import Proofs.zeta_frobenius_convergence
import Proofs.rank_filtration_monotone
import Proofs.step_infimum_distance_metric
import Proofs.step_projection_volume
import Proofs.coprime_matrix_submodule
import Proofs.entropy_step_convolution
import Proofs.lift_construction_height_bound
import Proofs.projection_norm_lipschitz
import Proofs.ball_truncation_lattice
import Proofs.admissible_density_projection
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds
import Proofs.sup_convolution_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.matrix_family_distance

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

open Classical in
theorem approximation_existence_entropy_density_box_inequalities {sc : sieve_parameter_context} {Γ : Type} [Fintype Γ] {k : ℕ} (hk : 0 < k) (h_length_bound_2 : (k : ℝ) ≤ sc.T)
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (term_odirzr : 1 ≤ Hn) (diff_helper : ∀ v, |(ν v : ℝ)| ≤ Hn)
    (log_bound_30 : Real.log Hn ≤ sc.T) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (h_abs_pt_bounds : |(pt.1 : ℝ)| ≤ Hn ∧ |(pt.2 : ℝ)| ≤ Hn)
    {t : ℝ≥0} (ht : 1 ≤ t) {R₁ D₁ o : ℝ} (hR₁ : 1 ≤ R₁) (obtain_extra_2 : 0 ≤ D₁) (ho : 0 ≤ o) (h_eq_image : o ≤ 1) {R : ℕ}
    (hR : (t : ℝ) * (R₁ + o) + 4 ≤ R) (hR' : (R : ℝ) ≤ t * (R₁ + o) + 5)
    (hΛ : ((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 100 ≤ sc.ω.Λ) (z : Fin k → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X)
    (hz : ∀ v, w.approximation_sequence ((z v).Y X) R₁ D₁ o) :
    ∃ r : w.A.M.F, IsRat w.d r (R₁ + o + 10) (((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 10) ∧
      dist r ((to_multilinear_map hν pt t R z).Y X) ≤ o + 10 / t ∧
      sc.ω.weight_exception_sum_bound (1 / sc.T) fun P =>
        (Function.Injective fun v => ((ν v : ℤ) : algebraic_closure_zmod P)) →
        ∀ s : algebraic_closure_zmod P, (∀ v, s ≠ ((ν v : ℤ) : algebraic_closure_zmod P)) → s * (pt.2 : algebraic_closure_zmod P) = (pt.1 : algebraic_closure_zmod P) →
        ∀ (y : Fin k → (w.A.res P).M.F) (z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F),
          (∀ v, z' (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = t • y v) →
          dist (w.A.field_map P r) (((k : ℝ≥0) * t)⁻¹ • limit_of_frobenius_twists (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z' (s : OnePoint (algebraic_closure_zmod P))) ≤
            (∑ v, (dist (w.A.field_map P ((z v).Y X)) (y v) + |(y v).step_mean|)) / k + o + 10 / t := by
  classical
  generalize matrix_def_proof : (t : ℝ) * (R₁ + D₁ + 1) * sc.T = M at hΛ ⊢
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have height_of_finite_family_nonneg : (0 : ℝ) < (t : ℝ) := by linarith
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have log_height_rational_bound : ∀ v, spectral_character_approximation.matrix_word_data.shift_invariance_bounds (z v) R₁ D₁ o := fun v => property_transfer_predicate_height_bounds (z v) X hX (hz v)
  obtain ⟨shifted_argument, hzI, hfin, h_diff_det, hdist, -⟩ := multi_point_approximation hk hν ht (R₀ := R) log_height_rational_bound hR X hX
  set parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => matrix_from_fin3 (ν v) with h_cond
  have det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1 := fun v => shear_matrix_det_one (ν v)
  have hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0 := shear_rows_pairwise_independent hν
  set h_coeff_exists : ℕ := ⌈Hn⌉₊ with h_one_le_hn
  have hn_ge_one : Hn ≤ (h_coeff_exists : ℝ) := Nat.le_ceil Hn
  have h_one_le_two_hn_sq : (h_coeff_exists : ℝ) ≤ Hn + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have one_le_bound_3 : 1 ≤ h_coeff_exists := by exact_mod_cast (show (1 : ℝ) ≤ h_coeff_exists by linarith)
  have hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ h_coeff_exists := by
    intro v
    have h1 : (ν v).natAbs ≤ h_coeff_exists := by
      have h2 : ((ν v).natAbs : ℝ) ≤ h_coeff_exists := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact (diff_helper v).trans hn_ge_one
      exact_mod_cast h2
    unfold matrix_max_abs_entry
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [h_cond, matrix_from_fin3] <;> omega
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr existence_special_eigenvector.1
  have hoff : ∀ v, parameterized_level_map v 0 0 * pt.1 + parameterized_level_map v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply existence_special_eigenvector.2 v
    simp [h_cond, matrix_from_fin3] at h
    linarith
  have h_approx_bound_24 : entropy_decomposition_determinant.ht pt ≤ Real.log h_coeff_exists := by
    unfold entropy_decomposition_determinant.ht
    have a1 : (pt.1.natAbs : ℝ) ≤ h_coeff_exists := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_abs_pt_bounds.1.trans hn_ge_one
    have a2 : (pt.2.natAbs : ℝ) ≤ h_coeff_exists := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_abs_pt_bounds.2.trans hn_ge_one
    have hmax : ((max pt.1.natAbs pt.2.natAbs : ℕ) : ℝ) ≤ h_coeff_exists := by
      push_cast; exact max_le a1 a2
    rcases Nat.eq_zero_or_pos (max pt.1.natAbs pt.2.natAbs) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast one_le_bound_3)
    · exact Real.log_le_log (by exact_mod_cast h0) hmax
  have log_bound_32 : (1 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := one_le_mul_of_one_le_of_one_le height_eq_one_when_in_ring (by linarith)
  have alt_path_symplectic : sc.T ≤ M := matrix_def_proof ▸ le_mul_of_one_le_left valuation_subring_integral.le log_bound_32
  have hM1 : 100 ≤ M := hT.trans alt_path_symplectic
  have h_tr_bound : (2 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 height_eq_one_when_in_ring) (show (0 : ℝ) ≤ R₁ + D₁ + 1 - 2 by linarith)]
  have h_ramsey_bound : 2 * sc.T ≤ M := matrix_def_proof ▸ mul_le_mul_of_nonneg_right h_tr_bound valuation_subring_integral.le
  have bounded_lie_approx : M ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_height_bound_6 : 100 ≤ M ^ 3 := hM1.trans bounded_lie_approx
  have hδ : 1 / M ^ 3 ≤ 1 / sc.T := one_div_le_one_div_of_le valuation_subring_integral (alt_path_symplectic.trans bounded_lie_approx)
  have hδ₁ : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
  have log_hn_bound : Real.log h_coeff_exists ≤ 1 + sc.T := by
    have h1 : Real.log h_coeff_exists ≤ Real.log (2 * Hn) :=
      Real.log_le_log (by exact_mod_cast one_le_bound_3) (by linarith)
    have h2 : Real.log (2 * Hn) = Real.log 2 + Real.log Hn :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have imaginary_part_lower : Real.log h_coeff_exists ≤ M ^ 3 := by linarith
  have r_nonneg : (0 : ℝ) ≤ R₁ + o := by linarith
  have h_eventually_bound_2 : (R : ℝ) ≤ 6 * ((t : ℝ) * (R₁ + D₁ + 1)) := by
    have h1 : (t : ℝ) * (R₁ + o) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
      apply mul_le_mul_of_nonneg_left _ height_of_finite_family_nonneg.le; linarith
    linarith
  have h_k_le_d : (k : ℝ) * R ≤ 6 * M := by
    calc (k : ℝ) * R ≤ sc.T * (6 * ((t : ℝ) * (R₁ + D₁ + 1))) :=
          mul_le_mul h_length_bound_2 h_eventually_bound_2 (Nat.cast_nonneg _) valuation_subring_integral.le
      _ = 6 * M := by rw [← matrix_def_proof]; ring
  have hM2 : (6 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
  have hρ : (k : ℝ) * R ≤ M ^ 3 :=
    h_k_le_d.trans (by calc 6 * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right hM2 (by linarith)
      _ = M ^ 3 :=     by ring)
  have h_sum_eq_9 : ∑ v, w.d.D (shifted_argument v) ≤ M := by
    calc ∑ v, w.d.D (shifted_argument v) ≤ ∑ _v : Fin k, (t : ℝ) * D₁ := Finset.sum_le_sum fun v _ => h_diff_det v
      _ = k * ((t : ℝ) * D₁) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ sc.T * ((t : ℝ) * (R₁ + D₁ + 1)) := by
          apply mul_le_mul h_length_bound_2 _ (by positivity) valuation_subring_integral.le
          apply mul_le_mul_of_nonneg_left _ height_of_finite_family_nonneg.le; linarith
      _ = M := by rw [← matrix_def_proof]; ring
  have hB : ∑ v, w.d.D (shifted_argument v) ≤ M ^ 3 := h_sum_eq_9.trans bounded_lie_approx
  have h_lambda_nonneg_2 : (M ^ 3) ^ 20 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hΛ
  obtain ⟨h_fund_domain_finite, h_ring, step_mean_bound_2, h_finite_dim, h_ae_nonsingular⟩ :=
    matrix_family_construction_properties w.f_prime_additive sc.ω h_height_bound_6 hδ hδ₁ parameterized_level_map det_bound_divisibility hap hH hp hoff one_le_bound_3 imaginary_part_lower hzI hfin hρ hB h_lambda_nonneg_2
  set ackermann_13 := (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap shifted_argument R hzI).support_pair (int_pair_to_rat_pair pt) with hF0
  set c : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hc
  have h_basis_ext : (c : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hc]; push_cast; ring
  have theorem_implies : (0 : ℝ) < (k : ℝ) * t := by positivity
  have hc1 : ((k : ℝ) * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le from_membership height_eq_one_when_in_ring)
  have h_sieve_weight_2 : ∀ v, |(shifted_argument v).step_mean| ≤ (t : ℝ) * o + 4 := by
    intro v
    have h1 := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm (shifted_argument v) (t • (z v).Y X)
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (z v).mean X hX, mul_zero, sub_zero] at h1
    exact h1.trans (hdist v)
  have h_decomp_6 := IsRat.smul w.f_prime_additive (IsRat.is_rat_of w.f_prime_additive h_fund_domain_finite h_ring) c
  refine ⟨c • ackermann_13.is_rat_of, h_decomp_6.mono ?_ ?_, ?_, ?_⟩
  ·
    have isderm_implies_homogeneity : |ackermann_13.step_mean| ≤ k * ((t : ℝ) * o + 4) := by
      rw [step_mean_bound_2]
      calc |∑ v, (shifted_argument v).step_mean| ≤ ∑ v, |(shifted_argument v).step_mean| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 4) := Finset.sum_le_sum fun v _ => h_sieve_weight_2 v
        _ = k * ((t : ℝ) * o + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h_basis_ext]
    have hto : (t : ℝ) * o ≤ t := by simpa using mul_le_mul_of_nonneg_left h_eq_image height_of_finite_family_nonneg.le
    calc ((k : ℝ) * t)⁻¹ * (k * R + |ackermann_13.step_mean|) ≤ ((k : ℝ) * t)⁻¹ * (k * R + k * ((t : ℝ) * o + 4)) := by
          gcongr
      _ = (R + t * o + 4) / t := by field_simp; ring
      _ ≤ R₁ + o + 10 := by
          rw [div_le_iff₀ height_of_finite_family_nonneg]
          linarith
  ·
    have h_r_nonneg : (1 : ℝ) ≤ R := by
      have := mul_nonneg height_of_finite_family_nonneg.le r_nonneg; linarith
    have t_sum_le_m : (t : ℝ) * (R₁ + D₁ + 1) ≤ M :=
      matrix_def_proof ▸ le_mul_of_one_le_right (by linarith) (by linarith)
    have h_hn_nonneg : (0 : ℝ) < h_coeff_exists := by exact_mod_cast one_le_bound_3
    have h_one_le_lower : (1 : ℝ) ≤ h_coeff_exists := by exact_mod_cast one_le_bound_3
    have h_log_discr : Real.log (2 * h_coeff_exists * k * R) ≤ 9 * M := by
      rw [Real.log_mul (mul_pos (mul_pos two_pos h_hn_nonneg) transition_matrix_existence).ne' (ne_of_gt (by linarith)),
        Real.log_mul (mul_pos two_pos h_hn_nonneg).ne' transition_matrix_existence.ne', Real.log_mul (by norm_num) h_hn_nonneg.ne']
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos transition_matrix_existence
      have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have ht_nonneg : 0 ≤ entropy_decomposition_determinant.ht pt := Real.log_natCast_nonneg _
    have l_pos : 0 ≤ Real.log (2 * h_coeff_exists * k * R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h_one_le_lower) from_membership) h_r_nonneg)
    have hsq : ((k : ℝ) * R) ^ 2 ≤ 36 * M ^ 2 := by
      calc ((k : ℝ) * R) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) h_k_le_d 2
        _ = 36 * M ^ 2 := by ring
    have h_entropy_bound_14 : entropy_decomposition_determinant.ht pt ≤ M := by linarith
    have e1 : ((k : ℝ) * R) ^ 2 * entropy_decomposition_determinant.ht pt ≤ 36 * M ^ 3 := by
      calc ((k : ℝ) * R) ^ 2 * entropy_decomposition_determinant.ht pt ≤ 36 * M ^ 2 * M := mul_le_mul hsq h_entropy_bound_14 ht_nonneg (by positivity)
        _ = 36 * M ^ 3 := by ring
    have e2 : 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_coeff_exists * k * R) ≤ 648000 * M ^ 3 := by
      calc 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_coeff_exists * k * R)
          = 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * h_coeff_exists * k * R)) := by ring
        _ ≤ 2000 * (36 * M ^ 2 * (9 * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq h_log_discr l_pos (by positivity)) (by norm_num)
        _ = 648000 * M ^ 3 := by ring
    have hbound : w.d.D ackermann_13 ≤ 648037 * M ^ 3 := by linarith
    have poly_bound : (10 : ℝ) ^ 6 ≤ M ^ 7 := by
      calc (10 : ℝ) ^ 6 ≤ 100 ^ 7 := by norm_num
        _ ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM1 7
    have hB0 : 0 ≤ 648037 * M ^ 3 := by positivity
    rw [h_basis_ext]
    calc ((k : ℝ) * t)⁻¹ * w.d.D ackermann_13 ≤ ((k : ℝ) * t)⁻¹ * (648037 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 1 * (648037 * M ^ 3) := mul_le_mul_of_nonneg_right hc1 hB0
      _ ≤ 10 ^ 6 * M ^ 3 := by linarith
      _ ≤ M ^ 7 * M ^ 3 := mul_le_mul_of_nonneg_right poly_bound (by positivity)
      _ = M ^ 10 := by ring
  ·
    have twisted_steps_in_complement : (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap shifted_argument R hzI).twisted_all_steps_in_complement (int_pair_to_rat_pair pt) := coprime_pair_in_kernel det_bound_divisibility hap hp hoff shifted_argument R hzI
    have h_step_identity : (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap shifted_argument R hzI).mk_step_function_data.support_pair (int_pair_to_rat_pair pt) = ackermann_13 := matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ twisted_steps_in_complement
    have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap shifted_argument R hzI) (construct_approximating_family hν t R z X) rfl (int_pair_to_rat_pair pt) twisted_steps_in_complement.1
    rw [h_step_identity] at hd
    have almost_every : ∀ v, dist (shifted_argument v) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) ≤ (t : ℝ) * o + 5 := by
      intro v
      rw [dist_comm]
      have boolean_component_weight : dist (t • (z v).Y X) (shifted_argument v) ≤ (t : ℝ) * o + 4 := by rw [dist_comm]; exact hdist v
      have := scaling_distance_bound (w := w) (x := t • (z v).Y X) (integrality_transfer (hzI v)) boolean_component_weight
      linarith
    have hsum : ∑ v, dist ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap shifted_argument R hzI).z v) ((construct_approximating_family hν t R z X).z v) ≤
        k * ((t : ℝ) * o + 5) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 5) := Finset.sum_le_sum fun v _ => almost_every v
        _ = k * ((t : ℝ) * o + 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm ackermann_13 ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair (int_pair_to_rat_pair pt))
    show dist (c • ackermann_13.is_rat_of) (c • ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair (int_pair_to_rat_pair pt)).is_rat_of) ≤ o + 10 / t
    rw [normed_smul_metric_space.dist_smul_nnreal, h_basis_ext]
    calc ((k : ℝ) * t)⁻¹ * dist ackermann_13.is_rat_of ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair (int_pair_to_rat_pair pt)).is_rat_of
        ≤ ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hd.trans hsum)) (by positivity)
      _ = o + 5 / t := by field_simp
      _ ≤ o + 10 / t := by
          have : (5 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
          linarith
  ·
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω h_ae_nonsingular le_rfl ?_
    intro P _ hP h_injective_4 s h_injection_result intro_hypothesis_5 y z' hz'
    have h_nd_injective_2 : Function.Injective fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) :=
      fun a b h => h_injective_4 (OnePoint.coe_injective h)
    have height_bound_bilinear : ∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) = 0 := by
      intro v
      show matrix_linear_form_apply (parameterized_level_map v) (((ν v : ℤ) : algebraic_closure_zmod P), 1) = 0
      simp [matrix_linear_form_apply, h_cond, matrix_from_fin3]
    have hsr : (s : OnePoint (algebraic_closure_zmod P)) ∉ Set.range fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
      rintro ⟨v, boolean_component_weight⟩
      exact h_injection_result v (OnePoint.coe_injective boolean_component_weight).symm
    have group_action_jet_smoothness : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (s : OnePoint (algebraic_closure_zmod P))).1 * (pt.2 : algebraic_closure_zmod P) =
        (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (s : OnePoint (algebraic_closure_zmod P))).2 * (pt.1 : algebraic_closure_zmod P) := by
      show s * (pt.2 : algebraic_closure_zmod P) = 1 * (pt.1 : algebraic_closure_zmod P)
      rw [one_mul]; exact intro_hypothesis_5
    have h := hP _ h_nd_injective_2 height_bound_bilinear _ hsr group_action_jet_smoothness z'
    simp only [hz'] at h
    have e1 : ∀ v, dist (w.A.field_map P (shifted_argument v)) (t • y v) ≤
        ((t : ℝ) * o + 4) + t * dist (w.A.field_map P ((z v).Y X)) (y v) := by
      intro v
      calc dist (w.A.field_map P (shifted_argument v)) (t • y v)
          ≤ dist (w.A.field_map P (shifted_argument v)) (w.A.field_map P (t • (z v).Y X)) +
            dist (w.A.field_map P (t • (z v).Y X)) (t • y v) := dist_triangle _ _ _
        _ ≤ ((t : ℝ) * o + 4) + t * dist (w.A.field_map P ((z v).Y X)) (y v) := by
            gcongr
            · exact (restriction_is_contraction P _ _).trans (hdist v)
            · rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.dist_smul_nnreal]
    have e2 : |∑ v, (t • y v).step_mean| ≤ t * ∑ v, |(y v).step_mean| := by
      simp only [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
      rw [← Finset.mul_sum, abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t.2
    have eval_rename_sum_inr_eq_aeval_map : ∑ v, dist (w.A.field_map P (shifted_argument v)) (t • y v) ≤
        k * ((t : ℝ) * o + 4) + t * ∑ v, dist (w.A.field_map P ((z v).Y X)) (y v) := by
      calc _ ≤ ∑ v, (((t : ℝ) * o + 4) + t * dist (w.A.field_map P ((z v).Y X)) (y v)) :=
            Finset.sum_le_sum fun v _ => e1 v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    set ideal_power_estimates := ∑ v, dist (w.A.field_map P ((z v).Y X)) (y v)
    set cost_structure := ∑ v, |(y v).step_mean|
    have factorial_degree_bound : (1 : ℝ) ≤ sc.T := by linarith
    have v_le_bound_expr : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * ideal_power_estimates + 1 / sc.T + t * cost_structure) ≤
        (ideal_power_estimates + cost_structure) / k + o + 10 / t := by
      have bounded_rational_projection_from_linear_map : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * ideal_power_estimates + 1 / sc.T + t * cost_structure) =
          o + 4 / t + (ideal_power_estimates + cost_structure) / k + 1 / (k * t * sc.T) := by field_simp; ring
      have bounded_height_and_index_main_implication : (t : ℝ) ≤ k * t * sc.T := by
        calc (t : ℝ) = t * 1 := by ring
          _ ≤ t * (k * sc.T) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le from_membership factorial_degree_bound) height_of_finite_family_nonneg.le
          _ = k * t * sc.T := by ring
      have nonzero_weight_existence_main_implication_chains_2 : 1 / ((k : ℝ) * t * sc.T) ≤ 1 / t := one_div_le_one_div_of_le height_of_finite_family_nonneg bounded_height_and_index_main_implication
      have h_weight : 4 / (t : ℝ) + 1 / t ≤ 10 / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
      rw [bounded_rational_projection_from_linear_map]; linarith
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.dist_smul_nnreal, h_basis_ext]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) v_le_bound_expr
    linarith [h, e2, eval_rename_sum_inr_eq_aeval_map]

end spectral_character_approximation.canonical_submodule_pair.approximation_bounds
