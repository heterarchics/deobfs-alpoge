module

public import Proofs.sieve_equidistribution_estimate
import Proofs.multicomplex_approximation
import Proofs.sl2_approximation
import Proofs.rational_scalar_approximation
import Proofs.step_projection_volume
import Proofs.height_control_approximation
import Proofs.step_function_lipschitz_2
import Proofs.admissible_density_projection
import Proofs.ball_truncation_lattice
import Proofs.riemann_sum_norm_bounds
import Proofs.lattice_step_truncation_bounds
import Proofs.step_function_lattice_metric

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.normalization_structure.step_function_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem implies_approximation_bounds_3_2 {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds x R) : x.bounded_support_step R :=
  ⟨fun _ ha => top_unique (h.1 ▸ x.anti ha), h.2⟩

private theorem implies_approximation_bounds_3_3 {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : x.bounded_support_step R) : step_function_threshold_probabilistic_independence_bounds x R :=
  ⟨h.low _ le_rfl, h.high⟩

private theorem monotone_in_R_approximation_bounds_3 {z : w.A.M.F} {R R' : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) (hR : R ≤ R') :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R' := by
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hR
  refine ⟨h.1, top_unique (h.2.1 ▸ z.anti (by linarith)), bot_unique (h.2.2 ▸ z.anti (by linarith))⟩

private theorem scaling_approximation_bounds_3 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).bounded_support_step (R : ℝ≥0) := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  have hc : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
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
  have := step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (t • u) (R : ℝ≥0)
  rwa [hc] at this


private theorem bound_approximation_bounds_3 (a : ℤ) : matrix_max_abs_entry (matrix_from_fin3 a) ≤ 1 + a.natAbs := by
  unfold matrix_max_abs_entry
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [matrix_from_fin3]

private theorem approximation_degree_and_height_bound {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (y : Fin k → w.A.M.F) (N : ℕ) (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) N) (hf : ∀ v, w.A.finite_step_range_condition (y v)) :
    w.A.finite_step_range_condition ((mk_configured_data hν y N hy).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) ∧
    w.d.D ((mk_configured_data hν y N hy).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
      ((k : ℝ) * N) ^ 2 * ht pt + 2000 * ((k : ℝ) * N) ^ 2 *
        Real.log (2 * (Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)) : ℕ) * ((k : ℝ) * N)) := by
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 existence_special_eigenvector.1
  have nondegenerate_linear_form : ∀ v, matrix_from_fin3 (ν v) 0 0 * pt.1 + matrix_from_fin3 (ν v) 0 1 * pt.2 ≠ 0 := fun v => by
    have := existence_special_eigenvector.2 v
    simp only [matrix_from_fin3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    intro h
    apply this
    linarith
  let E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A k := additive_combinatorics_sieve.build_sl2_family (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
    (shear_rows_pairwise_independent hν) y N hy hf (Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)))
    (fun v => Finset.le_sup (f := fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v))) (Finset.mem_univ v))
  have hoff : E.twisted_all_steps_in_complement (int_pair_to_rat_pair pt) := additive_combinatorics_sieve.coprime_pair_in_kernel (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) hp nondegenerate_linear_form y N hy
  have hE : mk_configured_data hν y N hy = E.tomatrix_step_function_data_structure := rfl
  have h_matrix_eq : (E.total_rank_sum : ℝ) = k * N :=
    additive_combinatorics_sieve.degree_eq_kR (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y N hy
  have key := w.f_prime_additive.elliptic_height E pt hp hoff
  have hq : ((pt.1 : ℚ), (pt.2 : ℚ)) = int_pair_to_rat_pair pt := rfl
  rw [hE, hq, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hoff]
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure hf (int_pair_to_rat_pair pt), ?_⟩
  rw [h_matrix_eq] at key
  exact key

private theorem existence_of_good_approximation_approximation_bounds_3 {z r u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {G D e o : ℝ}
    (hr : IsRat w.d r G D) (h_log_deriv_eq : dist r z ≤ e) (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (u_ne_zero_3 : dist u z ≤ o) :
    ∃ y, w.A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (2 * R + 1) ∧ w.d.D y ≤ t * D ∧
      dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • z)) y ≤ 3 + 3 * (t * e) + 2 * (t * o) := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hs := additive_combinatorics_sieve.IsRat.isRat_smul hr t
  have hc := IsRat.is_rat_trunc w.f_prime_additive hs (R : ℝ≥0)
  set c := (t • r).is_rat_trunc (R : ℝ≥0) with h_c_def_4
  set m := |c.step_mean| with h_m_def
  have hcR : step_function_threshold_probabilistic_independence_bounds c R := by simpa using implies_approximation_bounds_3_3 (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (t • r) (R : ℝ≥0))
  have h_abs_m_eq : m ≤ R := (step_function_threshold_probabilistic_independence_bounds.ball_bounds hcR hm).2
  have hW : c.is_rat_of.bounded_support_step ((R : ℝ≥0) + m) := implies_approximation_bounds_3_2 hc.range
  obtain ⟨y, hfy, hensel_lift_result, h_d_eq_eval, hdy⟩ := entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments.approximation_with_height_control w.d hc.fin hW 1
  rw [one_smul] at hdy
  have hce : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ + 1 ≤ 2 * R + 1 := by
    have : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ ≤ 2 * R := by
      apply Nat.ceil_le.2
      push_cast
      linarith
    omega
  have hzr : dist (t • z) (t • r) ≤ t * e := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left h_log_deriv_eq t.2
  have hzu : dist (t • z) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left u_ne_zero_3 t.2
  have a1 : dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • z)) ((t • z).is_rat_trunc (R : ℝ≥0)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • z).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    rw [dist_comm]
    exact h1
  have a2 : dist ((t • z).is_rat_trunc (R : ℝ≥0)) c ≤ t * e := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • z) (t • r)
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hzr
  have pred_trace : (t • r).step_mean = 0 := hs.mean
  have a3 : dist c c.is_rat_of ≤ 2 * (t * e + t * o) := by
    rw [entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling.dist_eq_abs_val hm]
    have h1 := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm c (t • r)
    rw [pred_trace, sub_zero] at h1
    have h2 := step_function_structure_entropy_decomposition_determinant.dist_to_truncation_bound_orthogonal_pair_lattice_steps_3 (x := t • r) (scaling_approximation_bounds_3 ht hu)
    have h3 : dist (t • r) (t • u) ≤ t * e + t * o := by
      calc dist (t • r) (t • u) ≤ dist (t • r) (t • z) + dist (t • z) (t • u) := dist_triangle _ _ _
        _ ≤ t * e + t * o := by rw [dist_comm (t • r)]; linarith
    rw [dist_comm] at h1
    linarith
  have a_le_t_minus_invR_times_J_with_Q : dist c.is_rat_of y ≤ 2 := by rw [dist_comm]; exact hdy
  refine ⟨y, hfy, monotone_in_R_approximation_bounds_3 hensel_lift_result hce, ?_, ?_⟩
  · calc w.d.D y ≤ (1 : ℝ≥0) * w.d.D c.is_rat_of := h_d_eq_eval
      _ ≤ t * D := by simpa using hc.ht
  · have := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • z)) ((t • z).is_rat_trunc (R : ℝ≥0)) c y
    have := dist_triangle c c.is_rat_of y
    linarith

private theorem bound_on_scaled_D {k t G a N Hn h S D : ℝ} (from_membership : 1 ≤ k) (hka : k ≤ a) (haG : a ≤ G)
    (hG : 216010 ≤ G) (height_eq_one_when_in_ring : 1 ≤ t) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ 3 * G ^ 4) (h_hn_nonneg : 0 ≤ Hn) (term_odirzr : Hn ≤ 2 * G)
    (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hh : h ≤ a) (hS : S ≤ k * t * G ^ 20)
    (hD : D ≤ S + (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N))) :
    3 * ((k * t)⁻¹ * D) ≤ G ^ 30 := by
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_min_spec : 0 ≤ G := by linarith
  have transition_matrix_existence : 0 ≤ k := by linarith
  have iterate_lower_bound : 1 ≤ k * t := by nlinarith
  have h_kt_pos : 0 < k * t := by linarith
  have h_alg_map_mem : k ≤ G := hka.trans haG
  have h_maps_to_set : h ≤ G := hh.trans haG
  have k_n_nonneg : 0 ≤ k * N := mul_nonneg transition_matrix_existence valuation_bound_submodule_2
  have transition_bound : k * N ≤ 3 * G ^ 5 := by
    calc k * N ≤ G * (3 * G ^ 4) := mul_le_mul h_alg_map_mem hN valuation_bound_submodule_2 h_min_spec
      _ = 3 * G ^ 5 := by ring
  have h_kn_sq_bound : (k * N) ^ 2 ≤ 9 * G ^ 10 := by
    calc (k * N) ^ 2 ≤ (3 * G ^ 5) ^ 2 := pow_le_pow_left₀ k_n_nonneg transition_bound 2
      _ = 9 * G ^ 10 := by ring
  have hP1 : (k * N) ^ 2 * h ≤ 9 * G ^ 11 := by
    calc (k * N) ^ 2 * h ≤ (9 * G ^ 10) * G := mul_le_mul h_kn_sq_bound h_maps_to_set height_bound_with_discriminant_height_and_lattice_definitions (by positivity)
      _ = 9 * G ^ 11 := by ring
  have hP2 : 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 216000 * G ^ 16 := by
    have e1 : 2 * Hn * (k * N) ≤ 2 * (2 * G) * (3 * G ^ 5) :=
      mul_le_mul (by linarith) transition_bound k_n_nonneg (by positivity)
    calc 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 2000 * (9 * G ^ 10) * (2 * (2 * G) * (3 * G ^ 5)) := by
          gcongr
      _ = 216000 * G ^ 16 := by ring
  have h_pow_le_pow_5 : G ^ 11 ≤ G ^ 16 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_pow_bound_26 : 216009 * G ^ 16 ≤ G ^ 20 := by
    have : G ^ 20 = G ^ 4 * G ^ 16 := by ring
    have h4 : 216009 ≤ G ^ 4 := le_trans (by linarith) (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num : 4 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have power_inequality : 6 * G ^ 20 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 10 * G ^ 20 := by ring
    have eval_sum_result : 6 ≤ G ^ 10 := le_trans (by linarith) (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num : 10 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right eval_sum_result (by positivity)
  set P := (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) with h_p_def_3
  have hP0 : 0 ≤ P := by positivity
  have h_subset_span : P ≤ 216009 * G ^ 16 := by linarith
  have h_obtain_mid : D ≤ k * t * G ^ 20 + P := by linarith
  have h_degree_bound_13 : (k * t)⁻¹ * P ≤ P := by
    rw [inv_mul_le_iff₀ h_kt_pos]
    nlinarith
  have hfin : (k * t)⁻¹ * D ≤ 2 * G ^ 20 := by
    calc (k * t)⁻¹ * D ≤ (k * t)⁻¹ * (k * t * G ^ 20 + P) :=
          mul_le_mul_of_nonneg_left h_obtain_mid (inv_nonneg.2 h_kt_pos.le)
      _ = G ^ 20 + (k * t)⁻¹ * P := by field_simp
      _ ≤ 2 * G ^ 20 := by linarith
  linarith


theorem smul_bound_step_function_approximation_bounds {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_length_bound_2 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (log_height_upper_bound_height_bounds_and_monotonicity : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (g_le_t : (t : ℝ) ≤ sc.G) (R : ℕ) (h_smul_collinear : (R : ℝ) ≤ sc.G ^ 4)
    (z : Fin k → approximation_data_field_sieve_construction w Γ) {o : ℝ} (ho : ∀ v, approximable_by_ball (z v) (R / t) o)
    (hz : ∀ v, matrix_word_data.shift_invariance_bounds (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) :
    matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul 3 (to_multilinear_map hν pt t R z)) (sc.G ^ 4) (sc.G ^ 30) (3 * (3 * o + 20 / sc.T)) := by
  classical
  intro X hX
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  obtain ⟨field_descent_to_polynomial, -, -⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  have analytic_approx : (216010 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (216010 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 6 ≤ 5000))) field_descent_to_polynomial
  clear field_descent_to_polynomial
  have transition_matrix_existence : 0 < k := by omega
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast transition_matrix_existence
  have log_bound_32 : (0 : ℝ) < (t : ℝ) := by linarith
  have height_of_finite_family_nonneg : (0 : ℝ≥0) < t := by exact_mod_cast log_bound_32
  choose r hr h_log_deriv_eq using fun v => hz v X hX
  choose u hu u_ne_zero_3 using fun v => ho v X hX
  have h_o_nonneg : 0 ≤ o := le_trans dist_nonneg (u_ne_zero_3 ⟨0, transition_matrix_existence⟩)
  choose y hfy hensel_lift_result h_d_eq_eval hdy using fun v => existence_of_good_approximation_approximation_bounds_3 height_of_finite_family_nonneg (hr v) (h_log_deriv_eq v) (hu v) (u_ne_zero_3 v)
  obtain ⟨evaluate_at_onepoint, h_finite_dim⟩ := approximation_degree_and_height_bound hν existence_special_eigenvector y (2 * R + 1) hensel_lift_result hfy
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    obtain ⟨hg, -⟩ := existence_special_eigenvector
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D', hD'⟩ : ∃ D', D' = mk_configured_data hν y (2 * R + 1) hensel_lift_result := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = construct_approximating_family hν t R z X := ⟨_, rfl⟩
  rw [← hD'] at evaluate_at_onepoint h_finite_dim
  have h_mem_filter_4 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) D'.total_rank_sum := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity D' zero_character_bounded_denominator
  have h_matrix_eq : (D'.total_rank_sum : ℝ) = k * ((2 * R + 1 : ℕ) : ℝ) := by
    rw [hD']
    exact additive_combinatorics_sieve.degree_eq_kR (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y _ hensel_lift_result
  have spectrum_map_composition_2 := IsRat.is_rat_of w.f_prime_additive evaluate_at_onepoint (additive_combinatorics_sieve.integrality_transfer h_mem_filter_4)
  have zmod_two_2 := additive_combinatorics_sieve.IsRat.isRat_smul spectrum_map_composition_2 (((k : ℝ≥0) * t)⁻¹)
  have ext_2 := additive_combinatorics_sieve.IsRat.isRat_smul zmod_two_2 3
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hcoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  have h_kt_pos : (0 : ℝ) < k * t := mul_pos h_k_le_d log_bound_32
  have hG : (216010 : ℝ) ≤ sc.G := by linarith
  have h_implication : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨_, ext_2.mono ?_ ?_, ?_⟩
  · rw [hcoe, h3]
    have h_sieve_weight_2 : |(D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).step_mean| ≤ D'.total_rank_sum :=
      (step_function_threshold_probabilistic_independence_bounds.ball_bounds (additive_combinatorics_sieve.integrality_transfer h_mem_filter_4) hm).2
    have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc 3 * (((k : ℝ) * t)⁻¹ * ((D'.total_rank_sum : ℝ) + |(D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).step_mean|))
        ≤ 3 * (((k : ℝ) * t)⁻¹ * (2 * (k * (2 * R + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 h_kt_pos.le)
          rw [h_matrix_eq] at h_sieve_weight_2 ⊢
          push_cast at h_sieve_weight_2 ⊢
          linarith
      _ = 6 * (2 * R + 1) / t := by field_simp; ring
      _ ≤ sc.G ^ 4 := by
          rw [div_le_iff₀ log_bound_32]
          have : sc.G ^ 4 * 18 ≤ sc.G ^ 4 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [hcoe, h3]
    set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha
    have h_18 : a ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have haG : a ≤ sc.G := by linarith
    have hsup : ((Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)) : ℕ) : ℝ) ≤ 2 * sc.G := by
      obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
        ⟨⟨0, transition_matrix_existence⟩, Finset.mem_univ _⟩ fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v))
      rw [boolean_component_weight]
      have h1 : ((matrix_max_abs_entry (matrix_from_fin3 (ν v)) : ℕ) : ℝ) ≤ ((1 + (ν v).natAbs : ℕ) : ℝ) := by
        exact_mod_cast bound_approximation_bounds_3 (ν v)
      have h2 : (((ν v).natAbs : ℕ) : ℝ) = |(ν v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast at h1
      rw [h2] at h1
      have := log_height_upper_bound_height_bounds_and_monotonicity.1 v
      linarith
    have ht_nonneg : 0 ≤ ht pt := by unfold ht; exact Real.log_natCast_nonneg _
    have h_ht_le_a : ht pt ≤ a := by
      unfold ht
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
      have h1 : (((pt.1).natAbs : ℕ) : ℝ) = |(pt.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (((pt.2).natAbs : ℕ) : ℝ) = |(pt.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [Nat.cast_max, h1, h2]
      exact max_le log_height_upper_bound_height_bounds_and_monotonicity.2.1 log_height_upper_bound_height_bounds_and_monotonicity.2.2
    have hS : ∑ v, w.d.D (y v) ≤ k * t * sc.G ^ 20 := by
      calc ∑ v, w.d.D (y v) ≤ ∑ _v : Fin k, (t : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_d_eq_eval v
        _ = k * t * sc.G ^ 20 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN : (((2 * R + 1 : ℕ) : ℕ) : ℝ) ≤ 3 * sc.G ^ 4 := by push_cast; linarith
    have nonvanishing_log_representation : Real.log (2 * ((Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) ≤ 2 * ((Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := Real.log_le_self (by positivity)
    have local_cont_diff_congruence_2 : w.d.D (D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 * ht pt + 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 *
        (2 * ((Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)) : ℕ) : ℝ) * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) := by
      refine h_finite_dim.trans ?_
      have : 0 ≤ 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      nlinarith
    exact bound_on_scaled_D (by exact_mod_cast (by omega : 1 ≤ k)) h_length_bound_2 haG hG (by linarith) (Nat.cast_nonneg _) hN
      (Nat.cast_nonneg _) hsup ht_nonneg h_ht_le_a hS local_cont_diff_congruence_2
  · have hY : (approximation_data_field_sieve_construction.smul 3 (to_multilinear_map hν pt t R z)).Y X =
        (3 : ℝ≥0) • (((k : ℝ≥0) * t)⁻¹ • (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of) := by
      rw [hD]; rfl
    have hgg : D'.g = D.g := by rw [hD', hD]; rfl
    have d_prime_z_eq_truncate : ∀ v, D'.z v = y v := fun v => by rw [hD']; rfl
    have h_fixed_point_3 : ∀ v, D.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
    have moller_column_decomposition := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D' D hgg _ zero_character_bounded_denominator
    have modular_difference_expression_derivative : ∑ v, dist (D'.z v) (D.z v) ≤ k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
      calc _ ≤ ∑ _v : Fin k, (3 + 3 * ((t : ℝ) * (1 / sc.T)) + 2 * ((t : ℝ) * o)) :=
            Finset.sum_le_sum fun v _ => by rw [d_prime_z_eq_truncate, h_fixed_point_3, dist_comm]; exact hdy v
        _ = k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_poly_expr := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm (D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
    rw [hY, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, hcoe, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
    have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
    have e1 : ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) = 3 / t + 3 / sc.T + 2 * o := by
      field_simp
    have e2 : (3 : ℝ) / t ≤ 3 / sc.T := div_le_div_of_nonneg_left (by norm_num) valuation_subring_integral htT
    have eval_rename_sum_inr_eq_aeval_map : (0 : ℝ) ≤ 1 / sc.T := by positivity
    calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) :=
          mul_le_mul_of_nonneg_left (h_poly_expr.trans (moller_column_decomposition.trans modular_difference_expression_derivative)) (inv_nonneg.2 h_kt_pos.le)
      _ ≤ 3 * o + 20 / sc.T := by
          rw [e1]
          have : (3 : ℝ) / sc.T + 3 / sc.T ≤ 20 / sc.T := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le
          linarith


end spectral_character_approximation.normalization_structure.step_function_approximation_bounds
