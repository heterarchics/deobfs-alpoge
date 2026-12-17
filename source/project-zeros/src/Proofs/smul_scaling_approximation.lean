module
public import Proofs.sieve_approximation_estimate
public import Proofs.approximate_linear_combination
public import Proofs.cone_divergence_independence
public import Proofs.multi_point_approximation
public import Proofs.entropy_distance_bounds_4
public import Proofs.sl2_approximation
public import Proofs.step_projection_volume
public import Proofs.step_function_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.rational_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem smul_scaling_rational_approximation_bounds_3 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {x : w.A.M.F} {R D e : ℝ} (h : w.approximation_sequence x R D e) (c : ℝ≥0) :
    w.approximation_sequence (c • x) (c * R) (c * D) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, IsRat.smul w.f_prime_additive hy c, ?_⟩
  rw [normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left hd c.2

theorem sum_bound_rational_approximation_bounds_3_2 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] (x : σ → w.A.M.F) (c : σ → ℝ≥0)
    (K : ℝ≥0) (hK : 1 ≤ K) (hc : ∀ i, c i ≤ K) (ω : prime_weight_structure) {G e₀ : ℝ} (hG : 1 ≤ G) (he₀ : 0 < e₀)
    (contrapositive_vanishing_witt_vector : (K : ℝ) * e₀ ≤ 1) (hx0 : ∀ i, (x i).step_mean = 0) (hx : ∀ i, w.approximation_sequence (x i) G G e₀)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀))) / 1 ^ 3 ≤ ω.Λ) :
    w.approximation_sequence (span_of_finset_pairwise Finset.univ fun i => c i • x i)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  have hK0 : (0 : ℝ≥0) < K := lt_of_lt_of_le one_pos hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcx : (fun i => c i • x i) = fun i => (c i / K) • (K • x i) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hK0.ne']
  rw [hcx]
  refine (additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximate_linear_combination_bound w Finset.univ (N := Fintype.card σ + 1) (by simp) (by omega)
    (fun i => K • x i) (fun i => c i / K) ω (R₀ := K * G) (B₀ := K * G) (e₀ := K * e₀) (e₁ := 1)
    (fun i _ => by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx0 i, mul_zero])
    (fun i _ => smul_scaling_rational_approximation_bounds_3 (hx i) K)
    (fun i _ => by rw [div_le_one hK0]; exact hc i)
    (by nlinarith) (by positivity) (by positivity) contrapositive_vanishing_witt_vector one_pos rfl hΛ).1

theorem sum_bound_rational_approximation_bounds_3_3 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) a) (c : σ → ℝ≥0) (K : ℝ≥0) (hK : 1 ≤ K)
    (hc : ∀ i, c i ≤ K) {e₀ : ℝ} (he₀ : 0 < e₀) (hee : sc.e ≤ e₀) (contrapositive_vanishing_witt_vector : (K : ℝ) * e₀ ≤ 1)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀))) / 1 ^ 3 ≤ sc.ω.Λ) :
    matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (c α) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  intro X hX
  have h_analytic_at : ∀ α, uniform_random_variable (fun o => X o α) := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => X o α) hX
  have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  exact sum_bound_rational_approximation_bounds_3_2 (fun α => (J α).Y fun o => X o α) c K hK hc sc.ω hG he₀ contrapositive_vanishing_witt_vector
    (fun α => (J α).mean _ (h_analytic_at α)) (fun α => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w ((J α).approx _ (h_analytic_at α)) le_rfl le_rfl hee) hΛ

open entropy_decomposition_determinant.matrix_step_filtration_foundations in
theorem exists_constant_D_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (shifted_argument : Fin 3 → w.A.M.F) (R₀ : ℕ)
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) R₀), (∀ v, w.A.finite_step_range_condition (shifted_argument v)) → 1 ≤ R₀ →
    w.d.D ((matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument R₀ hz).mk_step_function_data.support_pair ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
      ∑ v, w.d.D (shifted_argument v) + C * (R₀ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.distance_bound_general_radius
  refine ⟨45 * max C 0, by positivity, fun w shifted_argument R₀ hz hfin hR => ?_⟩
  let E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A 3 := additive_combinatorics_sieve.build_sl2_family (fun v => matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v))
    (fun v => matrix_word_data.shear_matrix_det_one _) (matrix_word_data.shear_rows_pairwise_independent fin3_embedding_injective) shifted_argument R₀ hz hfin
    (Finset.univ.sup fun v => matrix_max_abs_entry (matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v)))
    (fun v => Finset.le_sup (f := fun v => matrix_max_abs_entry (matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v)))
      (Finset.mem_univ v))
  have hoff : E.twisted_all_steps_in_complement ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [diag_action_eq_linear_form E.tomatrix_step_function_data_structure (fun v => E.cast v)]
    simp [matrix_linear_form_apply, E, additive_combinatorics_sieve.build_sl2_family, matrix_word_data.matrix_from_fin3]
  have key := hC w.A w.d 3 E ![0, 1, 2] 2 R₀ (by norm_num) fin3_embedding_injective (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hR
  have hE : matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument R₀ hz = E.tomatrix_step_function_data_structure := rfl
  simp only [Int.cast_one, Int.cast_zero]
  rw [hE, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hoff]
  have hn : ∀ v, norm_from_origin (E.z v) ≤ R₀ := fun v =>
    lattice_element_bounds_and_evaluations.bound_implies_norm_leq w.A.mass (by positivity) (additive_combinatorics_sieve.integrality_transfer (hz v))
  have hS2 : ∑ v, norm_from_origin (E.z v) ^ 2 ≤ 3 * (R₀ : ℝ) ^ 2 := by
    calc ∑ v, norm_from_origin (E.z v) ^ 2 ≤ ∑ _v : Fin 3, (R₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (hn v) 2
      _ = 3 * (R₀ : ℝ) ^ 2 := by simp
  have hS0 : 0 ≤ ∑ v, norm_from_origin (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR
  have log_4_le_3 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢
    linarith
  have h_log_nonneg_41 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have h_log_bound_91 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 6 * R₀ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((3 : ℕ) : ℝ) * R₀ by positivity)
    norm_num at this ⊢
    linarith
  have h_tower : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; nlinarith)
  have valuation_compat_3 : 0 ≤ max C 0 := le_max_right _ _
  have t1 : C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2 ≤
      max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
    calc C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2
        ≤ max C 0 * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
          push_cast
          gcongr
          have := log_4_le_3
          norm_num at this ⊢
          linarith
  have t2 : C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤
      max C 0 * 3 * R₀ * (6 * R₀) := by
    calc C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀)
        ≤ max C 0 * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * R₀ * (6 * R₀) := by
          push_cast
          gcongr
          simpa using h_log_bound_91
  have hsum : ∑ v, w.d.D (E.z v) = ∑ v, w.d.D (shifted_argument v) := rfl
  have F_a_relation := key
  rw [hsum] at F_a_relation
  change w.d.D (E.support_pair (1, 0)) ≤ _
  nlinarith [F_a_relation, t1, t2]

theorem parameter_inequalities_rational_approximation_bounds_3 {A T G N K : ℝ} (hA : 100 ≤ A) (h_transpose_eq : A ^ 40 ≤ T) (h_ideal_gen_prop : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * A ^ 2) (hK1 : 1 ≤ K) (hK : K ≤ A) :
    K * (T ^ 2)⁻¹ ≤ 1 ∧ N * (K * G + 2) ≤ G ^ 2 / 100 ∧
      N * (K * G) + 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        G ^ 8 ∧
      8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹))) / 1 ^ 3 ≤ G ^ 14 ∧
      100 * A * N * (K * (T ^ 2)⁻¹) ≤ 1 / T ∧
      0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have integral_sq_bound : ∀ k : ℕ, k ≤ 40 → A ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hA1 hk).trans h_transpose_eq
  have h_a_pow_bound := integral_sq_bound 6 (by norm_num)
  have ideal_to_etale := integral_sq_bound 5 (by norm_num)
  have coeff_map_2 := integral_sq_bound 3 (by norm_num)
  have hA2 : A ^ 2 ≥ 10000 := by nlinarith
  have h_sc_lower_bound : 100 ≤ T := le_trans (by nlinarith [integral_sq_bound 1 (by norm_num)]) (integral_sq_bound 1 (by norm_num))
  have valuation_subring_integral : 0 < T := by linarith
  have h_scale_lower : 100 ≤ G := by linarith
  have h_min_spec : 0 < G := by linarith
  have hKG : K ≤ G := by nlinarith [integral_sq_bound 1 (by norm_num)]
  have n_le_a3 : N ≤ A ^ 3 := by nlinarith
  have three_n_le_gn : N ≤ G := by linarith
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hS : N * (K * G + 2) ≤ G ^ 2 / 100 := by
    have h1 : K * G + 2 ≤ 2 * A * G := by nlinarith
    have h2 : N * (K * G + 2) ≤ 3 * A ^ 2 * (2 * A * G) :=
      mul_le_mul hN h1 (by positivity) (by positivity)
    have ten_pow_le_a : 0 < A ^ 3 := pow_pos (by linarith) 3
    have h3 : 600 * A ^ 3 ≤ A ^ 5 := by
      have : A ^ 5 = A ^ 2 * A ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) ten_pow_le_a.le
    have h4 : A ^ 5 ≤ G := ideal_to_etale.trans h_ideal_gen_prop
    have h5 : 600 * A ^ 3 * G ≤ G * G := mul_le_mul_of_nonneg_right (h3.trans h4) h_min_spec.le
    have reduction_coordinate_height_dichotomy : 3 * A ^ 2 * (2 * A * G) = 6 * A ^ 3 * G := by ring
    rw [reduction_coordinate_height_dichotomy] at h2
    have h7 : G ^ 2 / 100 = G * G / 100 := by ring
    rw [h7, le_div_iff₀ (by norm_num)]
    nlinarith
  have hS0 : 0 < N * (K * G + 2) := by positivity
  have nonvanishing_log_representation : Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 4 := by
    have hx : 0 < 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) := by positivity
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    have he : 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) = 2 * (N * (K * G + 2)) * T ^ 2 / K := by
      field_simp
    rw [he, sub_le_iff_le_add, div_le_iff₀ hK0]
    have iterated_tower_bounds_2 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
    have : 2 * (N * (K * G + 2)) * T ^ 2 ≤ 2 * (G ^ 2 / 100) * G ^ 2 := by gcongr
    nlinarith [pow_pos h_min_spec 4]
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : K * (T ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    have prime_ideal_nonneg : 0 ≤ K * G := by positivity
    have h2 : 1 * (K * G + 2) ≤ N * (K * G + 2) := mul_le_mul_of_nonneg_right hN1 (by linarith)
    linarith
  have hH : N * (K * G) + 2000 * N * (N * (K * G + 2)) *
      Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 8 := by
    have h1 : N * (K * G) ≤ G ^ 3 := by
      calc N * (K * G) ≤ G * (G * G) := by gcongr
        _ = G ^ 3 := by ring
    have h2 : 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        2000 * G * (G ^ 2 / 100) * G ^ 4 := by gcongr
    have h3 : G ^ 3 + 2000 * G * (G ^ 2 / 100) * G ^ 4 ≤ G ^ 8 := by
      have e1 : 2000 * G * (G ^ 2 / 100) * G ^ 4 = 20 * G ^ 7 := by ring
      have e2 : G ^ 8 = G * G ^ 7 := by ring
      have h_fact_dvd : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have z_sub_x_ne_zero : 100 * G ^ 7 ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right h_scale_lower (by positivity)
      have h_sub_ne_zero : 0 ≤ G ^ 7 := by positivity
      rw [e1, e2]
      linarith
    linarith
  refine ⟨?_, hS, hH, ?_, ?_, h_log_nonneg_59⟩
  · rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have h_scaled_bound_8 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ valuation_bound_submodule_2.le three_n_le_gn 3
    have h_alg_indep_apply : 0 ≤ N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by positivity
    rw [one_pow, div_one]
    calc 8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
          Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)))
        ≤ 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 := by gcongr
      _ ≤ G ^ 14 := by
          have e1 : 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 = 8 / 100 * G ^ 13 := by ring
          have e2 : G ^ 14 = G * G ^ 13 := by ring
          have z_sub_x_ne_zero : 100 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right h_scale_lower (by positivity)
          have : 0 ≤ G ^ 13 := by positivity
          rw [e1, e2]
          linarith
  · have h1 : 100 * A * N * K ≤ 300 * A ^ 4 := by
      have : 100 * A * N * K ≤ 100 * A * (3 * A ^ 2) * A := by gcongr
      have e : 100 * A * (3 * A ^ 2) * A = 300 * A ^ 4 := by ring
      linarith
    have h2 : 300 * A ^ 4 ≤ T := by
      have e : A ^ 6 = A ^ 2 * A ^ 4 := by ring
      have h : 300 * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 100 * A * N * (K * (T ^ 2)⁻¹) = (100 * A * N * K) * (T ^ 2)⁻¹ := by ring
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / T := by
          rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ valuation_subring_integral.ne', one_mul, one_div]

end spectral_character_approximation.rational_approximation_bounds
