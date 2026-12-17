module
public import Proofs.binomial_approximation_data
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem counting_bound_polynomial {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l)
    (hR : (R : ℝ) ≤ l) : error_term_polynomial C k R k ≤ 4 * C * l ^ 6 := by
  have N₁ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have N₂ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have L₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by linarith)
  have L₂ : Real.log (2 * k * R) ≤ 2 * l ^ 2 :=
    (Real.log_le_self (by positivity)).trans
      (by nlinarith [mul_le_mul hk hR (by positivity) (by linarith)])
  have T₁ : C * k ^ 3 * R ^ 2 * Real.log (2 * k) ≤ C * l ^ 3 * l ^ 2 * (2 * l) := by gcongr
  have T₂ : C * (k * R) ^ 2 * Real.log (2 * k * R) ≤ C * (l * l) ^ 2 * (2 * l ^ 2) := by gcongr
  unfold error_term_polynomial
  linarith

theorem diagram_rational_point_property {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) : E.twisted_all_steps_in_complement (int_pair_to_rat_pair (Q, 1)) := by
  have h := nonvanishing_linear_form_on_data E.tomatrix_step_function_data_structure (fun v => (E.cast v).trans (congrArg _ (hg v))) (Q := Q)
    fun v => by exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)
  simpa [int_pair_to_rat_pair] using h

theorem depth_bound_elstructure (hA : good_curve_structure d C) {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hR : ∀ v, E.R v = R) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.support_pair (int_pair_to_rat_pair (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_from_origin (E.support_pair (int_pair_to_rat_pair (Q, 1))).is_rat_of *
        (∑ v, norm_from_origin (E.z v).is_rat_of - norm_from_origin (E.support_pair (int_pair_to_rat_pair (Q, 1))).is_rat_of)) + (k + 1) * error_term_polynomial C k R E.H := by
  have h_approx_bound_24 : ht ((Q : ℤ), 1) = Real.log Q := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, max_eq_left hQ]
  have hmax : ∀ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v ((Q : ℤ), 1) : ℝ)|) 0 = 0 := fun v => by
    refine max_eq_right ?_
    rw [h_approx_bound_24, sub_nonpos]
    exact Real.log_le_log (Nat.cast_pos.2 hQ) (le_abs.2 (Or.inl (by simp [matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.u, hg])))
  obtain ⟨h₁, h₂, -⟩ := hA.elliptic_height_decomp E R ((Q : ℤ), 1) (matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv A) hR isCoprime_one_right
    (diagram_rational_point_property E hg hQ) (by simp [matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv])
  simp only [hmax, Finset.sum_const_zero, mul_zero, sub_zero, d.trivial_equals_D] at h₁
  rw [h_approx_bound_24] at h₁ h₂
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₂ v
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  simp at hs
  nlinarith [hs, h₁]

theorem depth_bound_eventually (hA : good_curve_structure d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity,
    ∀ {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (R Q : ℕ), 1 ≤ Q → (∀ v, E.R v = R) →
    (∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.support_pair (int_pair_to_rat_pair (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_from_origin (E.support_pair (int_pair_to_rat_pair (Q, 1))).is_rat_of *
        (∑ v, norm_from_origin (E.z v).is_rat_of - norm_from_origin (E.support_pair (int_pair_to_rat_pair (Q, 1))).is_rat_of)) + s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [lam_eventually_ge_const (max 1 (8 * C))] with s hs k E R Q hQ hR hg hH hk radius_bound
  have hC := hA.nonneg
  have hlc : 1 ≤ s.lam ^ c := one_le_pow₀ ((le_max_left _ _).trans hs)
  have e := depth_bound_elstructure hA E hQ hR hg
  rw [hH] at e
  have b := mul_le_mul_of_nonneg_left (counting_bound_polynomial hC hlc hk radius_bound) (by positivity : (0 : ℝ) ≤ k + 1)
  have c₁ : ((k : ℝ) + 1) * (4 * C * (s.lam ^ c) ^ 6) ≤ 8 * C * (s.lam ^ c) ^ 7 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * s.lam ^ c)
      (by positivity : (0 : ℝ) ≤ 4 * (s.lam ^ c) ^ 6)
    nlinarith
  have c₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs)
    (pow_nonneg (by linarith) 7 : 0 ≤ (s.lam ^ c) ^ 7)
  linarith [show s.lam ^ (7 * c + 1) = s.lam * (s.lam ^ c) ^ 7 by ring]

def mk_elstructure_from_family {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.finite_step_range_condition (z v))
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k where
  tomatrix_step_function_data_structure := mk_configured_data (fun v w h => by simpa [slope_at_prime, Fin.ext_iff] using h) z R hz
  parameterized_level_map v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include h₀

theorem nondivisibility_ae (C₁ : ℝ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
    Real.log Q ≤ C₁ * s.J →
    weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_J_pow_nine_le h₀, u_eventually_positive_approximate_embedding_pairing, J_eventually_ge_const (2 * (|C₁| + 1))]
    with s hn ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_3⟩ left_kernel_of_one_minus_eps k Q hQ hk nonvanishing_log_representation
  have hl : 0 < s.lam := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : 2 * (|C₁| * s.J + s.lam) * s.lam ^ 2 ≤ prime_count_in_interval C₀ s.J := by
    have j_squared_eq_neg_one : 0 ≤ s.J := by linarith
    have h3 : (2 * (|C₁| + 1)) * s.J ^ 3 ≤ s.J * s.J ^ 8 :=
      mul_le_mul left_kernel_of_one_minus_eps (pow_le_pow_right₀ (by linarith [abs_nonneg C₁]) (by norm_num))
        (by positivity) j_squared_eq_neg_one
    have a := mul_le_mul (by linarith : |C₁| * s.J + s.lam ≤ |C₁| * s.J + s.J)
      (pow_le_pow_left₀ hl.le h_compat_3 2) (by positivity) (by nlinarith [abs_nonneg C₁])
    linarith
  refine (weight_exception_sum_bound.dense_finite_intersection_almost_every_prime_density fun v : Fin k => weight_exception_sum_bound.dense_non_divisibility (ε := s.sc_inv_lam_pow_c 2) (by omega) ?_).mono ?_
    fun _ => id
  · have boolean_component_weight : ((v : ℕ) : ℝ) + 1 ≤ s.lam := le_trans (by exact_mod_cast v.2) hk
    have h1 : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log (Q * ((v : ℕ) + 1)) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by positivity)
    rw [Sc.sc_inv_lam_pow_c, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : 0 ≤ s.J)]
  · rw [Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c, pow_one]
    calc (k : ℝ) * s.lam⁻¹ ^ 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by gcongr
      _ = s.lam⁻¹ := by field_simp

include hA
theorem existence_of_good_approximation_approximation_bounds_3 : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ),
    IsRat d y₁ (s.t + 1) D₁ → IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
      ∃ (z : A.M.F) (R : ℕ), A.finite_step_range_condition z ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.step_mean| ≤ 2 ∧ d.D z ≤ lo s.sc_v_eq_inv_log_j_sq s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => ∀ a b, dist (A.field_map p.1 z) (epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam • (a ⊞₂ b)) ≤
        lo s.sc_v_eq_inv_log_j_sq s.lam * (dist (A.field_map p.1 y₁) a + dist (A.field_map p.1 y₂) b) + 3 := by
  obtain ⟨C', box⟩ := binary_sum_rational_existence hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [box, eventually_sieve_approximation_bounds_2, lam_dominates_const_times_t_pow 8 1, t_eventually_ge_const 2] with s box hw hl ht y₁ y₂ D₁ D₂ h₁ h₂ obtain_extra_2 d_bound
  rw [pow_one] at hl
  have hlo : 0 ≤ lo s.sc_v_eq_inv_log_j_sq s.lam := by linarith [hw.lower_endpoint_bound]
  have h_coe_to_nnreal_2 : ((epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam : ℝ≥0) : ℝ) = lo s.sc_v_eq_inv_log_j_sq s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, h_partial_choice, -, density_zero_filter⟩ := box y₁ y₂ _ _ D₁ D₂ h₁ h₂ (by rw [pow_one]; linarith)
    (by rw [pow_one]; linarith) obtain_extra_2 d_bound
  have hs := h_partial_choice.smul hA (epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam)
  rw [h_coe_to_nnreal_2] at hs
  set ρ := ⌈lo s.sc_v_eq_inv_log_j_sq s.lam * (s.t + 1 + (s.t + 1) + 1)⌉₊ + 2 with hρ
  have h_q_pow_le_rho : 0 ≤ lo s.sc_v_eq_inv_log_j_sq s.lam * (s.t + 1 + (s.t + 1) + 1) := by positivity
  obtain ⟨z, fin, eta_decay_rate, hD, Z_satisfies_relation, mean⟩ := hs.quantize_step hA (R' := ρ) one_pos (by
    rw [hρ]; push_cast; linarith [Nat.le_ceil (lo s.sc_v_eq_inv_log_j_sq s.lam * (s.t + 1 + (s.t + 1) + 1))])
  refine ⟨z, ρ, fin, bounded_at_one_iff.1 eta_decay_rate, ?_, by linarith, hD,
    density_zero_filter.mono le_rfl fun p hp a b => ?_⟩
  · have hc := Nat.ceil_lt_add_one h_q_pow_le_rho
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    rw [hρ]
    push_cast
    nlinarith
  · have e₂ : dist (A.field_map p.1 (epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam • w)) (epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam • (a ⊞₂ b)) ≤
        lo s.sc_v_eq_inv_log_j_sq s.lam * (s.sc_inv_lam_pow_c 1 + (dist (A.field_map p.1 y₁) a + dist (A.field_map p.1 y₂) b)) := by
      rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.dist_smul_nnreal, h_coe_to_nnreal_2]
      exact mul_le_mul_of_nonneg_left
        ((dist_triangle _ _ _).trans (add_le_add hp (op_lipschitz _ _ _ _))) hlo
    have e₃ : lo s.sc_v_eq_inv_log_j_sq s.lam * s.sc_inv_lam_pow_c 1 ≤ 1 := by
      rw [Sc.sc_inv_lam_pow_c, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    linarith [restriction_is_contraction p.1 z (epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam • w),
      dist_triangle (A.field_map p.1 z) (A.field_map p.1 (epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam • w)) (epsilon_bound_lo s.sc_v_eq_inv_log_j_sq s.lam • (a ⊞₂ b))]

theorem distance_bound_elstructure (C₁ : ℝ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) {k : ℕ} (z : Fin k → A.M.F)
    (R Q : ℕ) hf hz, 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J →
    ∑ v, d.D (z v) ≤ s.J ^ 4 →
    weight_exception_sum_bound (2 * s.sc_inv_lam_pow_c 1) fun p => ∀ x, dist (A.field_map p.1 ((mk_elstructure_from_family z R hf hz).support_pair (int_pair_to_rat_pair (Q, 1))))
      ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (slope_at_prime k) x Q)) ≤ ∑ v, dist (A.field_map p.1 (z v)) ((𝒮 p).core_morphism_map (x v)) + 1 := by
  filter_upwards [elliptic_curve_point_approximation_probabilistic_independence_bounds_5 hA h₀ 5, nondivisibility_ae h₀ C₁, u_eventually_positive_approximate_embedding_pairing, eventually_positive_antitone_sequences_probabilistic_independence_bounds] with
    s fib nd ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_3⟩ ⟨_, _, h_equivariant_submodule, main_result_hypothesis⟩ 𝒮 k z R Q hf hz hQ hk hR nonvanishing_log_representation hD
  set E := mk_elstructure_from_family z R hf hz
  have hl : 2 ≤ s.lam := by linarith
  have h_matrix_eq : (E.total_rank_sum : ℝ) = k * R := by simp [E, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, mk_elstructure_from_family, mk_configured_data]
  have hH : E.H = k := rfl
  have h_k_le_d : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := mul_le_mul hk hR (by positivity) (by positivity)
  have h_norm_bound_22 : s.lam * s.lam ^ 2 * (2 * s.lam) ≤ s.lam ^ 5 := by
    nlinarith [pow_pos (by linarith : 0 < s.lam) 4]
  have imaginary_part_lower : Real.log (2 * E.H * E.total_rank_sum) ≤ s.lam ^ 5 := by
    rw [h_matrix_eq, hH]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  have t1 : s.sc_inv_lam_pow_c 1 ≤ 1 := by rw [Sc.sc_inv_lam_pow_c, pow_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have height_decrease_and_nor_bound_conclusion := main_result_hypothesis (by norm_num : 1 ≤ 5)
  refine ((fib E (by rw [h_matrix_eq]; nlinarith) imaginary_part_lower hD).and_complexity (nd k Q hQ hk nonvanishing_log_representation)).mono (by linarith)
    fun p hp x => ?_
  obtain ⟨hp₁, hp₂⟩ := hp
  have hkp : k ≤ p.1.1 := by
    exact_mod_cast hk.trans (h_compat_3.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  let E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res p.1).M k :=
    mk_configured_data (fin_to_rat_injective _ p.1.1 hkp) (fun v => A.field_map p.1 (z v)) R
      fun v => matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 _ (hz v)
  have off : E'.twisted_all_steps_in_complement (((Q : ℤ) : _), ((1 : ℤ) : _)) :=
    nonvanishing_linear_form_on_data E' (fun _ => rfl) fun v h => hp₂ v ((CharP.intCast_eq_zero_iff _ p.1.1 _).1 h)
  have d₁ := hp₁ E' ⟨fun _ => rfl, fun _ => rfl, rfl⟩ ((Q : ℤ), 1) off
  dsimp only at d₁
  have d₂ : dist (E'.support_pair ((Q : ℤ), (1 : ℤ))) ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (slope_at_prime k) x Q)) ≤
      ∑ v, dist (A.field_map p.1 (z v)) ((𝒮 p).core_morphism_map (x v)) :=
    projection_distance_contraction (𝒮 p) hkp E' (fun _ => rfl) off x
  linarith [dist_triangle (A.field_map p.1 (E.support_pair (int_pair_to_rat_pair ((Q : ℤ), 1)))) (E'.support_pair ((Q : ℤ), (1 : ℤ)))
    ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (slope_at_prime k) x Q))]

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
