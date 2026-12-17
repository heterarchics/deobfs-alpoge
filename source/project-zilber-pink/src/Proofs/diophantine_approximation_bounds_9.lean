module
public import Proofs.binomial_approximation_data
public import Proofs.schanuel_growth_parameters
public import Proofs.sqrt_eventually_bounds
public import Proofs.elstructure_depth_bound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.bounded_height_framework.schanuel_constants_2.depth_bound_eventually (hA : good_curve_structure d C) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.box_sum_over_finite_set (imag_det_def (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (Q, 1))).is_rat_of * (∑ v, p_adic_norm_formula (E.z v).is_rat_of - p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (Q, 1))).is_rat_of)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_c_le_lam (8 * C) (bounded_height_framework.schanuel_constants_2.eight_x_le_threshold_T C),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (depth_bound_elstructure hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ error_term_polynomial C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold error_term_polynomial
    positivity
  calc (k + 1) * error_term_polynomial C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact counting_bound_polynomial hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.coprimality_eventually_sieve_approximation_bounds_2_3 (C₁ : ℝ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C₁ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p : product_dimension_structure C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_J9_le h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J (2 * C₁ + 2) (bounded_height_framework.schanuel_constants_2.two_x_plus_two_le_T C₁),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J] with s hn hC h2 ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ k Q hQ hk nonvanishing_log_representation
  have hl : 0 < s.lam := by linarith
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, weight_exception_sum_bound (s.sc_inv_lam_pow_c 2) fun p : product_dimension_structure C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine weight_exception_sum_bound.dense_non_divisibility (by omega) ?_
    have boolean_component_weight : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_compat_2)
    have cons_le_sum_pairs : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.sc_inv_lam_pow_c 2 * s.J ^ 9 := by
      rw [Sc.sc_inv_lam_pow_c, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num)
    have h₃ : 0 ≤ s.sc_inv_lam_pow_c 2 := by unfold Sc.sc_inv_lam_pow_c; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.sc_inv_lam_pow_c 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (weight_exception_sum_bound.dense_finite_intersection_almost_every_prime_density one).mono ?_ fun _ h => h
  calc k * s.sc_inv_lam_pow_c 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.sc_inv_lam_pow_c; gcongr
    _ = s.sc_inv_lam_pow_c 1 := by unfold Sc.sc_inv_lam_pow_c; field_simp
include hA
theorem _root_.bounded_height_framework.schanuel_constants_2.rational_approximation_triangle_inequality
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) D₁ →
    IsRat d y₂ ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.finite_step_range_condition z ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.step_mean| ≤ 2 ∧ d.D z ≤ lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p : product_dimension_structure C₀ s.J => ∀ a b, dist (A.field_map p.1 z) (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • (a ⊞₂ b)) ≤
        lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * (dist (A.field_map p.1 y₁) a + dist (A.field_map p.1 y₂) b) + 3) := by
  obtain ⟨C', normalized_approx, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.binary_sum_rational_existence hA h₀ 1 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [height_product_bound_height_invariance_and_dependence,
    bounded_height_framework.schanuel_constants_2.eventually_sieve_approximation_bounds_2,
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 8 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J] with s height_product_bound_height_invariance_and_dependence hw z_sub_x_ne_zero ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ obtain_extra_2 d_bound
  clear normalized_approx
  rw [pow_one] at height_product_bound_height_invariance_and_dependence z_sub_x_ne_zero
  have hlo : 0 ≤ lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
  have e : (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) = lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, h_main_bound_2⟩ := height_product_bound_height_invariance_and_dependence y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) obtain_extra_2 d_bound
  obtain ⟨z, fin, eta_decay_rate, hD, Z_satisfies_relation, mean⟩ := (hw₀.smul hA (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam)).quantize_step hA one_pos
    (Nat.le_ceil (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1 + ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, bounded_at_one_iff.1 eta_decay_rate, ?_, by simpa using mean, e ▸ hD, h_main_bound_2.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1 + ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) + 1 by linarith)
    nlinarith
  · have hti : lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * s.sc_inv_lam_pow_c 1 ≤ 1 := by
      rw [Sc.sc_inv_lam_pow_c, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans Z_satisfies_relation
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (shift_preserves_distance_orthogonal_shift_algebra _ _ a b))
    have h₅ := dist_triangle (A.field_map p.1 z) (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • A.field_map p.1 w) (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • (a ⊞₂ b))
    rw [normed_smul_metric_space.dist_smul_nnreal, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
theorem _root_.bounded_height_framework.schanuel_constants_2.distance_bound_elstructure (C₁ : ℝ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C₁ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    weight_exception_sum_bound (2 * s.sc_inv_lam_pow_c 1) fun p => ∀ x, dist (A.field_map p.1 ((mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1))))
      ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding k) x Q)) ≤ ∑ v, dist (A.field_map p.1 (z v)) ((𝒮 p).core_morphism_map (x v)) + 1 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.elliptic_curve_point_approximation_probabilistic_independence_bounds_5 hA h₀ 5 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.coprimality_eventually_sieve_approximation_bounds_2_3 h₀ C₁,
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J]
    with s last_component_5 hdvd ⟨_, _, _, anti⟩ ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ 𝒮 k z R Q hf hz hQ hk hR nonvanishing_log_representation hD
  have hl : 2 ≤ s.lam := ht.trans main_result_with_hypotheses_padic_matrix_lie_algebra
  have is_real_vector : ((mk_elstructure_from_family z R hf hz).is_real_vector : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (mk_elstructure_from_family z R hf hz).is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, mk_elstructure_from_family, construct_diagram_data]
    rw [this, Nat.cast_mul]
    gcongr
  have last_component_5 := last_component_5 (mk_elstructure_from_family z R hf hz) (is_real_vector.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (last_component_5.tower_le_prod (hdvd k Q hQ hk nonvanishing_log_representation)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_compat_2.trans (this.trans p.2.1))
    let D := construct_diagram_data (M := (A.res p.1).M) (onepoint_image_injective _ p.1 hkp) (fun v => A.field_map p.1 (z v)) R
      fun v => matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 _ (hz v)
    have off : D.bounded_prime_predicate ((Q : ℤ), (1 : ℤ)) := nonvanishing_linear_form_on_data D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := distance_bound_via_approximation_data_sieve_approximation_bounds_2 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.sc_inv_lam_pow_c 5 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((mk_elstructure_from_family z R hf hz).H : ℝ) * (mk_elstructure_from_family z R hf hz).is_real_vector ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
