module
public import Proofs.shear_matrix_convolution
public import Proofs.schanuel_growth_parameters
public import Proofs.sqrt_eventually_bounds
public import Proofs.diophantine_lattice_approximation

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.bounded_height_framework_2.schanuel_constants_2.existence_of_bounding_constant_sieve_approximation_bounds_2 (hA : good_curve_structure d C) (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ {k : ℕ} (E : adelic_structure.bounded_matrix_family A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.degree_shifted_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.ef (int_pair_to_rat_pair (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (hermitian_norm (E.ef (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean * (∑ v, hermitian_norm (E.z v).shift_by_neg_mean - hermitian_norm (E.ef (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam (8 * C) (bounded_height_framework_2.schanuel_constants_2.eight_x_le_threshold_T C),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (height_inequality_for_lattice hA E hQ hR hg).trans (add_le_add_right ?_ _)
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
        exact polynomial_bound_sieve_approximation_bounds_2 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.nondivisibility_pairs (C₁ : ℝ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₁ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_J9_le h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J (2 * C₁ + 2) (bounded_height_framework_2.schanuel_constants_2.two_x_plus_two_le_T C₁),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J] with s hn hC h2 ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ k Q hQ hk nonvanishing_log_representation
  have hl : 0 < s.lam := by linarith
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, almost_every_def (s.sc_inv_lam_pow_c 2) fun p : divisibility_constraints_full C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine almost_every_def.almost_every_non_divisor (by omega) ?_
    have ratio_le_sum_cross : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_compat_2)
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
  refine (almost_every_def.almost_every_finite_intersection one).mono ?_ fun _ h => h
  calc k * s.sc_inv_lam_pow_c 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.sc_inv_lam_pow_c; gcongr
    _ = s.sc_inv_lam_pow_c 1 := by unfold Sc.sc_inv_lam_pow_c; field_simp
include hA
theorem _root_.bounded_height_framework_2.schanuel_constants_2.rational_approximation_triangle_inequality
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) D₁ →
    IsRat d y₂ ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.finite_step_range_condition z ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.step_mean| ≤ 2 ∧ d.D z ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => ∀ a b, dist (A.fiber_map_x p.1 z) (epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • (a ⊞₂ b)) ≤
        lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (dist (A.fiber_map_x p.1 y₁) a + dist (A.fiber_map_x p.1 y₂) b) + 3) := by
  obtain ⟨C', normalized_approx, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework_2.schanuel_constants_2.sum_rational_approximation hA h₀ 1 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [height_product_bound_height_invariance_and_dependence,
    bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 8 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J] with s height_product_bound_height_invariance_and_dependence hw z_sub_x_ne_zero ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ obtain_extra d_bound
  clear normalized_approx
  rw [pow_one] at height_product_bound_height_invariance_and_dependence z_sub_x_ne_zero
  have hlo : 0 ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
  have e : (epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam : ℝ) = lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, h_main_bound_3⟩ := height_product_bound_height_invariance_and_dependence y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) obtain_extra d_bound
  obtain ⟨z, fin, digit_weight, hD, of_target, mean⟩ := (hw₀.smul hA (epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam)).is_unit_modulation hA one_pos
    (Nat.le_ceil (epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1 + ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, bounded_iff.1 digit_weight, ?_, by simpa using mean, e ▸ hD, h_main_bound_3.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1 + ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) + 1 by linarith)
    nlinarith
  · have hti : lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * s.sc_inv_lam_pow_c 1 ≤ 1 := by
      rw [Sc.sc_inv_lam_pow_c, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans of_target
    rw [adelic_structure.proj_smul_x] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (shift_isometry _ _ a b))
    have h₅ := dist_triangle (A.fiber_map_x p.1 z) (epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • A.fiber_map_x p.1 w) (epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • (a ⊞₂ b))
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.distance_bound_matrix_family (C₁ : ℝ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₁ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    almost_every_def (2 * s.sc_inv_lam_pow_c 1) fun p => ∀ x, dist (A.fiber_map_x p.1 ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).ef (int_pair_to_rat_pair (Q, 1))))
      ((𝒮 p).map_2 (morphism_evaluation_at_points p.1 (pair_index_to_nat k) x Q)) ≤ ∑ v, dist (A.fiber_map_x p.1 (z v)) ((𝒮 p).map_2 (x v)) + 1 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.elliptic_curve_point_approximation_probabilistic_independence_bounds_4 hA h₀ 5 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.nondivisibility_pairs h₀ C₁,
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J]
    with s last_component_3 hdvd ⟨_, _, _, anti⟩ ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ 𝒮 k z R Q hf hz hQ hk hR nonvanishing_log_representation hD
  have hl : 2 ≤ s.lam := ht.trans main_result_with_hypotheses_padic_matrix_lie_algebra
  have is_real_vector : ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).is_real_vector : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, construct_matrix_family_sieve_approximation_bounds_2, mk_configured_data]
    rw [this, Nat.cast_mul]
    gcongr
  have last_component_3 := last_component_3 (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) (is_real_vector.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (last_component_3.holds_for_and (hdvd k Q hQ hk nonvanishing_log_representation)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_compat_2.trans (this.trans p.2.1))
    let D := mk_configured_data (M := (A.res p.1).M) (pair_index_injective _ p.1 hkp) (fun v => A.fiber_map_x p.1 (z v)) R
      fun v => adelic_structure.preserved_under_submodule_elimination_and_entropy_2 _ (hz v)
    have off : D.exists_nonvanishing_homogeneous ((Q : ℤ), (1 : ℤ)) := fiber_non_norm D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := dist_le_of_map (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.sc_inv_lam_pow_c 5 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).H : ℝ) * (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).is_real_vector ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
