module

public import Proofs.shear_matrix_convolution

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem polynomial_bound_sieve_approximation_bounds_2 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    error_term_polynomial C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc error_term_polynomial C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold error_term_polynomial; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem existence_of_special_lattice_vector {k : ℕ} (E : adelic_structure.bounded_matrix_family A k) (hg : ∀ v, E.degree_shifted_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.twisted_all_steps_in_complement (int_pair_to_rat_pair (Q, 1)) :=
  fiber_non_norm E.tomatrix_step_function_data_structure (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem height_inequality_for_lattice (hA : good_curve_structure d C) {k : ℕ} (E : adelic_structure.bounded_matrix_family A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.degree_shifted_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.ef (int_pair_to_rat_pair (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_from_origin (E.ef (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean * (∑ v, norm_from_origin (E.z v).shift_by_neg_mean - norm_from_origin (E.ef (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean)) +
      (k + 1) * error_term_polynomial C k R E.H := by
  obtain ⟨main, existence_of_good_assignment, -⟩ := hA.elliptic_height_decomp E R (Q, 1) (.triv A) hR isCoprime_one_right (existence_of_special_lattice_vector E hg hQ)
    (by simp [adelic_structure.geometric_data.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have h_weights : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [adelic_structure.bounded_matrix_family.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => existence_of_good_assignment v
  rw [h_weights] at main
  simp only [d.trivial_defect_eq_D, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

theorem existence_of_bounding_constant_sieve_approximation_bounds_2 (hA : good_curve_structure d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ {k : ℕ} (E : adelic_structure.bounded_matrix_family A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.degree_shifted_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.ef (int_pair_to_rat_pair (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_from_origin (E.ef (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean * (∑ v, norm_from_origin (E.z v).shift_by_neg_mean - norm_from_origin (E.ef (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [eventually_c_le_lam (8 * C), eventually_c_le_lam 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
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

def construct_matrix_family_sieve_approximation_bounds_2 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.finite_step_range_condition (z v)) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) :
    adelic_structure.bounded_matrix_family A k where
  tomatrix_step_function_data_structure := mk_configured_data (fun v w h => by simpa [twisted_filtration, Fin.ext_iff] using h) z R hz
  degree_shifted_map v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include h₀

theorem nondivisibility_pairs (C₁ : ℝ) : ∀ᶠ s : Sc in sc_filter, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_J9_le h₀, eventually_c_le_J (2 * C₁ + 2), J_dominates_poly_in_lam 1 2, eventually_t_le_lam_le_J] with s hn hC h2 ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ k Q hQ hk nonvanishing_log_representation
  have hl : 0 < s.lam := by linarith
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, almost_every_def (s.sc_inv_lam_pow_c 2) fun p : divisibility_constraints_full C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine almost_every_def.almost_every_non_divisor (by omega) ?_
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
  refine (almost_every_def.almost_every_finite_intersection one).mono ?_ fun _ h => h
  calc k * s.sc_inv_lam_pow_c 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.sc_inv_lam_pow_c; gcongr
    _ = s.sc_inv_lam_pow_c 1 := by unfold Sc.sc_inv_lam_pow_c; field_simp

include hA
theorem exists_large_exponent_bound : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.finite_step_range_condition z ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.step_mean| ≤ 2 ∧ d.D z ≤ lo s.inverse_log_squared s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => ∀ a b, dist (A.res_functorial_map p.1 z) (epsilon_bound_lo s.inverse_log_squared s.lam • (a ⊞₂ b)) ≤
        lo s.inverse_log_squared s.lam * (dist (A.res_functorial_map p.1 y₁) a + dist (A.res_functorial_map p.1 y₂) b) + 3 := by
  obtain ⟨C', height_product_bound_height_invariance_and_dependence⟩ := sum_rational_approximation hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [height_product_bound_height_invariance_and_dependence, eventually_lambda_bound, lam_dominates_poly_in_t 8 1, eventually_t_le_lam_le_J] with s height_product_bound_height_invariance_and_dependence hw z_sub_x_ne_zero ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ obtain_extra d_bound
  rw [pow_one] at height_product_bound_height_invariance_and_dependence z_sub_x_ne_zero
  have hlo : 0 ≤ lo s.inverse_log_squared s.lam := by linarith [hw.lower_endpoint_bound]
  have e : (epsilon_bound_lo s.inverse_log_squared s.lam : ℝ) = lo s.inverse_log_squared s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, h_main_bound_2⟩ := height_product_bound_height_invariance_and_dependence y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) obtain_extra d_bound
  obtain ⟨z, fin, digit_weight, hD, of_target, mean⟩ := (hw₀.smul hA (epsilon_bound_lo s.inverse_log_squared s.lam)).quantize_step hA one_pos
    (Nat.le_ceil (epsilon_bound_lo s.inverse_log_squared s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, bounded_iff.1 digit_weight, ?_, by simpa using mean, e ▸ hD, h_main_bound_2.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.inverse_log_squared s.lam * s.sc_inv_lam_pow_c 1 ≤ 1 := by
      rw [Sc.sc_inv_lam_pow_c, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans of_target
    rw [adelic_structure.proj_smul_x] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (shift_isometry _ _ a b))
    have h₅ := dist_triangle (A.res_functorial_map p.1 z) (epsilon_bound_lo s.inverse_log_squared s.lam • A.res_functorial_map p.1 w) (epsilon_bound_lo s.inverse_log_squared s.lam • (a ⊞₂ b))
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

theorem distance_bound_matrix_family (C₁ : ℝ) : ∀ᶠ s : Sc in sc_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    almost_every_def (2 * s.sc_inv_lam_pow_c 1) fun p => ∀ x, dist (A.res_functorial_map p.1 ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).ef (int_pair_to_rat_pair (Q, 1))))
      ((𝒮 p).map_2 (morphism_evaluation_at_points p.1 (twisted_filtration k) x Q)) ≤ ∑ v, dist (A.res_functorial_map p.1 (z v)) ((𝒮 p).map_2 (x v)) + 1 := by
  filter_upwards [elliptic_curve_point_approximation_probabilistic_independence_bounds_4 hA h₀ 5, nondivisibility_pairs h₀ C₁, seqs_positive_antitone, eventually_t_le_lam_le_J]
    with s last_component_3 hdvd ⟨_, _, _, anti⟩ ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ 𝒮 k z R Q hf hz hQ hk hR nonvanishing_log_representation hD
  have hl : 2 ≤ s.lam := ht.trans main_result_with_hypotheses_padic_matrix_lie_algebra
  have total_rank_sum : ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).total_rank_sum : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, construct_matrix_family_sieve_approximation_bounds_2, mk_configured_data]
    rw [this, Nat.cast_mul]
    gcongr
  have last_component_3 := last_component_3 (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) (total_rank_sum.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (last_component_3.ramsey_and (hdvd k Q hQ hk nonvanishing_log_representation)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_compat_2.trans (this.trans p.2.1))
    let D := mk_configured_data (M := (A.res p.1).M) (fin_to_rat_injective _ p.1 hkp) (fun v => A.res_functorial_map p.1 (z v)) R
      fun v => adelic_structure.preserved_under_submodule_elimination_and_entropy_2 _ (hz v)
    have off : D.twisted_all_steps_in_complement ((Q : ℤ), (1 : ℤ)) := fiber_non_norm D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := dist_le_of_map (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.sc_inv_lam_pow_c 5 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).H : ℝ) * (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).total_rank_sum ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
