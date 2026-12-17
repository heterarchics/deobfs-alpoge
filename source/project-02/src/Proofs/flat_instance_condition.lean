import Proofs.coefficient_bound_arithmetic
import Proofs.aeval_weighted_scaling
import Proofs.algebraic_norm_height
import Proofs.unit_witt_vector_coeff

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem flat_instance_satisfies_condition : flat_condition_e := by
  intro h_intro_89 h_intro_38 h_intro_var_24 h_intro_110 E n a B hn ha h_tower_var
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak omega1_relation h_param_12 hθ
  have k_at_least_three : 3 ≤ k := ha.trans hak
  have h_house_bound : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := h_intro_89 F ι κ Φ Ψ n k c hn h_house_bound
  have h_shift_integrality := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F
  obtain ⟨h_ne_zero_right, h_bound_49, term_tdhqut, h_cast_nonneg_3⟩ := H.ne
  obtain ⟨-, h_small_component, h_log_house_eq_2, log_house_bound_16, h_small⟩ := H.small
  obtain ⟨-, place_data⟩ := H.place
  have h_siegel_exists : 0 ≤ c.θ := by linarith
  have from_membership : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have degree_le_2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have transfer_prop_a : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have tk_plus_one_le : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_k_le_k_sq : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have h_pow_le_pow_8 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_cube_le_pow4 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := bound_k k with hk'
  have h_k_prime_eq : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', bound_k]
  have h_tower_bound_3 : (81000 : ℝ) ≤ k' := by rw [h_k_prime_eq]; nlinarith
  have k_pos : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with left_kernel_of_one_minus_eps
  have h_pos_2 : 0 < J := mul_pos k_pos (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ h_pos_2.ne'
  have ht' : t = 1 / k' := by rw [ht, left_kernel_of_one_minus_eps]; field_simp
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [ht']; positivity
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg moller_column_decomposition])
  have h_eval_zero : ((bound_B_flatness_system_polynomials_and_solution_existence B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have h_matrix_action : B k' ≤ bound_B_flatness_system_polynomials_and_solution_existence B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast k_pos))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have h_b_theta_nonneg : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast h_matrix_action) h_eval_zero
  have b_k_log_bound : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (bound_B_flatness_system_polynomials_and_solution_existence B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_matrix_action) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [left_kernel_of_one_minus_eps]; nlinarith
  have h_ce_upper : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h_alg_map_in_e : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', bound_k]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have h_abc_inequality : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', bound_k]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = valuation_bounds at *
    generalize k ^ 4 = residue_ring_homomorphism at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have bilinear_form_sub_left : m3_bound_coefficient n F ≤ c.θ := c.size.1
  have h_bound_coefficient : 4 * m3_bound_coefficient n F ≤ J := by rw [left_kernel_of_one_minus_eps]; nlinarith
  have hq4 : m3_bound_coefficient n F ≤ 1 / 4 * J := by linarith
  have t_le_k : t * k' = 1 := by rw [ht']; field_simp
  have main_approximation_existence_e7_padic_matrix_and_dense_action : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx height_of_finite_family_nonneg]
  have galois_descent_main_group_action_analytic_chart_data : t ≤ 1 / 4 := by simpa using main_approximation_existence_e7_padic_matrix_and_dense_action 1 (by linarith)
  have hτ : ∀ l, m3_bound_coefficient n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show m3_bound_coefficient n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, main_approximation_existence_e7_padic_matrix_and_dense_action _ (by rw [h_k_prime_eq]; nlinarith)⟩
    · show m3_bound_coefficient n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact bilinear_form_sub_left, galois_descent_main_group_action_analytic_chart_data⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := h_abc_inequality f ψ
      show m3_bound_coefficient n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have h_coeff_eq_15 : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, main_approximation_existence_e7_padic_matrix_and_dense_action _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have log_norm_height_bound_2 : cone_height H.U ≤ log_house H.U := (h_shift_integrality H.U H.U h_bound_49 h_bound_49).2.1
  have h_recursive_bound : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ cone_height H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (cone_height H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast k_pos), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [left_kernel_of_one_minus_eps, h_k_prime_eq]; nlinarith [mul_le_mul_of_nonneg_right tk_plus_one_le h_siegel_exists]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ cone_height H.U / J := by
        rw [le_div_iff₀ h_pos_2, mul_assoc, htJ]; exact place_data
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have h_m_prime_ne_zero : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero omega1_relation term_tdhqut) h_cast_nonneg_3) h_bound_49
  have log_norm_height_bound : cone_height M' ≤ (k' : ℝ) * J := by
    rw [hM', (h_shift_integrality _ _ (mul_ne_zero (mul_ne_zero omega1_relation term_tdhqut) h_cast_nonneg_3) h_bound_49).2.2.1,
      (h_shift_integrality _ _ (mul_ne_zero omega1_relation term_tdhqut) h_cast_nonneg_3).2.2.1, (h_shift_integrality _ _ omega1_relation term_tdhqut).2.2.1]
    have place_log_norm_bound := (h_shift_integrality H.M H.M term_tdhqut term_tdhqut).2.1
    rw [left_kernel_of_one_minus_eps, h_k_prime_eq]
    nlinarith [mul_le_mul_of_nonneg_right tk_plus_one_le h_siegel_exists, mul_le_mul_of_nonneg_right transfer_prop_a h_siegel_exists,
      mul_le_mul_of_nonneg_right degree_le_2 h_siegel_exists]
  have h_nondeg_jacobian_lift := h_tower_var F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J h_ce_upper h_alg_map_in_e h1s h5 b_k_log_bound
  obtain ⟨q, hq, h_extra_75, hq'⟩ := h_nondeg_jacobian_lift (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' h_bound_coefficient hτ h_recursive_bound h_m_prime_ne_zero log_norm_height_bound
  have hlq := flat_condition_e.log_and_weighted_bound k (B k') c.θ k_at_least_three h_eval_zero q hq.two_le h_extra_75
  have h_log_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_siegel_exists h_log_pos.le); rwa [le_div_iff₀ h_log_pos] at this
  have norm_inv_two_i_complex_le_one : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ h_log_pos] at this; exact this.le
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ h_log_pos, one_mul]; exact hlq.1)
  obtain ⟨Y, e, h_y_exists_9, hermitian_diag_result, m_sum_le_y, h_orth_nilp, h_compat_bounded_6, h_def_11, h_w_property⟩ :=
    h_intro_38 F ι κ Φ Ψ n k c H q i k_at_least_three h_house_bound hq.two_le hi1 norm_inv_two_i_complex_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have h_pow_ineq : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [left_kernel_of_one_minus_eps, h_k_prime_eq]; nlinarith
  have hsize : ∀ l, approximation_by_surjective_eval n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (log_house (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, h_bound_35, h_sum_bound_4⟩ := h_def_11 l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left h_sum_bound_4 (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(h_y_exists_9 l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [h_orth_nilp, htJ]; exact hi1
      · exact h_bound_35.trans h_pow_ineq
    · exact h_bound_35.trans h_pow_ineq
    · rw [(h_compat_bounded_6 f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact h_bound_35.trans h_pow_ineq
  have orbit_separation : ∀ j, flat_condition_e.witt_vector_poly_bound (flat_system_polynomials c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    flat_condition_e.coeff_bounded_by_builder k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have algebraic_input : ∀ j, (flat_system_polynomials c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    flat_condition_e.total_degree_builder_le k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have two_k_le_38kq : k + 3 ≤ k' := by simp only [hk', bound_k]; nlinarith
  have four_k_positive : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have height_and_eval_zero : ∀ j, height_bound_algebraic_independence k' (B k') J (flat_system_polynomials c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(algebraic_input j).trans two_k_le_38kq, fun m => ?_⟩
    have hb : |(flat_system_polynomials c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (orbit_separation j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have ring_equiv_mul_div_identity := (flat_condition_e.log_bound_le_log_coefficient_weight_bounds (Nat.succ_le_of_lt (by positivity)) hb).trans
      (flat_condition_e.log_poly_exp_bound k k_at_least_three)
    have log_nonneg_7 : 0 ≤ bounded_height_framework.negation_vector ((flat_system_polynomials c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold bounded_height_framework.negation_vector; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * bounded_height_framework.negation_vector ((flat_system_polynomials c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul h_b_theta_nonneg ring_equiv_mul_div_identity log_nonneg_7 h_siegel_exists
      _ ≤ J := by rw [left_kernel_of_one_minus_eps, h_k_prime_eq]; nlinarith [mul_le_mul_of_nonneg_left four_k_positive h_siegel_exists]
  obtain ⟨p, hp, σ, hpq, h_fixes_mem, hkp, h_forall_b_y⟩ := hq' Y e (flat_system_polynomials c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨height_and_eval_zero j, h_w_property j⟩) (fun _ _ => hermitian_diag_result)
  obtain ⟨adjusted_quadratic_form, h_inv_ge_one⟩ := (flat_condition_e.prime_q_is_unit_witt_vector (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → witt_vector_over_Zp p := fun l => adjusted_quadratic_form ^ e l * σ (Y l)
  have hz_def : ∀ l, z' l = adjusted_quadratic_form ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : witt_vector_over_Zp p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [hz_def, ← mul_assoc, ← mul_pow, h_inv_ge_one, one_pow, one_mul]
  have hK := h_forall_b_y z' hz'
  have is_unit_adjusted_form : IsUnit adjusted_quadratic_form := ⟨⟨adjusted_quadratic_form, q, by rw [mul_comm]; exact h_inv_ge_one, h_inv_ge_one⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using h_fixes_mem
  have sigma_is_unit_2 : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have sigma_is_unit_3 : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have h_sigma_theta_unit : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', bound_k]; nlinarith
  have h_applied_3 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have h_cancel_lam : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [h_applied_3 f]))
  have h_extra_11 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ height_of_finite_family_nonneg
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (h_applied_3 f), Nat.cast_add]
    linarith
  have h_extra_56 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, adjusted_quadratic_form ^ i, is_unit_adjusted_form.pow i, sigma_is_unit_2, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, h_radius_bound_5, h_obtained_triple⟩ := h_intro_var_24 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    two_k_le_38kq height_of_finite_family_nonneg (fun l => rfl) h_extra_56 h_extra_11 hP.1 hP.2
  have h0 := hK _ h_radius_bound_5
  set off_diagonal_block : ι → witt_vector_over_Zp p := fun l => (adjusted_quadratic_form ^ i) ^ c.w l * σ (c.z l) with z_decomposition
  have off_diag_block_eq : (fun l => z' (.inl l)) = off_diagonal_block := funext fun l => by
    show adjusted_quadratic_form ^ e (.inl l) * σ (Y (.inl l)) = (adjusted_quadratic_form ^ i) ^ c.w l * σ (c.z l)
    rw [(h_y_exists_9 l).1, (h_y_exists_9 l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, h_growth_bound_19, h_vanishing_lift_2⟩ := h_intro_110 p n k ι κ c.ρ off_diagonal_block hn
  obtain ⟨hB1, -, -, -⟩ := h_intro_110 p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have group_morphism_eq_of_hom_eq : ∀ R' : combinatorial_structure_probabilistic_independence_bounds_2 p n ι, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => n) z' (cast_succ_2 p n R') =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block R' := fun R' => by rw [h_vanishing_lift_2, off_diag_block_eq]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval off_diagonal_block f = (adjusted_quadratic_form ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [flat_condition_e.ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    exact flat_condition_e.aeval_weighted_homogeneous_scaling_coefficient_weight_bounds c.w (adjusted_quadratic_form ^ i) (fun l => σ (c.z l)) f D hf
  have h_delta_bound_3 : ∀ j, aeval off_diagonal_block (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have h_max_with_property : ∀ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (def_witt_coeff_power p n (c.Λ f)) =
      ((adjusted_quadratic_form ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have hb_exists : ∀ f, ∀ ψ ∈ c.use f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (def_witt_coeff_power p n (c.μ f ψ)) =
      ((adjusted_quadratic_form ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (def_witt_coeff_power p n (c.Λ f)) *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block P = ∑ ψ ∈ c.use f,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (def_witt_coeff_power p n (c.μ f ψ)) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (R f ψ) := fun f => by
    have := h_growth_bound_19 h_delta_bound_3 _ (h_obtained_triple f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, group_morphism_eq_of_hom_eq] at h0
  have h_det_is_unit_2 : IsUnit (z' (.inr (.inl 1))) := by rw [hz_def, m_sum_le_y]; exact (is_unit_adjusted_form.pow _).mul sigma_is_unit_3
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.witt_vector_unit_coeff.witt_vector_unit_coeff_nonzero h_det_is_unit_2))
    · exact h
  have log_height_bound : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (R f ψ) = (adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) off_diagonal_block (def_witt_coeff_power p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [hb_exists f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, hz_def, (h_compat_bounded_6 f ψ).1, (h_compat_bounded_6 f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E) * i) = adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (adjusted_quadratic_form ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, h_cancel_lam f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, h_max_with_property f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => log_height_bound f, ← Finset.sum_mul] at hsum
  have h_coeff_product : ∑ f, (adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (adjusted_quadratic_form ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) _ _]
    rw [sum_pow_char_pow]
  rw [h_coeff_product] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.witt_vector_unit_coeff.witt_vector_unit_coeff_nonzero ((is_unit_adjusted_form.pow _).mul h_sigma_theta_unit)))
  · exact h

end bounded_height_framework.Flat
