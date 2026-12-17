import Proofs.padic_transfer_modular_vanishing
import Proofs.tower_exponent_height_bounds
import Proofs.cardinality_complexity_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework_2.number_field_data (log_house)
open bounded_height_framework_2.E.diophantine_approximation_main_2 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)
open bounded_height_framework_2.E.diophantine_approximation_main_2 (decay_rate_formula)
open Module diophantine_approximation_main_2
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open log_regulator_mahler_bounds in
theorem prime_bound_log_inequalities : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  step_three e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (scaled_k_pow8 k : ℝ) * (Q' + 1) * Real.log q ≤ four_times_k k * J ∧ Real.log q ≤ decay_rate_formula k * J ∧
    Q' * Real.log q ≤ four_times_k k * J ∧ Q' * Real.log (3 + aux_diameter_fn F) ≤ four_times_k k * J := by
  intro F _ _ k Q' q J hk left_kernel_of_one_minus_eps hq h_extra_60
  obtain ⟨l_pos, -, hB, hBc, -⟩ := error_term_basic_properties e₀ F
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have truncated_lemma : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ from_membership
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_sq_eq : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have imaginary_part_inequality : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have a_sq_le_j : a ^ 2 ≤ J := h_sq_eq ▸ (hB _).trans left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 < J := by nlinarith
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : ((four_times_k k : ℕ) : ℝ) = 4 * k := by simp [four_times_k]
  have scaled_k_pow8_eq : ((scaled_k_pow8 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [scaled_k_pow8]
  have four_k_eq : (four_times_k k : ℝ) * J = 4 * k * J := by rw [aeval_homogeneous_scalar_mul_polynomial_kernel_quotient]
  have term_zjxdia : J ≤ (four_times_k k : ℝ) * J := by rw [four_k_eq]; nlinarith
  have four_a_sq_bound : 4 * a ^ 2 ≤ (four_times_k k : ℝ) * J := by rw [four_k_eq]; nlinarith
  have integral_valued_implies_bounded_denominator : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have log_bound := a_log_prime_bound a ((four_times_k k : ℝ) * J) q (by nlinarith) four_a_sq_bound hq h_extra_60
  have scaled_k_pow8_eq_2 : (scaled_k_pow8 k : ℝ) * (Q' + 1) = a / 10 := by rw [scaled_k_pow8_eq, ha]; ring
  refine ⟨j_squared_eq_neg_one, integral_valued_implies_bounded_denominator, by rw [scaled_k_pow8_eq_2]; exact log_bound, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle integral_valued_implies_bounded_denominator.le
        _ ≤ (four_times_k k : ℝ) * J := log_bound
        _ = 4 * k * J := four_k_eq
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [decay_rate_formula, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle integral_valued_implies_bounded_denominator.le
      _ ≤ (four_times_k k : ℝ) * J := log_bound
  · have hr := log_three_plus_mahler_bound F l_pos
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [h_sq_eq, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have nonvanishing_log_representation : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have H_product_rule : 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤
        (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by nlinarith
    have h_four_q_le_a_sq : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by linarith
    calc (Q' : ℝ) * Real.log (3 + aux_diameter_fn F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
          mul_le_mul_of_nonneg_left hr h_log_height_nonneg_2
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
          mul_le_mul h_four_q_le_a_sq H_product_rule hS (by positivity)
      _ ≤ step_three e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := left_kernel_of_one_minus_eps
      _ ≤ (four_times_k k : ℝ) * J := term_zjxdia

omit he in
private theorem nonneg_t_from_height_bound {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (h : log_house x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 left_kernel_of_one_minus_eps
  linarith

theorem auxiliary_inequality_main_result : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    step_three e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_of_fin_function q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_diameter_fn F * w (z (u j) : F)) →
  (∀ l : index_type_v1 ι Unit s, degree_bound_assignment n k q J τ z u l * Real.log q ≤ evaluation_with_poly_map n k τ u l * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment n k q J z u c l) - degree_bound_assignment n k q J τ z u l * Real.log q) ≤ four_times_k k * J) ∧
  (scaled_k_pow8 k : ℝ) * (Q' + 1) * Real.log q ≤ four_times_k k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c left_kernel_of_one_minus_eps hz h_u_exists_4 hq norm_inv_two_rat_le_one hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨j_squared_eq_neg_one, -, v_le_bound_expr, inv_log_sq_bound, hQq, h_one_le_gr⟩ := prime_bound_log_inequalities he F k Q' q J hk left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one
  have hz' : ∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, nonneg_t_from_height_bound j_squared_eq_neg_one (hz l).1, (hz l).2⟩
  have h_comap_bound := evaluation_log_inequalities_holds F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hz'
  have h_main_result_3 := main_result_case_a_zero_one_inequalities height_function_axioms_number_field_p_adic_transfer_3 F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hQq hz' (fun j => (h_u_exists_4 j j.2).1)
  have h_result_21 := case_a_two_three_inequalities_alias height_function_axioms_number_field_p_adic_transfer_3 F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hQq h_one_le_gr hz' (fun j => h_u_exists_4 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, v_le_bound_expr⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_comap_bound.1 l
  · exact h_comap_bound.2
  · fin_cases a
    · exact h_main_result_3 j 0 (Or.inl rfl)
    · exact h_main_result_3 j 1 (Or.inr rfl)
    · exact h_result_21 j 2 (Or.inl rfl)
    · exact h_result_21 j 3 (Or.inr rfl)

theorem transfer_height_bound (hR : division_approximation_property_algebraic_number_theory_minkowski) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : parametric_property_implication (fun F _ _ ι κ _ _ => exceptional_prime_exclusion_property F ι κ) e₀ n (6 * a ^ 2) B) :
    parametric_property_implication (fun F _ _ ι κ _ _ => house_bound_reduction_property F ι κ) e₀ n a (E.squared_polynomial_bound B) := by
  intro F _ _ ι κ _ _ s k J h_partition h_param_7 hsa hak left_kernel_of_one_minus_eps z ρ u g τ γ M hz hρ hu omega1_relation h_main_4
  have hι := h_partition.trans hak
  have hκ := h_param_7.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', h_a_le_k⟩ := bounded_computable_fn.cardinality_bound_by_six_a_squared (φ := Unit) h_partition h_param_7 (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, independent_on_Z, -, -⟩ := error_term_basic_properties e₀ F
  obtain ⟨-, -, -, -, -, degree_le_x, from_membership⟩ :=
    bounded_height_framework_2.E.diophantine_approximation_main_2.bounding_constant_existence_2 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have b_le_g_sub_u : B (scaled_k_pow8 k) + 1 ≤ E.squared_polynomial_bound B k := by
    unfold E.squared_polynomial_bound scaled_k_pow8
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_pos_2 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le b_le_g_sub_u) ((independent_on_Z _).trans left_kernel_of_one_minus_eps)
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : (1 : ℝ) ≤ four_times_k k := by exact_mod_cast (show 1 ≤ four_times_k k by unfold four_times_k; omega)
  have hJ' : step_three e₀ (B (scaled_k_pow8 k)) F ≤ four_times_k k * J :=
    ((hmono _ _ (Nat.le_of_succ_le b_le_g_sub_u)).trans left_kernel_of_one_minus_eps).trans (le_mul_of_one_le_left h_pos_2.le aeval_homogeneous_scalar_mul_polynomial_kernel_quotient)
  obtain ⟨g_nonzero_tau, hτ', intertwining_structured_decomposition_partition_3, h_m_prime_ne_zero, h_height_bound_29⟩ := diophantine_approximation_property_main_result F ι n s k hι hn hnk hs J z u g τ γ M h_pos_2 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) omega1_relation h_main_4
  obtain ⟨q, hq, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hA F (index_type_v1 ι Unit s) (index_type_v2 κ Unit s) s (scaled_k_pow8 k) (four_times_k k * J) hι' hκ' hs' h_a_le_k hJ'
    (index_injection s) (fun j => z (u j)) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) (product_with_multiplier s z u M) hτ'
    (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.2.1⟩)
    h_m_prime_ne_zero h_height_bound_29
  have hDiv := implies_diophantine_approximation_main_9_2 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_of_fin_function q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_of_fin_function q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_diameter_fn F * w (z (u j) : F) := by
    intro j hj w
    have h := (intertwining_structured_decomposition_partition_3 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_height_error_eq : step_three e₀ ((10 ^ 4 * k ^ 8 * (B (scaled_k_pow8 k) + 1)) ^ 2) F ≤ J := left_kernel_of_one_minus_eps
  obtain ⟨hadm, -⟩ := auxiliary_inequality_main_result he F ι n s k hι hn hnk hs (B (scaled_k_pow8 k)) J z u τ q c h_height_error_eq hz
    (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).2.1, (hu j hj).2.1⟩) hq norm_inv_two_rat_le_one hc
  have alg_indep_result_3 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨g_nonzero_tau l, (hz l).2⟩
  obtain ⟨hrel, h_alg_indep_4⟩ := polynomial_evaluation_main_result F ι κ n s k hι hκ hn hnk hs (E.squared_polynomial_bound B k) (B (scaled_k_pow8 k)) J z ρ u τ q c h_pos_2 b_le_g_sub_u alg_indep_result_3 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_forall_b_y⟩ := cubic_diophantine_bound_for_helper_fn (algebraic_value_assignment n k q J z u c) (degree_bound_assignment n k q J τ z u)
    (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u) hadm hrel h_alg_indep_4
  obtain ⟨rational_units_to_U_map, q_le_u⟩ := coprime_implies_unit_mod_p_diophantine_approximation_main_9_2 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : index_type_v1 ι Unit s → witt_vector_over_Zp p := fun l => (↑rational_units_to_U_map⁻¹ : witt_vector_over_Zp p) ^ degree_bound_assignment n k q J τ z u l * σ (algebraic_value_assignment n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : witt_vector_over_Zp p) ^ degree_bound_assignment n k q J τ z u l * z' l = σ (algebraic_value_assignment n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← q_le_u, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := ring_homomorphism_degree_bound_main_result F ι κ n s k τ ρ u (witt_vector_over_Zp p) σ alg_indep_result_3 (fun i => (hρ i).1.1)
  have hK2 : Witt_vector_vanishing_condition p n s (scaled_k_pow8 k) z' (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (index_injection s) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) := by
    have e : (fun i => MvPolynomial.map σ (height_product_height_and_lattice_definitions (s := s) n k τ (left_weight_function n k τ ρ) ρ u i)) =
        height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.1
    rw [← e]
    exact h_forall_b_y z' hz'
  have hmt : ((q : ℕ) : witt_vector_over_Zp p) ^ log_scaled_ceil_bound n k q J * z' zero_label = 1 := (hz' zero_label).trans (map_one σ)
  have h_one_le_pow := p_adic_transfer_property_holds_ramsey_complexity_bounds ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (left_weight_function n k τ ρ) alg_indep_result_3
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.2.2⟩) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.2 _ z' hmt hK2
  have existence_special_eigenvector : (fun l => (((q : ℕ) : witt_vector_over_Zp p) ^ log_scaled_ceil_bound n k q J) ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [existence_special_eigenvector] at h_one_le_pow
  refine ⟨p, hp, σ, ?_, degree_le_x.trans hkp, h_one_le_pow⟩
  have e : σ (product_with_multiplier s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [product_with_multiplier, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end bounded_height_framework_2.algebraic_number_theory_minkowski.paired_orthogonality
