import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.iterated_derivative_eval
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.polynomial_degree_bounds_3
import Proofs.polynomial_valuation_bounds
import Proofs.homogeneous_substitution_inverse
import Proofs.doubly_exponential_bounds
import Proofs.polynomial_height_bounds
import Proofs.polynomial_height_bounds_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.polynomial_height_bounds

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

theorem bounded_coefficient_polynomial_reduction (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (h_z_le_10 : z ≤ 10) (d1_le_delta_pow : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (h_t_prime_bound : T' ≤ δ ^ 673) (j_cusp_form_discriminant_decay w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (norm_inv_two_complex_le_one : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    low_rank_decomposition_circuit_complexity_encoding_3 (bind₁ (minus_endomorphism w c1) (bind₁ (minus_endomorphism j_cusp_form_discriminant_decay c2) (∑ ι, v ι • monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ))))
      (V_sum δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set sc_ext_class : ten_var_poly := ∑ ι, v ι • monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ) with h_main_bound_has_sum
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) d1_le_delta_pow
      _ = δ ^ 674 := by rw [← pow_succ']
  have nat_degree_bound_3 : sc_ext_class.totalDegree ≤ δ ^ 674 := (linear_combination_total_degree_bound z D1 v).trans hD0
  have h_card_bound_13 : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 h_z_le_10
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left d1_le_delta_pow 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have h_nu_in_lattice : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have s2_computable : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl h_t_prime_bound
        _ = δ ^ 736 := by rw [← pow_add]
    have matrix_divisibility_implies_subspace_preservation : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have four_element_fin_vector : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) h_t_prime_bound
        _ = δ ^ 674 := by rw [← pow_succ']
    have shifted_cl_index : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul four_element_fin_vector (Nat.pow_le_pow_left matrix_divisibility_implies_subspace_preservation 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add h_card_bound_13 shifted_cl_index).trans (sum_of_powers_bound h2 (by norm_num) (by norm_num))
  set h_card_expr := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with h_card_def
  have hE : h_card_expr * (2 * δ ^ 1534 + h_card_expr) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + h_card_expr ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this h_nu_in_lattice).trans (sum_of_powers_bound h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul h_nu_in_lattice this
      _ = δ ^ 16091 := by rw [← pow_add]
  have h_padic_bound : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (h_card_expr * (2 * δ ^ 1534 + h_card_expr)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have poly_pow_bound : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (sum_of_powers_bound h2 (by norm_num) (by norm_num))
  have h_pow_le_3 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (sum_of_powers_bound h2 (by norm_num) (by norm_num))
  have spectrum_map_composition_2 : mv_polynomial_l1_norm_height_bounds_and_derivations sc_ext_class ≤ 2 ^ δ ^ 16092 :=
    (sum_monomial_natAbs_bound z D1 v _ h_padic_bound).trans (product_of_exponentials_bound h2 (power_le_doubly_exponential h_card_bound_13) le_rfl (by norm_num) (by norm_num))
  have zmod_two_2 : mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ (minus_endomorphism j_cusp_form_discriminant_decay c2) sc_ext_class) ≤ 2 ^ δ ^ 16093 :=
    (bind1_coefficient_bound_polynomial_height_bounds_7_3 j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one sc_ext_class).trans (product_of_exponentials_bound h2 spectrum_map_composition_2 (power_of_doubly_exponential_bound h1 (power_le_doubly_exponential poly_pow_bound) nat_degree_bound_3 (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have total_degree_bound_3 : (bind₁ (minus_endomorphism j_cusp_form_discriminant_decay c2) sc_ext_class).totalDegree ≤ δ ^ 674 := by
    rw [bind1_preserves_total_degree_polynomial_height_bounds_7_3 j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one]; exact nat_degree_bound_3
  refine ⟨?_, ?_⟩
  · rw [bind1_preserves_total_degree_polynomial_height_bounds_7_3 w c1 _ hc1]
    refine total_degree_bound_3.trans ?_
    unfold V_sum; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (bind1_coefficient_bound_polynomial_height_bounds_7_3 w c1 _ hc1 _).trans ((product_of_exponentials_bound h2 zmod_two_2 (power_of_doubly_exponential_bound h1 (power_le_doubly_exponential h_pow_le_3) total_degree_bound_3
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold V_sum; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem main_valuation_bound_local : main_valuation_bound_conclusion_valuation_height_main := by
  intro F _ _ y q z δ K ξ lam mu m hK h_symplectic_hypothesis hS w hw c1 hc1 c N partial_derivative_product α β' hc valuation_bound_submodule_2 h_det_nonzero h_norm_bound_15 h_matrix_identity h_divides h_find_spec_3
    h_alpha h_unit_def h_alpha_snd_2 h_le_min alpha_n_bound beta_prime_bound hbv corollary_Q homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_eval_zero_11
  obtain ⟨h_z_le_10, hLP, h_sieve_result_2, hs_component, h_last_18⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans h_symplectic_hypothesis
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨h_t_prime_bound, hsum, -, d1_le_delta_pow⟩ := sequence_selector_def δ K hδ hK1 h_symplectic_hypothesis
  set b' := α * N.coeff 0 + β' * partial_derivative_product.leadingCoeff with hb'
  have h_b_prime_ne_zero : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at corollary_Q; exact lt_irrefl _ corollary_Q
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : fin_lt_prefix_10 (z - 1) = ∅ := by ext i; simp [fin_lt_prefix_10]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at corollary_Q; exact lt_irrefl _ corollary_Q
  set j_cusp_form_discriminant_decay : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have cusp_form_lt_w : j_cusp_form_discriminant_decay < w := by rw [Fin.lt_def]; simp only [j_cusp_form_discriminant_decay]; omega
  have h_vars_subset_3 : b'.vars ⊆ fin_le_prefix j_cusp_form_discriminant_decay := hbv.trans (by
    intro i; simp only [fin_lt_prefix_10, fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j_cusp_form_discriminant_decay]; omega)
  obtain ⟨c2, h_c2_nonvanishing, -, -, h_nonvanishing_7⟩ := nonvanishing_linear_combination_exists_field_extension_existence_3 10 j_cusp_form_discriminant_decay b' h_b_prime_ne_zero h_vars_subset_3 ℚ 1 0 (Or.inl one_ne_zero)
  have norm_inv_two_complex_le_one : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (h_c2_nonvanishing i).trans (by omega)
  set kth_power_subalgebra_galois_action : ten_var_poly →+* ten_var_poly := (bind₁ (upper_unipotent_3x3 j_cusp_form_discriminant_decay c2) : ten_var_poly →ₐ[ℤ] ten_var_poly).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := delta_pow_28 δ with hμ
  set k := partial_derivative_product.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (h_divides k le_rfl)
  have h_meromorphic_entries : ∀ n, (partial_derivative_product.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (h_divides n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have sigmoid_lt_one_x : ∀ i, (lam i).totalDegree ≤ 1 := fun i => homogeneous_degree_one_bound _ (hLP.1 i).1
  have hbd' : ∀ p : ten_var_poly, (((bind₁ lam : ten_var_poly →ₐ[ℤ] ten_var_poly) : ten_var_poly →+* ten_var_poly) p).totalDegree ≤ p.totalDegree :=
    fun p => (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ p lam).2 sigmoid_lt_one_x
  have hX1 : boolean_formula (Polynomial.X * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    coeff_degree_bound_mono (pred_vanishing_shifts_params (pred_mul_adds_first_param (pred_X_polynomial_height_bounds_7 2) (pred_map_ring_hom _ hbd' (pred_bound μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have h_log_height_nonneg_3 : boolean_formula (Polynomial.X * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    pred_mul_adds_first_param (pred_X_polynomial_height_bounds_7 0) (pred_map_ring_hom _ hbd' (poly_x_times_f_is μ (T' + μ) c))
  have h_cross_ratio : boolean_formula N (δ ^ 14) 0 := fun n => by simpa using (h_norm_bound_15 n).2.1
  have poly_degree_bound_2 := constructed_poly_degree_bound_polynomial_height_bounds_7 lam μ T' c N partial_derivative_product α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 h_alpha_snd_2 h_le_min h_cross_ratio h_meromorphic_entries
  have poly_height_bound_2 := constructed_poly_degree_bound_polynomial_height_bounds_7 lam μ T' c N partial_derivative_product α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    h_log_height_nonneg_3 h_alpha_snd_2 h_le_min h_cross_ratio h_meromorphic_entries
  have hT := sum_bound_delta_pow_674 δ T' hδ h_t_prime_bound

  have h_pow_succ_2 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have h_delta_poly_bound : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have l1_norm_bound_2 : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have h_integrally_closed := composite_height_bound δ T' c hδ h_t_prime_bound hc lam l1_norm_bound_2 N partial_derivative_product α β' h_det_nonzero (fun i => (h_norm_bound_15 i).2.2) hk h_find_spec_3 alpha_n_bound beta_prime_bound
  have hN := polynomial_height_bound_polynomial_height_bounds_7 δ hδ N h_det_nonzero (fun i => (h_norm_bound_15 i).2.2)
  have poly_pow_bound : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (sum_of_powers_bound h2 (by norm_num) (by norm_num))
  have h_total_degree_eq : ∀ p : ten_var_poly, (kth_power_subalgebra_galois_action p).totalDegree = p.totalDegree := fun p => cone_membership_sum_and_preservation j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one p
  have l1_norm_bound_3 : ∀ p : ten_var_poly, mv_polynomial_l1_norm_height_bounds_and_derivations (kth_power_subalgebra_galois_action p) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => scalar_mul_norm_bound j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one p
  have lead_condition_preserved : ∀ j', j_cusp_form_discriminant_decay < j' → ∀ H : ten_var_poly, is_leading_term_filtered_submodule_leading_term_transcendence j' H → is_leading_term_filtered_submodule_leading_term_transcendence j' (kth_power_subalgebra_galois_action H) :=
    fun j' h H hH => bind1_preserves_property_higher_index j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one j' h H hH
  set base : Fin 10 → Polynomial ten_var_poly := fun j =>
    if j = j_cusp_form_discriminant_decay then auxiliary_polynomial_construction_valuation_height_main lam μ T' c N partial_derivative_product α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial ten_var_poly := fun j => (base j).map kth_power_subalgebra_galois_action with polynomial_evaluation_main_result
  have p_j_eq_two_false : ∀ j : Fin 10, z - 2 ≤ j.val → j = j_cusp_form_discriminant_decay ∨ j = w ∨ (z ≤ j.val ∧ j ≠ j_cusp_form_discriminant_decay ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = j_cusp_form_discriminant_decay
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base j_cusp_form_discriminant_decay = auxiliary_polynomial_construction_valuation_height_main lam μ T' c N partial_derivative_product α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt cusp_form_lt_w).symm]
  have hbo : ∀ j, j ≠ j_cusp_form_discriminant_decay → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have factorial_pow_ne_zero : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have r_nonneg : (Rel j_cusp_form_discriminant_decay).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (upper_unipotent_3x3 j_cusp_form_discriminant_decay c2) b' := by
    show (Polynomial.map kth_power_subalgebra_galois_action (base j_cusp_form_discriminant_decay)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, constant_coefficient_formula, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have h_val_bound_10 : ∀ j : Fin 10, z - 2 ≤ j.val → is_leading_term_filtered_submodule_leading_term_transcendence j ((Rel j).coeff 0) := by
    intro j hj
    rcases p_j_eq_two_false j hj with h | h | ⟨eval2_eq_upper_half, a, b⟩
    · rw [h, r_nonneg]; exact variable_substitution_preserves_property j_cusp_form_discriminant_decay _ factorial_pow_ne_zero _ ⟨h_nonvanishing_7, by rw [cone_membership_sum_and_preservation j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one]; exact corollary_Q⟩
    · rw [h]; show is_leading_term_filtered_submodule_leading_term_transcendence w ((Polynomial.map kth_power_subalgebra_galois_action (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact lead_condition_preserved w cusp_form_lt_w _ valuation_bound_submodule_2
    · show is_leading_term_filtered_submodule_leading_term_transcendence j ((Polynomial.map kth_power_subalgebra_galois_action (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact lead_condition_preserved j (by rw [Fin.lt_def]; simp only [j_cusp_form_discriminant_decay]; omega) _ (hs_component j eval2_eq_upper_half).1
  have prod_in_weight_submodule : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have ackermann_bound_by_A : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have total_coeff_degree : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map kth_power_subalgebra_galois_action (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases p_j_eq_two_false j hj with h | h | ⟨eval2_eq_upper_half, a, b⟩
    · rw [h, hb2, h_total_degree_eq]
      refine (poly_degree_bound_2 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ prod_in_weight_submodule
    · rw [h, hbw, h_total_degree_eq]
      refine (h_norm_bound_15 i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have z_minus_two_bound : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, mv_polynomial_l1_norm_height_bounds_and_derivations ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show tower_bound_product (Polynomial.map kth_power_subalgebra_galois_action (base j)) ≤ _
    rcases p_j_eq_two_false j hj with h | h | ⟨eval2_eq_upper_half, a, b⟩
    · rw [h, hb2]
      exact (map_bind1_degree_bound j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one _ (δ ^ 720) (coeff_degree_bound_mono poly_height_bound_2 h_delta_poly_bound le_rfl)).trans
        (product_of_exponentials_bound h2 h_integrally_closed (power_of_doubly_exponential_bound h1 (power_le_doubly_exponential poly_pow_bound) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (map_bind1_degree_bound j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one _ (δ ^ 14) h_cross_ratio).trans (monotone_doubly_exponential_bound h1 (product_of_exponentials_bound (e := 315) h2 hN
        (power_of_doubly_exponential_bound h1 (power_le_doubly_exponential poly_pow_bound) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (poly_valuation_C_le _).trans ((l1_norm_bound_3 (m j)).trans (monotone_doubly_exponential_bound h1 (product_of_exponentials_bound (e := 65) h2 (hs_component j eval2_eq_upper_half).2.2
        (power_of_doubly_exponential_bound h1 (power_le_doubly_exponential poly_pow_bound) ((hs_component j eval2_eq_upper_half).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ fin_ge_suffix (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have bound_monotone_exponent : fin_ge_suffix (n := 10) (z - 2) = insert j_cusp_form_discriminant_decay (insert w (fin_ge_suffix z)) := by
      ext j; simp only [fin_ge_suffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j_cusp_form_discriminant_decay, Fin.ext_iff]
      omega
    have hn1 : j_cusp_form_discriminant_decay ∉ insert w (fin_ge_suffix (n := 10) z) := by
      simp only [fin_ge_suffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j_cusp_form_discriminant_decay, Fin.ext_iff]; omega
    have hn2 : w ∉ fin_ge_suffix (n := 10) z := by
      simp only [fin_ge_suffix, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [bound_monotone_exponent, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel j_cusp_form_discriminant_decay).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [r_nonneg, total_degree_of_scalar_mult_polynomial _ factorial_pow_ne_zero, cone_membership_sum_and_preservation j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map kth_power_subalgebra_galois_action (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, h_total_degree_eq]; exact (h_norm_bound_15 0).2.1
    have hcard : (fin_ge_suffix (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [fin_ge_suffix, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          fin_ge_suffix (n := 10) z ⊆ fin_ge_suffix (n := 10) 2)).trans (by decide)
    have eval_rename_sum_inr_eq_aeval_map : ∏ j ∈ fin_ge_suffix (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have eval2_eq_upper_half : z ≤ j.val := by simpa [fin_ge_suffix] using hj
      have a : j ≠ j_cusp_form_discriminant_decay := fun h => by rw [h] at eval2_eq_upper_half; simp only [j_cusp_form_discriminant_decay] at eval2_eq_upper_half; omega
      have b : j ≠ w := fun h => by rw [h] at eval2_eq_upper_half; omega
      show ((Polynomial.map kth_power_subalgebra_galois_action (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, h_total_degree_eq]; exact (hs_component j eval2_eq_upper_half).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 eval_rename_sum_inr_eq_aeval_map)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have h_factorization_11 : T' * (∏ j ∈ fin_ge_suffix (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact polynomial_inequality_with_exponent δ K z _ hδ hK1 h_symplectic_hypothesis hz2 h_z_le_10 hρ
  obtain ⟨v, cons_le_sum_pairs, hvb, param_index_for_degree, -, -, hcong⟩ := axiom_of_baire_class 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ)) h_val_bound_10 total_coeff_degree (fun ι => monomial_total_degree_bound_polynomial_height_bounds_7 z D1 ι)
    (fun ι => (monomial_coefficient_height_bound _).trans Nat.one_le_two_pow) z_minus_two_bound h_factorization_11

  beta_reduce at hcong
  set sc_ext_class : ten_var_poly := ∑ ι, v ι • monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ) with h_main_bound_has_sum
  refine ⟨T', 10 * D1, by omega, rfl, h_t_prime_bound, bind₁ (minus_endomorphism j_cusp_form_discriminant_decay c2) sc_ext_class, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨h_coeff_8, dual_alg_hom⟩ := Function.ne_iff.1 cons_le_sum_pairs
    have e := bind1_inverse_right_polynomial_height_bounds_7 j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one sc_ext_class
    rw [h0, map_zero] at e
    have := linear_combination_coefficient_extraction z D1 h_z_le_10 v h_coeff_8
    rw [← h_main_bound_has_sum, ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact dual_alg_hom this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (vars_subset_pair j_cusp_form_discriminant_decay c2 i).trans ?_)
    have hi' := linear_combination_vars_subset z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [fin_lt_prefix_10, Finset.mem_filter, Finset.mem_univ, true_and, j_cusp_form_discriminant_decay]; omega
  · rw [bind1_preserves_total_degree_polynomial_height_bounds_7_3 j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one]; exact linear_combination_total_degree_bound z D1 v
  · exact bounded_coefficient_polynomial_reduction δ z D1 T' hδ h_z_le_10 d1_le_delta_pow (by omega) h_t_prime_bound j_cusp_form_discriminant_decay w c1 c2 hc1 norm_inv_two_complex_le_one v hvb
  · intro p hp hR
    have h_adic_bounded : ∀ i, Core.adic_abv_on_spectrum p (ξ i) ≤ 1 := fun i => adic_absolute_value_bounded_by_one p _ (hp i)
    have h_adic_bound_2 : ∀ i, Core.adic_abv_on_spectrum p ((fun i => aeval ξ (minus_endomorphism j_cusp_form_discriminant_decay c2 i)) i) ≤ 1 :=
      fun i => core_map_aeval_le_one p ξ h_adic_bounded _
    have hxa : ∀ i, Core.adic_abv_on_spectrum p (append_five y q i) ≤ 1 := fun i => by
      rw [← h_sieve_result_2 i]; exact core_map_aeval_le_one p ξ h_adic_bounded _
    have ht : Core.adic_abv_on_spectrum p (q 0 - y 0) ≤ 1 := by rw [← aeval_special_element y q]; exact core_map_aeval_le_one p _ hxa _
    rw [aeval_bind₁]
    refine algebraic_element_height_bound_via_relations p _ h_adic_bound_2 _ ht T' sc_ext_class Rel param_index_for_degree (fin_ge_suffix (z - 2)) hcong ?_
    have aeval_height_bound_height_valuation_bounds : ∀ P : Polynomial ten_var_poly, ((P.map kth_power_subalgebra_galois_action).map (ev fun i => aeval ξ (minus_endomorphism j_cusp_form_discriminant_decay c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, ev_comp_bind1_eq_ev _ ξ (upper_unipotent_3x3 j_cusp_form_discriminant_decay c2) (aeval_identity j_cusp_form_discriminant_decay c2 _ norm_inv_two_complex_le_one ξ)]
    intro j hj
    show Core.adic_abv_on_spectrum p (((Polynomial.map kth_power_subalgebra_galois_action (base j)).map _).eval _) ≤ _
    rw [aeval_height_bound_height_valuation_bounds]
    have hpos : 0 ≤ Core.adic_abv_on_spectrum p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [fin_ge_suffix] using hj
    rcases p_j_eq_two_false j hj' with h | h | ⟨eval2_eq_upper_half, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, h_eval_zero_11]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.adic_abv_on_spectrum p (aeval ξ (m j)) ≤ _
      rw [(h_last_18 j eval2_eq_upper_half).1]; simpa using hpos

end
end elliptic_torsion_conjecture.X.polynomial_height_bounds

namespace elliptic_torsion_conjecture.X

theorem main_valuation_bound_qualified : elliptic_torsion_conjecture.X.main_valuation_bound_conclusion_valuation_height_main := elliptic_torsion_conjecture.X.polynomial_height_bounds.main_valuation_bound_local

end elliptic_torsion_conjecture.X
