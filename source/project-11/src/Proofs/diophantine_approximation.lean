import Proofs.integral_matrix_minors
import Proofs.subset_enumeration_bounds
import Proofs.diophantine_approximation_abstract
import Proofs.weighted_log_norm_bound
section
noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions _root_.NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_2 : abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3 := by
  intro good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn hH hM hE hCB h_mult_jacobian h_mul_le_7 log_height_bound_4 n R d s u hn K _ _ hd L h₁ hL hh₁ T h_infinite_place main_upper_bound_expression h_extra_hypothesis_2 a b x lam
    exists_orthogonal_nilpotent_element h S₀ h_regulator_bound hb hV k hk from_membership sieve_nonzero_cond hG
  classical
  set X := minkowski_bound_constant K h₁ + S₀ with hX
  set grothendieck_group : ℝ := (subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn n R d s u : ℝ) with h_extra_15
  set h_good_element_cond := good_element_condition_valuation_integrality_spectral_2 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with h_good_element_cond_2
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have moller_character_formula : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have valuation_subring_integral_2 : 0 ≤ Real.log (product_abs_norms_finite_places T) := by
    apply Real.log_nonneg
    unfold product_abs_norms_finite_places
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h_one_le_sz : 1 ≤ minkowski_bound_constant K h₁ := by simp only [minkowski_bound_constant]; linarith
  have h_le_x : h₁ ≤ X := by simp only [hX, minkowski_bound_constant]; linarith
  have h_minkowski_le : minkowski_bound_constant K h₁ ≤ X := by simp only [hX]; linarith
  have h_s_zero_le_x : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have nd_coeff_result : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h_cast_nonneg : (0 : ℝ) ≤ aux_param_fn n R d := Nat.cast_nonneg _
  have term_mrvxfa : (0 : ℝ) ≤ h_good_element_cond := Nat.cast_nonneg _
  have h_factorization_3 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_valuation_bound_10 : ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_good_element_cond) ≤ grothendieck_group := by
    have hsum : (h_good_element_cond : ℝ) ≤ ∑ j ∈ Finset.range n,
        (good_element_condition_valuation_integrality_spectral_2 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (good_element_condition_valuation_integrality_spectral_2 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_good_element_cond)
        ≤ ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (good_element_condition_valuation_integrality_spectral_2 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = grothendieck_group := by
          simp only [h_extra_15, subspace_theorem_parameter]
          push_cast
          ring
  have h_lower_bound_3 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + aux_param_fn n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_lower_bound_3 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have factorial_bound : ((n.factorial : ℝ) + 1) * h_good_element_cond ≤ grothendieck_group := by
    refine le_trans ?_ h_valuation_bound_10
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * h_good_element_cond ≤ ((n.factorial : ℝ) + 1) * (1 + h_good_element_cond) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + h_good_element_cond)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have h_bound_product_2 : ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ grothendieck_group := by
    refine le_trans ?_ h_valuation_bound_10
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + h_good_element_cond) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + h_good_element_cond)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have fast_growing_bound : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) ≤ grothendieck_group := by
    refine le_trans ?_ h_valuation_bound_10
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + h_good_element_cond) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have a_le_t_minus_invR_times_J_with_Q : (1 : ℝ) ≤ 1 + h_good_element_cond := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + aux_param_fn n R d + 1)
        = (((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + h_good_element_cond)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have wronskian_valuation_bounds_2 : 1 ≤ grothendieck_group := le_trans hP2 h_bound_product_2
  have hGX : grothendieck_group * X ≤ h := hG
  have h_nonvanishing_result : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) wronskian_valuation_bounds_2) hGX
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have hmono : Monotone lam := exists_orthogonal_nilpotent_element.admissible_lambda_is_monotone
  have hx0 := (exists_orthogonal_nilpotent_element.2 ⟨0, quadratic_form_real_part_nonnegativity⟩).1
  have h_lam_nonneg := lower_bound_on_opaque_function_polynomial_system_degree_bounds h_mult_jacobian hL hh₁ T h_infinite_place main_upper_bound_expression h_extra_hypothesis_2.1 b (h + S₀) hb (x ⟨0, quadratic_form_real_part_nonnegativity⟩) hx0.1
    (exists_orthogonal_nilpotent_element.1.ne_zero _)
  rw [← (exists_orthogonal_nilpotent_element.2 ⟨0, quadratic_form_real_part_nonnegativity⟩).2.1, hd] at h_lam_nonneg
  have h_exp_pos : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have lam_pos : 0 < lam ⟨0, quadratic_form_real_part_nonnegativity⟩ := lt_of_lt_of_le h_exp_pos h_lam_nonneg
  have h_lam_pos_2 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le lam_pos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have h_log_nonneg_5 : 0 ≤ Real.log n.factorial := Real.log_nonneg h_factorization_3
  have log_sum_lower_bound : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, quadratic_form_real_part_nonnegativity⟩) := by
    have := Real.log_le_log h_exp_pos h_lam_nonneg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have h_log_le_all : ∀ i, Real.log (lam ⟨0, quadratic_form_real_part_nonnegativity⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log lam_pos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set sum_log_lambda := ∑ i, Real.log (lam i) with h_weight_bound_2
  have hMk := hM n R d K hd L h₁ hL hh₁ T h_infinite_place main_upper_bound_expression h_extra_hypothesis_2 a b x lam exists_orthogonal_nilpotent_element
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (h_lam_pos_2 i).ne')] at hMk
  have h_approximation : (d : ℝ) * sum_log_lambda + lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b ≤ C₃ n R d * minkowski_bound_constant K h₁ :=
    (abs_le.mp hMk).2
  have h_minkowski_bound : sum_log_lambda ≤ R * h + S₀ + C₃ n R d * minkowski_bound_constant K h₁ := by
    have h2 : (C₃ n R d : ℝ) * minkowski_bound_constant K h₁ ≤ d * (C₃ n R d * minkowski_bound_constant K h₁) :=
      le_mul_of_one_le_left (mul_nonneg nd_coeff_result (by linarith)) moller_column_decomposition
    have : (d : ℝ) * sum_log_lambda ≤ d * (R * h + S₀ + C₃ n R d * minkowski_bound_constant K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h_k_sub_one_lt_n : k - 1 < n := by omega
  set distance_p1X_2L := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, h_k_sub_one_lt_n⟩) with distance_def
  have h_distance_bound : Real.log (product_abs_norms_finite_places T) / d + h / ((s : ℝ) + 1) ≤ distance_p1X_2L := sieve_nonzero_cond
  have h_min_gap : h / ((s : ℝ) + 1) ≤ distance_p1X_2L := by linarith [div_nonneg valuation_subring_integral_2 moller_character_formula]
  have h_distance_nonneg : 0 ≤ distance_p1X_2L := le_trans (div_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le (by positivity)) h_min_gap
  obtain ⟨g, π, orthogonal_nilpotent, h_pi_bound, h_analytic_cont_result⟩ := hE n R d K hd L h₁ hL hh₁ T h_infinite_place main_upper_bound_expression h_extra_hypothesis_2 a b x lam exists_orthogonal_nilpotent_element
  have triangular_decomp : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, height_of_finite_family_nonneg, h_gj_eq_zero⟩ := h_pi_bound j
      exact ⟨t, height_of_finite_family_nonneg, h_gj_eq_zero⟩
  have convolution_form_tail := elementary_row_op_preserves_v triangular_decomp k hk.le
  obtain ⟨ξ, y, xi_ne_zero, h_y_property, h_witness_component, h_intro_21, h_alg_map_mem_2⟩ :=
    log_height_bound_4 K n k hk g (elementary_row_op_preserves_independence exists_orthogonal_nilpotent_element.1 triangular_decomp)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (orthogonal_nilpotent j).1 i
  have h_decomp_2 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, left_kernel_of_one_minus_eps, -, hyc⟩ := h_alg_map_mem_2 c
    rw [hyc]
    exact det_is_integral_of_entries _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, h_decomp_2 c i⟩
  have integral_product_lift : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have submatrix_det_ne_zero : ∀ w, (reindex_matrix_by_map L (h_infinite_place w)).det ≠ 0 := fun w => linear_independent_rows_nonsingular_det (h_extra_hypothesis_2.1 w)
  have h_matrix_prop : ∀ v ∈ T, (reindex_matrix_by_map L (main_upper_bound_expression v)).det ≠ 0 :=
    fun v boolean_component_weight => linear_independent_rows_nonsingular_det (h_extra_hypothesis_2.2 v boolean_component_weight)
  let combined_index_type_admissible_pair_data_bundle : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (index_to_s_subset n (n - k) I a)) = combined_index_type_admissible_pair_data_bundle
  let rat : ℝ := lam ⟨k - 1, h_k_sub_one_lt_n⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let build_step_result : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (aux_param_fn n R d * minkowski_bound_constant K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (index_to_s_subset n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (index_to_s_subset n (n - k) I j))) * F w I)
  have h_decomp_6 : 0 < rat := div_pos (h_lam_pos_2 _) (h_lam_pos_2 _)
  have h_ratio_le_one : rat ≤ 1 := (div_le_one (h_lam_pos_2 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact h_decomp_6
    · exact one_pos
  have h_boundary : ∀ w I, 0 < build_step_result w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (index_to_s_subset n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => h_lam_pos_2 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (index_to_s_subset n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (enumeration_injective_height_and_lattice_definitions n (n - k) I)
  have hwy : ∀ w I c, w ((compound_matrix (n - k) (reindex_matrix_by_map L (h_infinite_place w)) *ᵥ y c) I) ≤ build_step_result w I := by
    intro w I c
    obtain ⟨J, left_kernel_of_one_minus_eps, third_component_3, hyc⟩ := h_alg_map_mem_2 c
    rw [hyc, ← (hCB K n (n - k) (reindex_matrix_by_map L (h_infinite_place w)) (reindex_matrix_by_map L (h_infinite_place w))).2.2]
    have det_bound_divisibility := h_mult_jacobian K w.1 (n - k)
      (Matrix.of fun a b' => (reindex_matrix_by_map L (h_infinite_place w) *ᵥ g (J.orderEmbOfFin left_kernel_of_one_minus_eps b')) (index_to_s_subset n (n - k) I
          a))
      (fun a => Real.exp (b w (index_to_s_subset n (n - k) I a)))
      (fun a => lam ((π w).symm (index_to_s_subset n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin left_kernel_of_one_minus_eps b'))
      (Real.exp (aux_param_fn n R d * minkowski_bound_constant K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (h_lam_pos_2 _).le)
      (fun _ => (h_lam_pos_2 _).le) (fun a b' => by
        have h1 := h_analytic_cont_result w ((π w).symm (index_to_s_subset n (n - k) I a)) (J.orderEmbOfFin left_kernel_of_one_minus_eps b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have h_min_product : min (∏ a, lam ((π w).symm (index_to_s_subset n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin left_kernel_of_one_minus_eps b')) ≤
        (∏ a, lam ((π w).symm (index_to_s_subset n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (index_to_s_subset n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (index_to_s_subset n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ combined_index_type_admissible_pair_data_bundle, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (index_to_s_subset n (n - k) I a)) = combined_index_type_admissible_pair_data_bundle := hc
        have key := monotone_product_inequality hkp from_membership hp1 lam (fun i => (h_lam_pos_2 i).le) hmono J left_kernel_of_one_minus_eps
          third_component_3
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (h_lam_pos_2 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (max_minors_matrix (fun b' => reindex_matrix_by_map L (h_infinite_place w) *ᵥ g (J.orderEmbOfFin left_kernel_of_one_minus_eps b')) I)
        = w.1 (Matrix.of fun a b' =>
            (reindex_matrix_by_map L (h_infinite_place w) *ᵥ g (J.orderEmbOfFin left_kernel_of_one_minus_eps b')) (index_to_s_subset n (n - k) I a)).det := rfl
      _ ≤ _ := det_bound_divisibility
      _ ≤ build_step_result w I := by
        simp only [build_step_result]
        gcongr
  have h_log_nonpos : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos h_decomp_6.le h_ratio_le_one
    · simp
  have h_log_triangle_eq : ∀ w I, Real.log (build_step_result w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁) + ∑ j, b w (index_to_s_subset n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (index_to_s_subset n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h_k_exists : Real.exp (aux_param_fn n R d * minkowski_bound_constant K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (index_to_s_subset n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (index_to_s_subset n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => h_lam_pos_2 _).ne'
    simp only [build_step_result]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf h_k_exists) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf h_k_exists) hP1, Real.log_mul hf h_k_exists, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (index_to_s_subset n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (index_to_s_subset n (n - k) I j)))
        (fun j _ => (h_lam_pos_2 _).ne')]
    simp only [Real.log_exp]
    ring
  have h_circle_avg : ∀ w, ∑ I, Real.log (F w I) ≤ -distance_p1X_2L := fun w => by
    let S : Finset (Fin n) := combined_index_type_admissible_pair_data_bundle.map (π w).toEmbedding
    have card_eq_n_sub_k : combined_index_type_admissible_pair_data_bundle.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, card_eq_n_sub_k]
    have hr : index_to_s_subset n (n - k) (equiv_s_subsets_to_fin n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [index_to_s_subset]
    have hc : cond w (equiv_s_subsets_to_fin n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (index_to_s_subset n (n - k) (equiv_s_subsets_to_fin n (n - k) ⟨S, hS⟩) a)) = combined_index_type_admissible_pair_data_bundle
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => h_log_nonpos w I
    have h2 : Real.log (F w I₀) = -distance_p1X_2L := by
      simp only [F, hI₀, ↓reduceIte, rat, distance_def]
      rw [← inv_div, Real.log_inv]
    linarith
  have h_log_le : ∀ w I, ∑ j, Real.log (lam ((π w).symm (index_to_s_subset n (n - k) I j))) ≤
      sum_log_lambda - k * Real.log (lam ⟨0, quadratic_form_real_part_nonnegativity⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (index_to_s_subset n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (index_to_s_subset n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = sum_log_lambda :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, quadratic_form_real_part_nonnegativity⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, quadratic_form_real_part_nonnegativity⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, quadratic_form_real_part_nonnegativity⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => h_log_le_all i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have h_sum_eq_2 : ∀ w I, ∑ j, b w (index_to_s_subset n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (index_to_s_subset n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have diophantine_approximation_height_bound_3 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have log_fact_le : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have main_result_q_submodule_and_formal_series : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ aux_param_fn n R d * minkowski_bound_constant K h₁ := mul_nonneg h_cast_nonneg (by linarith)
  have h_minkowski_prod_nonneg : (0 : ℝ) ≤ C₃ n R d * minkowski_bound_constant K h₁ := mul_nonneg nd_coeff_result (by linarith)
  have h_ineq_bound : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (aux_param_fn n R d * minkowski_bound_constant K h₁) +
      C₃ n R d * minkowski_bound_constant K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left h_le_x (Nat.cast_nonneg _)
    have pointwise_has_witness : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have q_bracket_bound : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have h_mul_le_5 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right main_result_q_submodule_and_formal_series (by linarith)
    have pm_identity : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right h_mul_le_5 hA) (mul_le_mul_of_nonneg_left q_bracket_bound (by positivity))
    have morphism_evaluation_at_points := factorial_polynomial_inequality n d (C₃ n R d) (aux_param_fn n R d) (by omega)
    have ev_negation_identity : (n : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁) ≤ n * (aux_param_fn n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_minkowski_le h_cast_nonneg) (Nat.cast_nonneg _)
    have four_arg_typed_product : (C₃ n R d : ℝ) * minkowski_bound_constant K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left h_minkowski_le nd_coeff_result
    have field_extension_rational_function_closure : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left h_s_zero_le_x (by
        positivity)
    have h_subset_2 : (((n : ℝ) + 1) + n.factorial + n * aux_param_fn n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ grothendieck_group * X :=
      mul_le_mul_of_nonneg_right (morphism_evaluation_at_points.trans h_bound_product_2) (by linarith)
    linarith
  have h_pos_2 : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) height_bound_with_discriminant_height_and_lattice_definitions
  have h_log_bound_12 : ∀ w I, Real.log (build_step_result w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [h_log_triangle_eq]
    have e2 : ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁) ≤ n * (aux_param_fn n R d * minkowski_bound_constant K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have nonzero_weight_existence_main_implication_chains_2 : (k : ℝ) * (-(Real.log (lam ⟨0, quadratic_form_real_part_nonnegativity⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) transition_matrix_existence
    linarith [h_sum_eq_2 w I, h_log_le w I, h_log_nonpos w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with left_kernel_of_one_minus_eps
  have j_nonzero : J ≠ 0 := h_pos_2.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (build_step_result w I) / J
  have exp_nilpotent_intertiner : ∀ w I, Real.exp (c w I * J) = build_step_result w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ j_nonzero, Real.exp_log (h_boundary w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one h_pos_2).mpr (h_log_bound_12 w I)
  have hper : ∀ w, ∑ I, Real.log (build_step_result w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * sum_log_lambda - distance_p1X_2L := fun w => by
    rw [Finset.sum_congr rfl fun I _ => h_log_triangle_eq w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := double_sum_p_subsets_eq_binomial_times_sum hp1 (b w)
    have eval_rename_sum_inr_eq_aeval_map : ∑ r, Real.log (lam ((π w).symm r)) = sum_log_lambda :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (index_to_s_subset n (n - k) I
        j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * sum_log_lambda := by
      rw [← eval_rename_sum_inr_eq_aeval_map]
      exact double_sum_p_subsets_eq_binomial_times_sum hp1 fun r => Real.log (lam ((π w).symm r))
    have := h_circle_avg w
    linarith
  have h_nonzero_conductor : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (index_to_s_subset n (n - k) I j)
  have sum_finite_places : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (index_to_s_subset n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      double_sum_p_subsets_eq_binomial_times_sum hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, finite_place_abs_norm_height_and_lattice_definitions]
    rw [hs]
    ring
  have infinite_place_sum : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (build_step_result w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ j_nonzero]
  have h_bound_20 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (build_step_result w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * sum_log_lambda - distance_p1X_2L) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (build_step_result w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * sum_log_lambda - distance_p1X_2L) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h_nonzero_conductor] at hsum
    linarith [hsum]
  have h_first_component_3 : lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := rfl
  have h_kappa_prop_2 : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁)) ≤ n.factorial * (1 + aux_param_fn n R d * minkowski_bound_constant K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast binomial_times_factorial_le_factorial_polynomial_system_degree_bounds (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have eval_rename_sum_inr_eq_aeval_map : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have bounded_rational_projection_from_linear_map : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 valuation_bound_submodule_2) e1
    have bounded_height_and_index_main_implication : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map valuation_bound_submodule_2) e1
    have nonzero_weight_existence_main_implication_chains_2 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁) ≤
        n.factorial * (aux_param_fn n R d * minkowski_bound_constant K h₁) := mul_le_mul_of_nonneg_right bounded_height_and_index_main_implication hCs
    linarith
  have remainder_bound : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      binomial_times_factorial_le_factorial_polynomial_system_degree_bounds (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have eval_rename_sum_inr_eq_aeval_map : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans eval_rename_sum_inr_eq_aeval_map
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * minkowski_bound_constant K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * minkowski_bound_constant K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left h_kappa_prop_2 moller_character_formula
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * minkowski_bound_constant K h₁) ≤
          n.factorial * (C₃ n R d * minkowski_bound_constant K h₁) := mul_le_mul_of_nonneg_right remainder_bound h_minkowski_prod_nonneg
      have parametric_hypotheses_imply_cardinality_bound : (n.factorial : ℝ) * (C₃ n R d * minkowski_bound_constant K h₁) ≤
          d * (n.factorial * (C₃ n R d * minkowski_bound_constant K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) h_minkowski_prod_nonneg) moller_column_decomposition
      have pair_four_eq_and : 1 + aux_param_fn n R d * minkowski_bound_constant K h₁ + C₃ n R d * minkowski_bound_constant K h₁ ≤
          ((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left h_minkowski_le h_cast_nonneg, mul_le_mul_of_nonneg_left h_minkowski_le nd_coeff_result]
      have pair_five_eq_ex : (d : ℝ) * (n.factorial * (1 + aux_param_fn n R d * minkowski_bound_constant K h₁ + C₃ n R d * minkowski_bound_constant K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pair_four_eq_and (by positivity)) moller_character_formula
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + aux_param_fn n R d + 1) * X))) ≤
        d * (grothendieck_group * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fast_growing_bound (by
          linarith : (0 : ℝ) ≤ X))
        moller_character_formula
      linarith
    have eval_rename_sum_inr_eq_aeval_map : (d : ℝ) * (grothendieck_group * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX moller_character_formula
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have h_nat_cast_eq : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have val_lub_ne_zero : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (product_abs_norms_finite_places T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [infinite_place_sum, sum_finite_places, h_nat_cast_eq]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [left_kernel_of_one_minus_eps]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have h_derivation_2 : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (aux_param_fn n R d * minkowski_bound_constant K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * minkowski_bound_constant K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ h_derivation_2]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (product_abs_norms_finite_places T) ≤ d * distance_p1X_2L := by
      have e1 := mul_le_mul_of_nonneg_left h_distance_bound moller_character_formula
      have e2 : (d : ℝ) * (Real.log (product_abs_norms_finite_places T) / d) = Real.log (product_abs_norms_finite_places T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have eta2_over_eta3_cubed : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have analytic_zeta_polynomial_dependence_result := mul_le_mul_of_nonneg_left h_approximation hm0
    rw [h_first_component_3] at analytic_zeta_polynomial_dependence_result
    linarith [h_bound_20, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - finite_place_log_sum_minus_one T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := weighted_log_norm_sum_inequality T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (matrix_row_vector_product (minor_matrix_map L integral_product_lift (n - k)) (finFunctionFinEquiv (main_upper_bound_expression v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v boolean_component_weight I c'
    rw [minor_matrix_vec_mul_eq hCB L integral_product_lift (n - k) (main_upper_bound_expression v) (h_matrix_prop v boolean_component_weight)]
    obtain ⟨J, left_kernel_of_one_minus_eps, -, hyc⟩ := h_alg_map_mem_2 c'
    change v ((compound_matrix (n - k) (reindex_matrix_by_map L (main_upper_bound_expression v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (reindex_matrix_by_map L (main_upper_bound_expression v)) (reindex_matrix_by_map L (main_upper_bound_expression v))).2.2]
    have det_bound_divisibility := h_mul_le_7 K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (reindex_matrix_by_map L (main_upper_bound_expression v) *ᵥ g (J.orderEmbOfFin left_kernel_of_one_minus_eps b')) (index_to_s_subset n (n - k) I
          i))
      (fun i => finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v (index_to_s_subset n (n - k) I i) : ℤ)))
      (fun i b' => (orthogonal_nilpotent (J.orderEmbOfFin left_kernel_of_one_minus_eps b')).2 v boolean_component_weight _)
    calc v (max_minors_matrix (fun b' => reindex_matrix_by_map L (main_upper_bound_expression v) *ᵥ g (J.orderEmbOfFin left_kernel_of_one_minus_eps b')) I)
        = v.1 (Matrix.of fun i b' =>
            (reindex_matrix_by_map L (main_upper_bound_expression v) *ᵥ g (J.orderEmbOfFin left_kernel_of_one_minus_eps b')) (index_to_s_subset n (n - k) I i)).det := rfl
      _ ≤ _ := det_bound_divisibility
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [finite_place_abs_norm_height_and_lattice_definitions, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have h_height_error_eq : (good_element_condition_valuation_integrality_spectral_2 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      discriminant_log_bound_height_and_lattice_definitions_3 (minor_matrix_map L integral_product_lift (n - k)) ≤ J := by
    have h_spectral_eq : (good_element_condition_valuation_integrality_spectral_2 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = h_good_element_cond := by
      rw [Nat.choose_symm hk.le]
    rw [h_spectral_eq]
    have hB : max_house_of_matrix_entries (minor_matrix_map L integral_product_lift (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      minor_matrix_height_bound hL hh₁ (n - k)
    have hB1 : 1 ≤ max_house_of_matrix_entries (minor_matrix_map L integral_product_lift (n - k)) := le_max_left _ _
    have log_b_nonneg : Real.log (max_house_of_matrix_entries (minor_matrix_map L integral_product_lift (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) h_le_x hh₁ (Nat.cast_nonneg _)
    have bounded_integer_matrix_span : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have h_shifted_eval : discriminant_log_bound_height_and_lattice_definitions_3 (minor_matrix_map L integral_product_lift (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold discriminant_log_bound_height_and_lattice_definitions_3
      have pointwise_has_witness : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have h_mono_bound : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right bounded_integer_matrix_span (by linarith)
      have bounded_solvability : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, minkowski_bound_constant]
        linarith
      linarith
    calc (h_good_element_cond : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 (minor_matrix_map L integral_product_lift (n - k)) ≤ h_good_element_cond * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left h_shifted_eval term_mrvxfa
      _ = 2 * (((n.factorial : ℝ) + 1) * h_good_element_cond) * X := by ring
      _ ≤ 2 * grothendieck_group * X := by
          have := mul_le_mul_of_nonneg_right factorial_bound (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [left_kernel_of_one_minus_eps]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this height_bound_with_discriminant_height_and_lattice_definitions.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (binomial_ge_two hk
      from_membership)
    K hd (minor_matrix_map L integral_product_lift (n - k)) (minor_matrix_det_nonzero L integral_product_lift (n - k)) T
    (fun w => finFunctionFinEquiv (h_infinite_place w)) (fun v => finFunctionFinEquiv (main_upper_bound_expression v)) y' h_witness_component c a' J hc1
    (fun w I c' => by
      rw [exp_nilpotent_intertiner, minor_matrix_vec_mul_eq hCB L integral_product_lift (n - k) (h_infinite_place w) (submatrix_det_ne_zero w)]
      exact hwy w I c')
    hfin hvol h_height_error_eq ξ xi_ne_zero h_intro_21
  rw [h_y_property, convolution_form_tail] at hres
  exact hres
end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
