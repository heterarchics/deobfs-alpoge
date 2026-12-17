module
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities
public import Proofs.energy_quadratic_form_bounds
public import Proofs.trace_house_bound
public import Proofs.lattice_component_shift
public import Proofs.euclidean_step_smith_normal
public import Proofs.inverse_companion_matrix_bound
public import Proofs.step_infimum_distance_metric
public import Proofs.binary_form_coefficients
public import Proofs.submodule_convolution_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace step_norm_house
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem field_element_membership {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) : h.W.sub_module_closure_inductive (E.atom_collection e) := by
  unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.atom_collection
  exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem toF_integral_basis_eq (Q e : ℕ) :
    toF (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) e) = matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) e := by
  ext u i
  simp [toF, matrix_step_filtration_foundations.row_vector_from_pair]

omit [IsGalois ℚ L] in
theorem house_bound_by_Q_pow_e {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.1 i.2
  have lattice_eq_2 : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simpa using this
  simp only [matrix_step_filtration_foundations.row_vector_from_pair, one_pow, mul_one]
  push_cast
  rw [NumberField.house_pow, lattice_eq_2]
  exact pow_le_pow_right₀ (by exact_mod_cast hQ) hi

theorem step_decomposition_step_norm_house {k : ℕ} (E : h.matrix_family_structure k) {p : L × L} (hp : E.bounded_prime_predicate p) (j : ℕ) :
    (E.box_sum_over_finite_set p).step ((E.is_real_vector : ℝ) - j) = (E.atom_collection (j + 1)).map (matrix_step_filtration_foundations.row_vector_from_pair p (j + 1)) := by
  rw [E.tomatrix_step_function_data_structure.step_map_divisor_eval hp, energy_lower_bounds_and_inequality_chains.floor_function_on_interval h E (j := j) (a := (E.is_real_vector : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem norm_step_equals {k : ℕ} (E : h.matrix_family_structure k) {p : L × L} (hp : E.bounded_prime_predicate p) (j : ℕ) :
    finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set p).step ((E.is_real_vector : ℝ) - j)) = E.t_pow_r_eq (j + 1) := by
  rw [step_decomposition_step_norm_house h E hp j, ← E.tomatrix_step_function_data_structure.eq_map_step_submodule_rank_defects (j + 1) hp, (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).norm_of_eq_step_size hp.1,
    E.tomatrix_step_function_data_structure.eq_step_submodule_rank_defects]

theorem degree_recurrence {k : ℕ} (E : h.matrix_family_structure k) (j : ℕ) :
    finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1)) = finite_strict_complete_distance.theta_log_map (E.atom_collection j) + E.t_pow_r_eq (j + 1) := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.t_pow_r_eq]

theorem norm_lower_bound_step_norm_house {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) :
    e * E.t_pow_r_eq e - (E.tomatrix_step_function_data_structure.make_bound_element e).digit_weighted_with_piecewise_gamma ≤ finite_strict_complete_distance.theta_log_map (E.tomatrix_step_function_data_structure.full_convolution_bound e e) := by
  have hm := (E.tomatrix_step_function_data_structure.make_bound_element e).monotone_e_step_size_minus_norm_b
  have ht := (E.tomatrix_step_function_data_structure.unnamed_step_submodule_rank_defects e).limit_converges_to_c
  have := hm.ge_of_tendsto ht e
  rw [E.tomatrix_step_function_data_structure.eq_step_submodule_rank_defects] at this
  have hb : (E.tomatrix_step_function_data_structure.make_bound_element e).b e = E.tomatrix_step_function_data_structure.full_convolution_bound e e := rfl
  rw [hb] at this
  linarith

theorem norm_of_sub_unit_le_one (S : h.W.M.Sub Unit) : finite_strict_complete_distance.theta_log_map S ≤ 1 := by
  calc _ ≤ finite_strict_complete_distance.theta_log_map (⊤ : h.W.M.Sub Unit) := finite_strict_complete_distance.val_strictMono_x.monotone le_top
    _ = 1 := by rw [finite_strict_complete_distance.rank_top_formula, h.W.mass]; simp

theorem log_difference_inequality : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.is_real_vector →
    h.normalized_degree (E.atom_collection (j + 1)) - h.normalized_degree (E.atom_collection j) - Real.log Q * (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma -
        c * ((E.is_real_vector : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.is_real_vector : ℝ) + 1)) ≤
      h.normalized_degree ((E.box_sum_over_finite_set ((Q : L), 1)).step ((E.is_real_vector : ℝ) - j)) := by
  obtain ⟨sigma_embedding_s_component, h_l_nonneg, eval_homogeneous_division_equivalence⟩ := inverse_companion_matrix_height.height_drop_under_scalar_multiplication h
  obtain ⟨supported_by_K_only, supported_by_k_3, hnorm⟩ := trace_house_bound.matrix_to_vector_house_bound h
  have leading_coeff_nonzero : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  refine ⟨Real.log supported_by_K_only + 8 + 4 * sigma_embedding_s_component, by positivity, fun {k} E {Q} hQ hg {j} hj => ?_⟩
  have hp : E.bounded_prime_predicate ((Q : L), 1) := energy_lower_bounds_and_inequality_chains.holds_for_positive_Q h E hg hQ
  have q_pos_2 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_pos_n : 0 < supported_by_K_only * (Q : ℝ) ^ j := mul_pos (by linarith) (pow_pos q_pos_2 j)
  have hN : matrix_bounded_by_entropy_decomposition_determinant (at_4 h.b (toF (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)))) (supported_by_K_only * (Q : ℝ) ^ j) :=
    hnorm _ _ (fun u i => house_bound_by_Q_pow_e hQ j u i)
  have hvol := h.toExt.height_intersection_inequality (E.atom_collection (j + 1)) (field_element_membership h E (j + 1)) _ h_pos_n hN
  rw [toF_integral_basis_eq, lattice_component_shift.lattice_inf_shift h E hp j, ← step_decomposition_step_norm_house h E hp j] at hvol
  have existence_of_differentiable_determinant_function := eval_homogeneous_division_equivalence (E.atom_collection j) (field_element_membership h E j) hQ
  have h_measure_bound_3 := smith_normal_form_elementary_operations.log_q_weight_difference_bound h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := norm_step_equals h E hp j
  have h3 := norm_lower_bound_step_norm_house h E (j + 1)
  have h4 := degree_recurrence h E j
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have h_a4_ne_zero := congrArg (Real.log Q * ·) h4
  have log_bound_8 : Real.log (supported_by_K_only * (Q : ℝ) ^ j) = Real.log supported_by_K_only + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos q_pos_2 j).ne', Real.log_pow]
  rw [log_bound_8, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 h_a4_ne_zero
  have hρ : E.t_pow_r_eq (j + 1) ≤ 1 := by rw [← hlg]; exact norm_of_sub_unit_le_one h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.is_real_vector : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.is_real_vector : (0 : ℝ) ≤ E.is_real_vector)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.is_real_vector : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.is_real_vector := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.is_real_vector : ℝ) + 1) := by nlinarith
  have ell_m4_nonneg : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.is_real_vector : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have one_minus_s_sq : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h_one_le_l : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.is_real_vector : ℝ) + 1)) := le_trans one_minus_s_sq ell_m4_nonneg
  set m : ℝ := (E.is_real_vector : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have h_nonneg_m_l : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le hm1 h_one_le_l
  have log_pow_ineq : Real.log supported_by_K_only * E.t_pow_r_eq (j + 1) ≤ Real.log supported_by_K_only * m * ℓ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) leading_coeff_nonzero
  have filter_eval_clear_denominator : entropy_bound_m (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold entropy_bound_m
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    have h_last_bound_4 : 0 ≤ Real.log (2 * ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
    exact mul_le_mul hjm hl h_last_bound_4 (by positivity)
  have log_le_id : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have h_log_nonneg_30 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_nonneg hd
  have h_log_nonneg_24 : ((j : ℝ) + 1 + 1) * Real.log (Fintype.card h.D) ≤ 2 * m * ℓ :=
    mul_le_mul hjm log_le_id h_log_nonneg_30 (by linarith)
  have h_log_card_bound : sigma_embedding_s_component * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * sigma_embedding_s_component * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have w_neg_one_le_two : (1 : ℝ) * 1 ≤ Fintype.card h.D * m := mul_le_mul hd hm1 zero_le_one (by linarith)
    have four_le_pow_d : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have h_ch_2 : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    have hl : Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 2 * ℓ := by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 four_le_pow_d
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring
    have h_last_bound_4 : 0 ≤ Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    calc sigma_embedding_s_component * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ sigma_embedding_s_component * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 h_l_nonneg) hl h_last_bound_4 (by positivity)
      _ = 4 * sigma_embedding_s_component * m * ℓ := by ring
  linarith

end step_norm_house
end additive_combinatorics_sieve.Field
