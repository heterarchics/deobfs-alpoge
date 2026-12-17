module
public import Proofs.choice_witness_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open bounded_approximation_arrays

lemma nonempty_additive_equiv_sum (m l : ℕ) : Nonempty (bool_vec m × bool_vec l ≃+ bool_vec (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : large_params_struct}

private lemma height_function_piecewise_definition (j : ℕ) : (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.eq_pow_two_4 else if j < P.total_index_bound k then P.eq_pow_two_2 else P.h := rfl
private lemma i1_lower_bound : 1 ≤ P.i₁ k := by unfold large_params_struct.i₁; omega
private lemma i1_leq_upper_breakpoint : P.i₁ k ≤ P.total_index_bound k := by unfold large_params_struct.total_index_bound; omega

lemma flat_at_level_one (h : valid_params_probabilistic_independence_bounds k pair_four_eq_neg_2 P) : (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k).Flat 1 (1 + k.e * P.I₁) P.eq_pow_two_4 :=
  ⟨le_rfl, by rw [height_function_piecewise_definition, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [height_function_piecewise_definition, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma flat_at_level_i1 (h : valid_params_probabilistic_independence_bounds k pair_four_eq_neg_2 P) : (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k).Flat (P.i₁ k) (P.total_index_bound k) P.eq_pow_two_2 := by
  have := i1_lower_bound (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [height_function_piecewise_definition, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [height_function_piecewise_definition, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [height_function_piecewise_definition, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma flat_above_upper_breakpoint (r) : (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k).Flat (P.total_index_bound k + 1) r P.h := by
  have := i1_lower_bound (k := k) (P := P); have := i1_leq_upper_breakpoint (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [height_function_piecewise_definition, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma box_parameter.le_reflexive (p : box_parameter) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma box_parameter.zero_plus_le (p : box_parameter) : box_parameter.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma box_parameter.zero_add_identity (p : box_parameter) : (⟨0, 0, 0, 0, 0⟩ + p : box_parameter).bounded_complexity_in_range = p.bounded_complexity_in_range := zero_add _

lemma pi_type_reindex_split (h : valid_params_probabilistic_independence_bounds k pair_four_eq_neg_2 P) (X : frame_dual_condition pair_four_eq_neg_2.x pair_four_eq_neg_2.C pair_four_eq_neg_2.C₂) (Y : frame_prop_condition pair_four_eq_neg_2.e' pair_four_eq_neg_2.x pair_four_eq_neg_2.C pair_four_eq_neg_2.C₃) (hK : 0 < pair_four_eq_neg_2.K) {φ}
    (hφ : sign_type_approximability (pair_four_eq_neg_2.x + 1) pair_four_eq_neg_2.K P.C₀ P.C₀' pair_four_eq_neg_2.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.option_eval_logheight * 2 + P.rescale_modulus)))) (h2 : card J₂ ≤ P.W₀ + P.weight_bracket_coefficients)
    (h3 : card Kv ≤ P.sum_problem_instance_parameters k) (i) (hi : P.total_index_bound k + 1 ≤ i) (hr : i + (P.bounded_function_finset k pair_four_eq_neg_2).bounded_complexity_in_range ≤ P.r k pair_four_eq_neg_2) :
    @Box _ _ (P.define_val_composition k pair_four_eq_neg_2 φ) (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k) P.h i (P.bounded_function_finset k pair_four_eq_neg_2) _ (both
      (product_no_Q_index (T := P.T) (J := J₁) (coproduct_type := Fin P.T ⊕ Fin P.T) (Kv := bool_vec (P.l + 1)))
      (both (product_no_Q_index (J := J₂) (coproduct_type := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (product_without_bool_split (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.ceil_t_pow))) (coproduct_type := Fin (P.ceil_t_pow - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.define_val_composition k pair_four_eq_neg_2 φ
  have env : flatness_parameters_condition (P.define_val_composition k pair_four_eq_neg_2 φ) (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k) pair_four_eq_neg_2.x pair_four_eq_neg_2.C P.T P.h (P.total_index_bound k + 1) (P.r k pair_four_eq_neg_2) P.v₀ pair_four_eq_neg_2.K P.n :=
    ⟨flat_above_upper_breakpoint _, h.delta_le_v0_times_two_pow_T, h.T_ge_ten_pow_eight, h.n_is_positive_choice_cardinality_bounds, h.n_le_T_choice_cardinality_bounds_3, hK, P.C₀, P.C₀', pair_four_eq_neg_2.β, φ, hφ,
      fun j h1 h2 => (Val.val_index_in_range h1 h2).mono Val.val_le_self_join, h.bound_256C_h_le_C0_v0_2T, h.bound_512C_sq_le_C0, h.bound_256C_sq_x_beta_le_C0prime, h.bound_C0_C0prime_beta_times_n_le_D⟩
  have e0 : (P.weighted_assignment_eval pair_four_eq_neg_2 (2 ^ (P.l + 1))).bounded_complexity_in_range = 3 * P.log2_T_plus_one := rfl
  have e1 : (P.weighted_assignment_eval pair_four_eq_neg_2 (P.sum_problem_instance_parameters k)).bounded_complexity_in_range = 3 * P.log2_T_plus_one := rfl
  have bounded_rational_projection_from_linear_map : (P.tuple_x pair_four_eq_neg_2).bounded_complexity_in_range = P.lam := rfl
  have e2 : (P.weighted_assignment_eval pair_four_eq_neg_2 (P.sum_problem_instance_parameters k) + P.tuple_x pair_four_eq_neg_2).bounded_complexity_in_range = 3 * P.log2_T_plus_one + P.lam := rfl
  have eval_rename_sum_inr_eq_aeval_map : (P.bounded_function_finset k pair_four_eq_neg_2).bounded_complexity_in_range = 3 * P.log2_T_plus_one + (3 * P.log2_T_plus_one + P.lam) := rfl
  have hF := flat_above_upper_breakpoint (k := k) (P := P) (P.r k pair_four_eq_neg_2)
  have sl2_triple_module_conversion := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.log2_T_plus_one hi (by omega) rfl h.bound_3T_pow_C2_le_2_l1 h.bound_card_terms_times_2_l1_le_v h.bound_2_3T4_C2_times_2_l1_le_v h.bound_C2_v0_le_v
    h.bound_C2_v_le_2_T J₁ (Fin P.T ⊕ Fin P.T) (bool_vec (P.l + 1)) h1 (by simp) (by simp)
  have etale_lifting := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.log2_T_plus_one + 0)) (P.W₀ + P.weight_bracket_coefficients) (P.T + P.T) (P.sum_problem_instance_parameters k) P.v P.log2_T_plus_one (by omega)
    (by omega) rfl h.triple_T_pow_C2_le_sum_term h.bound_W0_times_le_v h.bound_2_3T4_C2_times_le_v h.bound_C2_v0_le_v h.bound_C2_v_le_2_T J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have complex_p_adic_instances := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.log2_T_plus_one + 0) + (3 * P.log2_T_plus_one + 0)) P.W₃ P.ceil_t_pow P.kt P.z P.lam P.v (by omega)
    (by omega) h.ceil_t_pow_le_T h.sq_ceil_t_pow_le_z_pow_e_prime h.C3_le_z_choice_cardinality_bounds_3 h.log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_3 h.C3_mul_n_plus_log2T_sq_le_kt h.W3_pow2w_le_v h.pow_T_half_mul_T_powC3_le_v h.C3_mul_v0_le_v h.z2_lam_v_le_2T (Fin P.W₃) (Fin (2 ^ (2 * P.ceil_t_pow)))
    (Fin (P.ceil_t_pow - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_ceil_t_pow; simp; omega)
  have approximation_step_ten : ∀ {J coproduct_type Kv : Type} (x : bool_vec P.T → J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F), is_sign_type_value (product_no_Q_index x) := fun _ => is_sign_type_value.of_submodule _
  have gaussian_sum : ∀ x, is_sign_type_value (product_without_bool_split (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.ceil_t_pow))) (coproduct_type := Fin (P.ceil_t_pow - 2))
    (Kv := Fin 2) x) := fun _ => is_sign_type_value.prod_finite fun _ => is_sign_type_value.prod_finite fun _ => is_sign_type_value.of_submodule _
  exact Box.both sl2_triple_module_conversion (Box.both etale_lifting complex_p_adic_instances approximation_step_ten gaussian_sum (hF.comp_2 (by omega) (by omega) (by omega))) approximation_step_ten
    (fun x => (approximation_step_ten _).mul (gaussian_sum _)) (hF.comp_2 hi (by omega) (by omega))

lemma index_block (h : valid_params_probabilistic_independence_bounds k pair_four_eq_neg_2 P) (L : iterate_bound_arithmetic k.a k.e k.K k.n₀) (X : frame_dual_condition pair_four_eq_neg_2.x pair_four_eq_neg_2.C pair_four_eq_neg_2.C₂) (Y : frame_prop_condition pair_four_eq_neg_2.e' pair_four_eq_neg_2.x pair_four_eq_neg_2.C pair_four_eq_neg_2.C₃)
    (hK : 0 < pair_four_eq_neg_2.K) {φ} (hφ : sign_type_approximability (pair_four_eq_neg_2.x + 1) pair_four_eq_neg_2.K P.C₀ P.C₀' pair_four_eq_neg_2.β P.n φ) {V₁ : Val} {E : (P.combined_type_problem_instance_parameters_2 k → F) → valuation_and_derivative_properties}
    (v1 : V₁.valid_encoding_structure_conditional_midpoint_protocol P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.taylor_coefficient_matrix ≤ 2 * (k.e * P.I₁))
    (hE : @expressible_by_small_circuit V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @box_decomposition_property (P.define_val_composition k pair_four_eq_neg_2 φ) (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k) (P.bundle k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.total_index_bound k + 1) (P.r k pair_four_eq_neg_2) (P.p k pair_four_eq_neg_2) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have h_pow_2 : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.total_index_bound k := by simp only [large_params_struct.total_index_bound, large_params_struct.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := nonempty_additive_equiv_sum P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, h_e_eq_zero, h_sym, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.index_type_d P.eq_pow_two_3 P.upper_triangular_forces_zero_column
    (k.a * P.I₂ + 1) P.γ₂ P.weight_eq (v1.mono le_rfl le_rfl (by omega)) h.i_two_ge_one (by rw [v2]; exact h.alpha_plus_three_le_two_pow_i_two) h.index_type_d_lower_bound_one h.k_times_index_type_d_bounded_by h.choice_cubic_bound
    h.divides_power_of_two h.k_times_bounded_by_power_of_two h.choice_triple_product_bound_choice_cardinality_bounds_3 h.gamma_two_lower_bound_one h.gamma2_upper_bound_by_two_pow_I2 le_rfl (by
      rw [card_formula_circuit_complexity_encoding_3, v2]; have := h.choice_complex_inequality; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.combined_type_problem_instance_parameters_2 k)
    ⟨P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k, P.eq_pow_two_2, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.idx_2 h.y2_lower_bound_by_one h.card_combined_type_le_y2
    (by rw [v2]; rfl) (by rw [v2]; exact h.choice_y2_power_bound) h.choice_sigma3_bound h.D1 rfl
    ((flat_at_level_i1 h).comp_2 (by simp only [large_params_struct.i₁]; omega) (by omega) (by omega)) h.choice_combined_upper_bound h.choice_structural_property h.choice_final_inequality h.bound_on_scaled_n2
    (fun x => ∏ g, E (x g)) (@complexity_class_axioms_circuit_complexity_encoding_3.loc V₁ (@frobenius_power_apply V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' h_e_eq_zero h_sym hS'
  let e : bool_vec (P.T₂ + P.l₂) × P.combined_type_problem_instance_parameters_2 k ≃ (P.combined_type_problem_instance_parameters_2 k × bool_vec P.T₂) × bool_vec P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (bool_vec (P.T₂ + P.l₂) × P.combined_type_problem_instance_parameters_2 k) = P.scaled_card_term k := by simp [large_params_struct.scaled_card_term]
  have hN := decomposition_size_bound (Λ := P.Λ) e (f := fun x : bool_vec (P.T₂ + P.l₂) × P.combined_type_problem_instance_parameters_2 k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.bound_sum_below_lambda b) h.scaled_n2_term_below_lambda h.q2_le_lambda_exponential_bound
  let _ : Val := P.define_val_composition k pair_four_eq_neg_2 φ
  have hR := decomposition_implies_complexity_bound (T := P.T) (weight_bracket_coefficients := P.weight_bracket_coefficients) (x := P.x₂) (Q := Fin P.W₀) hN h_e_eq_zero h.T_ge_ten_pow_eight (by simp) h.sigma2_sigma3_bound
    (by simpa using h.polynomial_T_bound_x2) h.x2_le_T_exponential_bound (by simpa [large_params_struct.scaled_n2_term] using h.W0_le_T)
  have valuation_compat := hR.mono (c' := P.c + (P.sign_at_real_places k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.c_le_c2; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact box_parameter.le_reflexive _)
  have left_kernel_of_one_minus_eps : card (Fin P.W₀ × Fin (P.idx_2 false) ⊕ Fin P.weight_bracket_coefficients × Fin (P.idx_2 true)) = P.linear_combination_problem_instance_parameters := by simp [large_params_struct.linear_combination_problem_instance_parameters, large_params_struct.idx_2]
  have hs : (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k).s = P.s := rfl
  have preservation : (P.p₂ k).cm = 0 := rfl
  have pade_approx_main := key_value_decomposition (V := P.define_val_composition k pair_four_eq_neg_2 φ) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms := P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.sign_at_real_places k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.eq_pow_two_2) (D₁ := P.D₁) (m := P.complex_bound_term k) (d := P.d) (k := P.ceil_t_pow) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.idx_2 false) ⊕ Fin P.weight_bracket_coefficients × Fin (P.idx_2 true)) (E := E')
    h_sym h.zero_lt_D_one h.d1 h.d2 (fun j' hj' => (Val.val_index_in_range (Nat.zero_le _) (by omega)).mono Val.val_le_join_right)
    (by
      show card (P.combined_type_problem_instance_parameters_3 k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.ceil_t_pow
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.total_index_bound k + 1 by omega)
      omega)
    (by rw [left_kernel_of_one_minus_eps]; exact h.linear_combination_bounded_by_exponential) ((flat_at_level_i1 h).comp_2 (by simp only [large_params_struct.i₁]; omega) (by omega) (by omega))
    (by have := h.complex_sum_bounded_by; rw [left_kernel_of_one_minus_eps, hs, preservation]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have h_mono_both := (pade_approx_main.mono le_rfl rfl (q := P.p₃) (by rw [left_kernel_of_one_minus_eps]; exact box_parameter.le_reflexive _)).both
    (k := product_no_Q_index (T := P.T) (J := Fin P.W₀ ⊕ Fin P.weight_bracket_coefficients) (coproduct_type := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.scaled_n2_term k) ⊕ (bool_vec (P.T₂ + P.l₂) × P.combined_type_problem_instance_parameters_2 k))) (fun _ => is_sign_type_value.of_submodule _)
  have opaque_X_property_from_group_data := ((box_property_definition.intro_2 (product_trivial_bound (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (valuation_compat.trans h_mono_both)).mono
    le_rfl (box_parameter.zero_add_identity _) (box_parameter.zero_plus_le _)
  have hP : box_property_definition (P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (box_property_definition.intro_2 (lattice_function_bound_circuit_complexity_encoding (P.bundle k ε ψ cn) (product_of_evaluations_circuit_complexity_encoding E))).trans (opaque_X_property_from_group_data.both (k := product_no_Q_index) (fun _ => is_sign_type_value.of_submodule _))
  have hpe : (P.pre k).bounded_complexity_in_range = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.bundle k ε ψ cn).pair_of_type ≤ card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.option_eval_logheight * 2 + P.rescale_modulus))) := by simp
  have matrix_divisibility_implies_subspace_preservation : card (Fin (P.scaled_n2_term k) ⊕ (bool_vec (P.T₂ + P.l₂) × P.combined_type_problem_instance_parameters_2 k)) ≤ P.sum_problem_instance_parameters k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := main_composition_theorem_circuit_complexity_encoding (h := P.h) (r := P.r k pair_four_eq_neg_2) (i₂ := P.total_index_bound k + 1) (q := P.bounded_function_finset k pair_four_eq_neg_2) hP
    (fun _ => (is_sign_type_value.of_submodule _).mul ((is_sign_type_value.of_submodule _).mul (is_sign_type_value.prod_finite fun _ => is_sign_type_value.prod_finite fun _ => is_sign_type_value.of_submodule _)))
    (by rw [hpe]; omega) (fun i hi hr => pi_type_reindex_split h X Y hK hφ c1 (by simp) matrix_divisibility_implies_subspace_preservation i hi hr)
  rw [hpe] at key
  exact key

end
end entropy_decomposition_determinant.circuit_complexity_encoding
