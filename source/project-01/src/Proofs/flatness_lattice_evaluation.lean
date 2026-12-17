module

public import Proofs.fractional_ring_poly_property

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open bounded_approximation_arrays

lemma free_module_additive_equiv (m l : ℕ) : Nonempty (bool_vec m × bool_vec l ≃+ bool_vec (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (bool_vec m × bool_vec l) (bool_vec (m + l)) (by simp)).toAddEquiv⟩

variable {k : natural_params_struct} {pair_four_eq_neg : extended_params_struct} {P : automorphic_data_axioms}
lemma flatness_base_case (h : sieve_parameter_conditions k pair_four_eq_neg P) : (P.dual_basis_structure_galois_valuation_descent k).Flat 1 (1 + k.e * P.I₁) P.eq_pow_two_4 :=
  ⟨le_rfl, by simpa [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent]; rw [if_neg (by omega), if_pos b']⟩
lemma flatness_inductive_step (h : sieve_parameter_conditions k pair_four_eq_neg P) : (P.dual_basis_structure_galois_valuation_descent k).Flat (P.i₁ k) (P.total_index_bound k) P.eq_pow_two_2 := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold automorphic_data_axioms.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold automorphic_data_axioms.i₁; omega
    simp only [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma flatness_shifted_level (r) : (P.dual_basis_structure_galois_valuation_descent k).Flat (P.total_index_bound k + 1) r P.h := by
  have : P.i₁ k ≤ P.total_index_bound k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent] <;> split_ifs <;> omega

lemma box_existence_main (h : sieve_parameter_conditions k pair_four_eq_neg P) (X : frame_dual_condition pair_four_eq_neg.x pair_four_eq_neg.C pair_four_eq_neg.C₂) (Y : prime_ideal_approximation pair_four_eq_neg.e' pair_four_eq_neg.x pair_four_eq_neg.C pair_four_eq_neg.C₃) (hK : 0 < pair_four_eq_neg.K) {φ}
    (hφ : sign_type_approximability (pair_four_eq_neg.x + 1) pair_four_eq_neg.K P.C₀ P.C₀' pair_four_eq_neg.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.poly_roots_set * 2 + P.hermitian_bilinear_form_pure)))) (h2 : card J₂ ≤ P.W₀ + P.witness_structure_algebraic_independence_closure)
    (h3 : card Kv ≤ P.sum_problem_instance_parameters k) (i) (hi : P.total_index_bound k + 1 ≤ i) (hr : i + (P.bounded_function_finset k pair_four_eq_neg).poly_range_in_domain ≤ P.r k pair_four_eq_neg) :
    @Box _ _ (P.define_val_composition k pair_four_eq_neg φ) (P.dual_basis_structure_galois_valuation_descent k) P.h i (P.bounded_function_finset k pair_four_eq_neg) _ (both
      (product_no_Q_index (T := P.T) (J := J₁) (coproduct_type := Fin P.T ⊕ Fin P.T) (Kv := bool_vec (P.l + 1)))
      (both (product_no_Q_index (J := J₂) (coproduct_type := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (product_without_bool_split (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.ceil_t_pow))) (coproduct_type := Fin (P.ceil_t_pow - 2)) (Kv := Fin 2)))) := by
  let _ := P.define_val_composition k pair_four_eq_neg φ
  have env : flatness_bound_condition (P.define_val_composition k pair_four_eq_neg φ) (P.dual_basis_structure_galois_valuation_descent k) pair_four_eq_neg.x pair_four_eq_neg.C P.T P.h (P.total_index_bound k + 1) (P.r k pair_four_eq_neg) P.v₀ pair_four_eq_neg.K P.n :=
    ⟨flatness_shifted_level _, h.delta_le_v0_times_2T, h.spec_condition_a, h.galois_height_bound_chain, h.n_le_T_choice_cardinality_bounds_2, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.interval_membership a b).mono Val.le_sum_left, h.C_h_le_C0_v0_2T, h.C_squared_le_C0, h.C0prime_lower_bound_refined, h.sum_times_n_le_D⟩
  have e : (P.bounded_function_finset k pair_four_eq_neg).poly_range_in_domain = 3 * P.growth_parameters + 0 + (3 * P.growth_parameters + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J coproduct_type Kv : Type} (x : bool_vec P.T → J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F), is_sign_type_value (product_no_Q_index x) :=
    fun x => is_sign_type_value.is_unit_of_is_unit_submodule _
  have sc : ∀ x, is_sign_type_value (product_without_bool_split (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.ceil_t_pow))) (coproduct_type := Fin (P.ceil_t_pow - 2))
    (Kv := Fin 2) x) := fun x => is_sign_type_value.prod_2 fun _ => is_sign_type_value.prod_2 fun _ => is_sign_type_value.is_unit_of_is_unit_submodule _
  have box_power := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.growth_parameters hi (by omega) rfl h.threeT_pow_C2_le_2l h.card_times_2l_le_v h.exp_3T4_C2_le_v h.C2_v0_le_v h.C2_v_le_2T
    J₁ (Fin P.T ⊕ Fin P.T) (bool_vec (P.l + 1)) h1 (by simp) (by simp)
  have box_scalar_multiple := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.growth_parameters + 0)) _ (P.T + P.T) _ P.v P.growth_parameters (by omega) (by omega) rfl h.triple_T_pow_c2_le h.w0_plus_times_le_v
    h.pow_exp_3T_over4_plus_C2_times_le_v h.C2_v0_le_v h.C2_v_le_2T J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have card_le_two_pow_threshold := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.growth_parameters + 0) + (3 * P.growth_parameters + 0)) P.W₃ P.ceil_t_pow P.kt P.z P.lam P.v (by omega)
    (by omega) h.le_T_choice_cardinality_bounds h.sq_le_z_pow_eprime h.C3_le_z_choice_cardinality_bounds_2 h.log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_2 h.C3_times_n_plus_log2T_sq_le_kt h.W3_pow_2_times_plus1_le_v h.pow_exp_T_half_plus_2_plus_kt_times_T_pow_C3_le_v h.C3_times_v0_le_v h.z_sq_times_lam_times_v_le_2_pow_T (Fin P.W₃) (Fin (2 ^ (2 * P.ceil_t_pow)))
    (Fin (P.ceil_t_pow - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_2; simp; omega)
  exact box_power.both (box_scalar_multiple.both card_le_two_pow_threshold (sp (ι := Unit)) sc ((flatness_shifted_level (P.r k pair_four_eq_neg)).sub_2 (by omega) (by omega) (by
    change _ + (3 * P.growth_parameters + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((flatness_shifted_level (P.r k pair_four_eq_neg)).sub_2 hi (by omega) hr)

lemma canonical_chain (h : sieve_parameter_conditions k pair_four_eq_neg P) (L : bounded_by_iterate_transcendence_lift_instances k.a k.e k.K k.n₀) (X : frame_dual_condition pair_four_eq_neg.x pair_four_eq_neg.C pair_four_eq_neg.C₂) (Y : prime_ideal_approximation pair_four_eq_neg.e' pair_four_eq_neg.x pair_four_eq_neg.C pair_four_eq_neg.C₃)
    (hK : 0 < pair_four_eq_neg.K) {φ} (hφ : sign_type_approximability (pair_four_eq_neg.x + 1) pair_four_eq_neg.K P.C₀ P.C₀' pair_four_eq_neg.β P.n φ) {V₁ : Val} {E : (P.combined_type_problem_instance_parameters_2 k → F) → weight_data}
    (v1 : V₁.density_condition_good_points_density P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.character_type ≤ 2 * (k.e * P.I₁))
    (hE : @is_pi_partial_homeomorph V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @box_decomposition_property (P.define_val_composition k pair_four_eq_neg φ) (P.dual_basis_structure_galois_valuation_descent k) (P.bundle k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.total_index_bound k + 1) (P.r k pair_four_eq_neg) (P.p k pair_four_eq_neg) := by
  obtain ⟨ε₂⟩ := free_module_additive_equiv P.T₂ P.l₂
  have transition_jacobian_identity : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.total_index_bound k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold automorphic_data_axioms.total_index_bound; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, period_matrix_col0, period_matrix_col1, -, third_moment_residual⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.index_type_d P.eq_pow_two_3 P.upper_triangular_forces_zero_column
    (k.a * P.I₂ + 1) P.γ₂ P.weight_eq (v1.mono le_rfl le_rfl (by omega)) h.choice_I2_lower_bound (v2 ▸ h.choice_alpha_exponential_bound) h.choice_lower_bound h.choice_K_times_bound_choice_cardinality_bounds_2 h.choice_n0_cubic_bound h.choice_divides_power_of_two h.choice_K_times_bound_choice_cardinality_bounds_3 h.choice_triple_product_bound_choice_cardinality_bounds_2 h.gamma_two_lower_bound
    h.gamma_two_upper_bound le_rfl (lt_of_le_of_lt (by rw [card_formula_circuit_complexity_encoding_2, v2]; gcongr) h.exponential_growth_bound_choice_cardinality_bounds)
  have s1 := third_moment_residual P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.combined_type_problem_instance_parameters_2 k) ⟨P.dual_basis_structure_galois_valuation_descent k, P.eq_pow_two_2, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.idx_2 h.y_two_lower_bound h.cardinality_bounded_by_y_two (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.alpha_y_two_exponential_bound) h.sigma_three_exponential_bound h.D1 rfl ((flatness_inductive_step h).sub_2 (by omega) (by omega) (by omega))
    h.composite_upper_bound h.predicate_application h.n_two_gamma_two_inequality h.sixteen_a_exponential_bound _ (@complexity_class_axioms_circuit_complexity_encoding_2.loc V₁ (@frobenius_power_apply V₁) _ _ _ _ hE)
  clear third_moment_residual
  revert E'
  rw [v2]
  intro E' period_matrix_col0 period_matrix_col1 s1
  let _ := P.define_val_composition k pair_four_eq_neg φ
  have cast_to_complex : card (bool_vec (P.T₂ + P.l₂) × P.combined_type_problem_instance_parameters_2 k) = P.scaled_card_term k := by simp [automorphic_data_axioms.scaled_card_term]
  have s2 := decomposition_existence_circuit_complexity_encoding_2 (X := bool_vec (P.T₂ + P.l₂) × P.combined_type_problem_instance_parameters_2 k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (cast_to_complex ▸ h.uniform_lambda_bound) h.lambda_bound h.q_two_lambda_bound
  have main_theorem_chain_2_main_implication_chains := main_complexity_bound_circuit_complexity_encoding_2 (T := P.T) (Q := Fin P.W₀) s2 period_matrix_col0 h.spec_condition_a (by simp) h.sigma_two_sigma_three_bound (by simpa using h.t_power_five_bound) h.x2_le_two_pow_T
    (by simpa [automorphic_data_axioms.scaled_n2_term] using h.W0_times_le_two_pow_T)
  have vec_to_int : card (Fin P.W₀ × Fin (P.idx_2 false) ⊕ Fin P.witness_structure_algebraic_independence_closure × Fin (P.idx_2 true)) = P.linear_combination_problem_instance_parameters := by simp [automorphic_data_axioms.linear_combination_problem_instance_parameters, automorphic_data_axioms.idx_2]
  have main_theorem_chain_3_main_implication_chains := lookup_at_index (dual_basis_structure_galois_valuation_descent := P.dual_basis_structure_galois_valuation_descent k) (T := P.T) (W := P.W₃) (k := P.ceil_t_pow)
    (J := Fin P.W₀ × Fin (P.idx_2 false) ⊕ Fin P.witness_structure_algebraic_independence_closure × Fin (P.idx_2 true))
    (c := P.c + (P.transition_matrix_entry k + (P.p₂ k).S) * 2 ^ P.T) period_matrix_col1 h.norm_quotient_bound h.d1 h.d2
    (fun i hi => (Val.interval_membership i.zero_le (by omega)).mono Val.le_sum_right)
    (le_trans (by gcongr; omega) h.d3) (vec_to_int ▸ h.two_le_W3_two_pow_2) ((flatness_inductive_step h).sub_2 (by omega) (by omega) (by omega)) (vec_to_int ▸ h.complex_sum_le)
  rw [cast_to_complex, Fintype.card_fin] at main_theorem_chain_2_main_implication_chains
  rw [vec_to_int] at main_theorem_chain_3_main_implication_chains
  have hypotheses_implication_chain : exterior_clifford_module_structure (P.dual_basis_structure_galois_valuation_descent k) (P.i₁ k + j * P.k₁ k) (P.c + P.transition_matrix_entry k * 2 ^ P.T) (P.p₂ k + P.p₃) (product_of_evaluations_circuit_complexity_encoding (J := P.W_x_T_l) E) _ :=
    ((exterior_clifford_module_structure.of_le_pow_two (product_expansion_trivial E)).trans ((((main_theorem_chain_2_main_implication_chains.mono (q := P.p₂ k) h.c_plus_times_two_pow_T_le_c2 rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((main_theorem_chain_3_main_implication_chains.both fun _ => is_sign_type_value.is_unit_of_is_unit_submodule _).mono (q := P.p₃) (by simp [automorphic_data_axioms.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have e6_weight_finset : exterior_clifford_module_structure (P.dual_basis_structure_galois_valuation_descent k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.bundle k ε ψ cn).stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E)) _ :=
    (exterior_clifford_module_structure.of_le_pow_two (card_bound_with_both (P.bundle k ε ψ cn) _)).trans (hypotheses_implication_chain.both fun _ => is_sign_type_value.is_unit_of_is_unit_submodule _)
  have phi_preserves_sum_condition : (P.pre k).poly_range_in_domain = P.k₁ k := Nat.zero_add _
  have := box_decomposition_from_relation (h := P.h) (i₂ := P.total_index_bound k + 1) (r := P.r k pair_four_eq_neg) e6_weight_finset (fun x => (is_sign_type_value.is_unit_of_is_unit_submodule _).mul ((is_sign_type_value.is_unit_of_is_unit_submodule _).mul
    (is_sign_type_value.prod_2 fun _ => is_sign_type_value.prod_2 fun _ => is_sign_type_value.is_unit_of_is_unit_submodule _))) (by omega) fun i a b =>
    box_existence_main h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, cast_to_complex]; rfl) i a b
  rwa [phi_preserves_sum_condition] at this

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
