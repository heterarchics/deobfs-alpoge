module

public import Proofs.diophantine_approximation_thresholds
public import Proofs.sum_elim_scaled_assembly
public import Proofs.root_monotonicity_diophantine
public import Proofs.mgf_diophantine_transfer
public import Proofs.approximation_transfer_2
public import Proofs.valuation_ordering_property
public import Proofs.predicate_height_bounds
public import Proofs.product_family_lift
public import Proofs.nested_torus_reindexing

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_product_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def swap_pi_equiv (N : ℕ) {τ : Type} (q : τ → ℕ) :
    (∀ k : τ × Fin N, ZMod (q k.1)) ≃ (∀ p : Fin N × τ, ZMod (q p.2)) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def reindex_boxed_vector (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)] (y : approximation_data_field_sieve_construction w (Box q)) :
    approximation_data_field_sieve_construction w (∀ k : τ × Fin N, ZMod (q k.1)) :=
  matrix_word_data.preimage_2 (swap_pi_equiv N q) (matrix_word_data.equiv_is_valid (swap_pi_equiv N q)) (lift_box_to_sum N y)

theorem sqrt_sum_const (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem ten_pow_nine_le_pow_seven {Θ : ℝ} (hΘ : 100 ≤ Θ) : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 7 := by
  have reduction_coordinate_height_dichotomy : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
  have h := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by linarith : (0 : ℝ) ≤ Θ)
  calc (10 : ℝ) ^ 9 * Θ ≤ 100 ^ 6 * Θ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    _ ≤ Θ ^ 6 * Θ := h
    _ = Θ ^ 7 := by ring

theorem sqrt_power_bound {n M Θ ε o L : ℝ} (quadratic_form_real_part_nonnegativity : 0 ≤ n) (omega1_relation : 0 ≤ M) (hΘ : 100 ≤ Θ) (hn : n ≤ Θ) (hM : M ≤ Θ)
    (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 1) (h_o_nonneg : 0 ≤ o) (h_eq_image : o ≤ 1) (l_pos : 0 ≤ L) (hL : L ≤ Θ) :
    10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ Θ ^ 3 := by
  have hsn : Real.sqrt n ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hn
  have b_mem_m : Real.sqrt M ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hM
  have h_max_pos : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have main_implication_one_holds_number_theoretic_transfer : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
  have h_a1_ne_zero : 10 ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hν : (Real.sqrt n + ε + 1) * Real.sqrt M ≤ (Real.sqrt Θ + 2) * Real.sqrt Θ :=
    mul_le_mul (by linarith) b_mem_m h_max_pos (by linarith)
  have h_abs_bound_3 : 2 * Real.sqrt Θ + 2 ≤ Θ := by
    have := mul_le_mul_of_nonneg_right h_a1_ne_zero (by linarith : (0 : ℝ) ≤ Real.sqrt Θ)
    linarith
  have hsum : (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 ≤ 2 * Θ := by
    have : (Real.sqrt Θ + 2) * Real.sqrt Θ = Θ + 2 * Real.sqrt Θ := by rw [add_mul, main_implication_one_holds_number_theoretic_transfer, mul_comm 2]
    linarith
  have h0 : 0 ≤ (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 := by positivity
  calc 10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ 10 * (2 * Θ) * Θ :=
        mul_le_mul (by linarith) hL l_pos (by linarith)
    _ = 20 * Θ * Θ := by ring
    _ ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    _ = Θ ^ 3 := by ring

theorem nd_le_hT2_bound {N D h T Θ : ℝ} (hD0 : 0 ≤ D) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (valuation_subring_integral : 0 ≤ T) (h_meet_step : N ≤ T) (h_derivative_extension : D ≤ h * Θ)
    (h_sub_ne_zero : (10 : ℝ) ^ 9 * Θ ≤ T) : N * D ≤ h * T ^ 2 / 10 ^ 9 := by
  rw [le_div_iff₀ (by norm_num)]
  calc N * D * 10 ^ 9 ≤ T * (h * Θ) * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_meet_step h_derivative_extension hD0 valuation_subring_integral) (by norm_num)
    _ = (T * h) * (10 ^ 9 * Θ) := by ring
    _ ≤ (T * h) * T := mul_le_mul_of_nonneg_left h_sub_ne_zero (mul_nonneg valuation_subring_integral height_bound_with_discriminant_height_and_lattice_definitions)
    _ = h * T ^ 2 := by ring

theorem log_product_le_pow {h T Θ : ℝ} (analytic_approx : 1 ≤ T) (hh : T ^ 10 ≤ h) (h_mem_t : Real.log (h * T) ≤ Θ)
    (h_le_smul_symm : Real.log T ≤ Θ) (h2 : 2 * Θ ≤ T) : T ^ 5 * Real.log (h * T ^ 2) ≤ h := by
  have valuation_subring_integral : 0 < T := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (pow_pos valuation_subring_integral _) hh
  have h_log_le_7 : Real.log (h * T ^ 2) ≤ T := by
    rw [show h * T ^ 2 = (h * T) * T by ring, Real.log_mul (by positivity) valuation_subring_integral.ne']
    linarith
  have reduction_coordinate_height_dichotomy : T ^ 6 ≤ T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  calc T ^ 5 * Real.log (h * T ^ 2) ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left h_log_le_7 (by positivity)
    _ = T ^ 6 := by ring
    _ ≤ h := reduction_coordinate_height_dichotomy.trans hh

theorem reindexed_decoding_error_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] {P : τ → grid_function_type}
    {q : τ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ) (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε) (hε0 : 0 ≤ ε)
    (h_cc_nonzero : 0 ≤ η) (J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η P α))
    (h_move_eq_2 : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)
      (η * Real.sqrt (Fintype.card τ)))
    (X : product_finite_type → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : uniform_random_variable X) :
    dist ((reindex_boxed_vector N s.y).Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤
      (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  let V : product_finite_type → Fin N → ∀ α, ZMod (q α) := fun o i α => X o (α, i)
  have hV : uniform_random_variable V :=
    composition_preserves_property_predicate_height_bounds (box_finite_product_slice_is_valid N (q := q)) _
      (composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (swap_pi_equiv N q)) X hX)
  have h1 : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => s.y).Y V)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    corner_distance_structure.iInf_mem_x (fun _ : Fin N => s.Z_satisfies_relation) V hV
  have h2 : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y V)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (η * Real.sqrt (Fintype.card τ)) ^ 2) :=
    corner_distance_structure.iInf_mem_x (fun _ : Fin N => h_move_eq_2) V hV
  have h3 := nested_torus_reindexing_2.nested_torus_reindexing N J X hX
  rw [sqrt_sum_const N _ hε0] at h1
  rw [sqrt_sum_const N _ h_cc_nonzero] at h2
  change dist ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => s.y).Y V)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y V)
  rw [dist_comm ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V)] at ht
  have e : (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + η * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e]
  exact ht.trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
theorem main_existence_theorem_reindexing_and_product_bounds (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}
    {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {P : τ → grid_function_type} {m : ℕ} {q : τ → ℕ}
    [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card τ) → m ≤ sc.n → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
    0 ≤ ε → ε ≤ 1 → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      shift_invariance_bounds (reindex_boxed_vector N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η P α)) (X : product_finite_type → ∀ k : τ × Fin N, ZMod (q k.1)), uniform_random_variable X →
        dist ((reindex_boxed_vector N s.y).Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤
          (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ∀ S Λ em : ℝ, valuation_ordering_property s.y S Λ em → valuation_ordering_property (reindex_boxed_vector N s.y) S (N * Λ) (N * em) := by
  obtain ⟨param_zero, C₁, residue_norm_map, -, Hn⟩ := existence_of_bounded_zero_estimate hH
  obtain ⟨term_coxbla, C₂, galois_orbit_finiteness_2, -, h_approx_common_zero⟩ := existence_of_approximate_common_zero hH
  obtain ⟨h_composition, partial_sum_of_derivative_norms⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence 10
  refine ⟨max param_zero (max term_coxbla h_composition), max (max C₁ C₂) 10, fun ce hce => ?_⟩
  obtain ⟨c₁, h_coeff_exists⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, h_c2_exists⟩ := h_approx_common_zero ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_partial_sum⟩ := partial_sum_of_derivative_norms ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 7), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η τ _ _ _ P m q _ D R o ε N hx hS hmn hP log_two_le_theta_2 r_nonneg h_poly_eval_zero_2 hD0 h_derivative_extension h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem h_inner_product_bound_7 h_meet_step s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have norm_inv_two_complex_le_one : c₂ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₃ _).trans (le_max_right _ _)
  have h_c_sq_bound : 7 ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₃ _).trans (le_max_right _ _)
  have spectrum_map_comp : C₁ ≤ max (max C₁ C₂) 10 := (le_max_left _ _).trans (le_max_left _ _)
  have implication_chain : C₂ ≤ max (max C₁ C₂) 10 := (le_max_right _ _).trans (le_max_left _ _)
  have valuation_bound_6 : 10 ≤ max (max C₁ C₂) 10 := le_max_right _ _
  have hSn := partial_rref_form.mono hx hc1 spectrum_map_comp le_rfl hS
  have h_sum_def_2 := partial_rref_form.mono hx norm_inv_two_complex_le_one implication_chain le_rfl hS
  have h_finite_4 := partial_rref_form.mono hx hc3 valuation_bound_6 le_rfl hS
  obtain ⟨-, -, -, h_proximity, h_lo_bounded, env, hr, -, -, height_product_bound⟩ := h_partial_sum hx h_finite_4
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have b_field : witt_vector_root_data ≤ Θ := hS.w_le_theta
  have h_card_bound_59 : (Fintype.card τ : ℝ) ≤ Θ := hS.step.names
  have ten_pow_seven_le_theta : Θ ^ 7 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound h_c_sq_bound).trans hS.step.pow_le
  have h_theta_pow_bound_3 : Θ ≤ Θ ^ 7 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have h_sub_ne_zero : (10 : ℝ) ^ 9 * Θ ≤ sc.T := (ten_pow_nine_le_pow_seven h_theta_ge_100).trans ten_pow_seven_le_theta
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have log_ge_one : 1 ≤ Real.log sc.T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_log_neg_2 : Real.log sc.T ≤ Θ := env.base_log_T_leq_log_hT.trans b_field
  have hTY : sc.T ≤ sc.Y := by
    have h_exact_normal : sc.T ≤ h * sc.T := by
      have h1 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans height_product_bound
      nlinarith
    linarith
  have h_log_y_eq : 1 ≤ Real.log sc.Y := log_ge_one.trans (Real.log_le_log valuation_subring_integral hTY)
  have n_le_theta : (sc.n : ℝ) ≤ Θ := by
    have h1 := mul_le_mul_of_nonneg_left h_log_y_eq (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)
    linarith [env.h_log_bound_137]
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (pow_pos valuation_subring_integral _) height_product_bound
  have h_exponent_le_one : o ≤ 1 := h_bound_127.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
  have h_rpow_nonneg_2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have term_cyqaoq : (N : ℝ) ≤ sc.T := h_meet_step.trans h_rpow_nonneg_2
  have hσ1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card τ) := Real.one_le_sqrt.mpr hσ1
  refine ⟨?_, fun J X hX => reindexed_decoding_error_bound N s hε0 hS.h_eta_pos_4.le J (h_c2_exists hx h_sum_def_2 hmn hP log_two_le_theta_2 J s.ζ) X hX, ?_⟩
  ·
    have h_red := h_coeff_exists (q := q) hx hSn hmn hP log_two_le_theta_2 h_o_nonneg h_bound_127 hε0 s
    have h_one_le_nu : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o := by
      have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
        (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
      linarith
    have h_nonneg_product_15 : N * D ≤ h * sc.T ^ 2 / 10 ^ 9 := nd_le_hT2_bound hD0 height_bound_with_discriminant_height_and_lattice_definitions.le valuation_subring_integral.le term_cyqaoq h_derivative_extension h_sub_ne_zero
    have h_s_eq : R ^ 2 ≤ N := (pow_le_pow_left₀ r_nonneg h_poly_eval_zero_2 2).trans h_inner_product_bound_7
    have hRT : R ≤ sc.T := by linarith
    have h_intro_var_28 := diophantine_approximation_transfer_predicate_height_bounds hr hRT term_cyqaoq h_nonneg_product_15 s.rat h_red h_s_eq h_one_le_nu
    have h_j_prime := predicate_preserved_under_map (matrix_word_data.equiv_is_valid (swap_pi_equiv N q))
      (predicate_preserved_under_map (box_finite_product_slice_is_valid N (q := q)) h_intro_var_28)
    refine predicate_monotone_upper_predicate_height_bounds h_j_prime ?_ ?_ le_rfl
    · have v_le_bound_expr := sqrt_power_bound (Nat.cast_nonneg sc.n) (Nat.cast_nonneg (Fintype.card τ)) h_theta_ge_100 n_le_theta h_card_bound_59 hε0 epsilon_minus_one_mem
        h_o_nonneg h_exponent_le_one (by linarith) h_log_neg_2
      have valuation_bound_submodule_2 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left v_le_bound_expr valuation_bound_submodule_2
      calc 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) *
            Real.log sc.T = Real.sqrt N *
            (10 * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) * Real.log sc.T) := by ring
        _ ≤ Real.sqrt N * Θ ^ 3 := this
        _ = Θ ^ 3 * Real.sqrt N := by ring
    · have := log_product_le_pow analytic_approx height_product_bound (hS.hT.trans b_field) h_log_neg_2 (by linarith)
      linarith
  ·
    intro S Λ em hm
    exact pullback_predicate_height_bounds _ (pullback_predicate_height_bounds _ (spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound.product_family_property_lift (N := N) (F := fun _ => s.y) fun _ => hm))

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_product_bounds

end
