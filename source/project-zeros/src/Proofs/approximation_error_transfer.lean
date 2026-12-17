module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.approximation_construction
public import Proofs.multicomplex_approximation
public import Proofs.approximation_transfer_2
public import Proofs.locality_smoothed_measure
public import Proofs.sieve_multilinear_bound
public import Proofs.polynomial_identity_modular
public import Proofs.main_approximation_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.approximation_counting_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter

open Classical

open spectral_character_approximation.cone_evaluation_bounds (option_int_type)

theorem relation_transitivity_approximation_counting_estimates {Γ : Type} [Fintype Γ] {w : main_construction_data_additive_combinatorics_sieve} {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (h' : corner_distance_structure y' y'' e') : corner_distance_structure y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem relation_error_monotonicity {Γ : Type} [Fintype Γ] {w : main_construction_data_additive_combinatorics_sieve} {y y' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (he : e ≤ e') : corner_distance_structure y y' e' := fun X hX => (h X hX).trans he

theorem base_case_vector : good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩

theorem weighted_sum_error_bound_approximation_counting_estimates {Γ : Type} [Fintype Γ] {w : main_construction_data_additive_combinatorics_sieve} {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ)
    {z z' : option_int_type → approximation_data_field_sieve_construction w Γ} (h : ∀ v, corner_distance_structure (z v) (z' v) 0) :
    corner_distance_structure (scaled_combination_filter ϖ R z) (scaled_combination_filter ϖ R z') (6 * (ϖ : ℝ)⁻¹) := by
  have h1 := corner_distance_structure.to_multilinear_map fin3_embedding_injective base_case_vector (by norm_num) hϖ R
    (z := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i)))
    (z' := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z' (example_values i))) (e := 0)
    (fun i => by
      have := corner_distance_structure.smul (mk_renaming_perm (example_values i)) (h (example_values i))
      rw [mul_zero] at this
      exact this)
  intro X hX
  have h2 := corner_distance_structure.smul 3 h1 X hX
  unfold scaled_combination_filter
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem scalar_inverse_swap {Γ : Type} [Fintype Γ] {w : main_construction_data_additive_combinatorics_sieve} {c : ℝ≥0} (hc : c ≠ 0) {Z P : approximation_data_field_sieve_construction w Γ}
    (h : corner_distance_structure (approximation_data_field_sieve_construction.smul c⁻¹ Z) P 0) : corner_distance_structure Z (approximation_data_field_sieve_construction.smul c P) 0 := by
  intro X hX
  have e0 : c⁻¹ • Z.Y X = P.Y X := dist_le_zero.1 (h X hX)
  show dist (Z.Y X) (c • P.Y X) ≤ 0
  rw [← e0, smul_smul, mul_inv_cancel₀ hc, one_smul, dist_self]

theorem parameter_inequality_approximation_counting_estimates {Y T τ h Q : ℝ} {n c : ℕ} (h_r_bound_le_qy : 1 ≤ Y) (h_sc_lower_bound : 100 ≤ T) (norm_le_one_2 : 100 * T ≤ h) (hc : 2 ≤ c)
    (hτ : T * h⁻¹ ≤ τ) (hQ : Y ^ (3 * n) * (h * T) ^ c ≤ Q) : 10 * Y ^ n * T ≤ τ * Q := by
  have valuation_subring_integral : 0 < T := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have g_nonzero_tau : 0 ≤ τ := le_trans (by positivity) hτ
  have e1 : Y ^ n ≤ Y ^ (3 * n) := pow_le_pow_right₀ h_r_bound_le_qy (by omega)
  have one_le_ht : (1 : ℝ) ≤ h * T := by nlinarith
  have e2 : (h * T) ^ 2 ≤ (h * T) ^ c := pow_le_pow_right₀ one_le_ht hc
  have eval_rename_sum_inr_eq_aeval_map : 10 * h ≤ (h * T) ^ 2 := by nlinarith
  have h_pos_10 : 0 < Y ^ n := by positivity
  have key : 10 * h * Y ^ n ≤ Y ^ (3 * n) * (h * T) ^ c := by
    calc 10 * h * Y ^ n ≤ (h * T) ^ c * Y ^ (3 * n) := mul_le_mul (eval_rename_sum_inr_eq_aeval_map.trans e2) e1 h_pos_10.le (by positivity)
      _ = _ := by ring
  calc 10 * Y ^ n * T = (T * h⁻¹) * (10 * h * Y ^ n) := by
        rw [show (T * h⁻¹) * (10 * h * Y ^ n) = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ height_bound_with_discriminant_height_and_lattice_definitions.ne',
          mul_one]
    _ ≤ τ * (Y ^ (3 * n) * (h * T) ^ c) := mul_le_mul hτ key (by positivity) g_nonzero_tau
    _ ≤ τ * Q := mul_le_mul_of_nonneg_left hQ g_nonzero_tau

set_option maxHeartbeats 800000 in
theorem main_approximation_theorem_approximation_counting_estimates (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → zmod_equidistribution_main.sieve_condition sc → Nonempty σ₀ →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : ∀ a : σ₀, w.field_sieve_data sc Q₁ ((grid_function_type.exists_J_prime_halved (g a)).iterative_join h η))
      (J₀ : ∀ α : σ₀ × Fin (r + 1), w.field_sieve_data sc Q₀ ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η)),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      corner_distance_structure (scaled_combination_filter (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1_homogeneous, hN⟩ := main_approximation_bound_2.main_approximation_bound_main_approximation_bound_3 hH hT
  refine ⟨e1_homogeneous, fun ce hce A => ?_⟩
  obtain ⟨c1, hN⟩ := hN ce hce (A + 1)
  refine ⟨max c1 (⌈729 * (|A| + 3)⌉₊ + 2000), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have norm_inv_two_complex_le_one : ⌈729 * (|A| + 3)⌉₊ + 2000 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η m r σ₀ _ _ g graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_omega_tends_zero kernel_nonzero_2 Q₁ Q₀ _ _ hQ nonvanishing_log_representation prod_monic J J₀ R' choose_r_prime h_r_prime_ge_two
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := matrix_reduction.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have c0_plus_one_bound : 2000 ≤ c := by omega
  have h_scaled_bound_le_threshold : Θ ^ c ≤ sc.T := matrix_reduction.pow_le
  have h_remaining_34 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) h_scaled_bound_le_threshold
  have h_bound_chain : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) graded_ring_inst.t_pow_le_h
  have norm_le_one_2 : 100 * sc.T ≤ h := by nlinarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have wronskian_valuation_bounds_2 : h ≤ sc.G := by
    have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le analytic_approx
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_mem_t (by omega)
      _ ≤ sc.G := graded_ring_inst.threshold_bound_5
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_half_period_def
  have h_varpi_pos_2 : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_varpi_ne_zero : 0 < ϖ := by rw [← NNReal.coe_pos, h_varpi_pos_2]; positivity
  have h_open_condition : sc.T ≤ ϖ := by rw [h_varpi_pos_2]; nlinarith
  have h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G := by rw [h_varpi_pos_2]; nlinarith
  have scaled_torsion_identity : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have pos_diff_sum : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [scaled_torsion_identity]; nlinarith
  have h_fixes_mem : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [scaled_torsion_identity]; nlinarith
  have h_card_bound_59 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := matrix_reduction.names
  have h_sigma_theta_unit : (Fintype.card σ₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_fixes_mem) h_card_bound_59
  have r_le_theta : (r : ℝ) + 1 ≤ Θ := le_trans (by exact_mod_cast hrM) h_card_bound_59
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
    have e : ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc Θ ^ 2 = ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := e.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have theta_plus_four_le : Θ + 3 ≤ Θ ^ 2 := by nlinarith
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have main_conjunction_third_group_holds : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_zero, add_zero]; linarith
  have nonempty_set : sc.ω.S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hS => by
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := nonempty_set
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.prime_lower_bound_2 P hP) (sc.scaled_component_has P hP).2
  have hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ :=
    parameter_inequality_approximation_counting_estimates (by linarith) h_sc_lower_bound norm_le_one_2 (by omega) graded_ring_inst.h_bound_le_tau prod_monic
  have hQ' : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 ≤ Q₁ := by
    have : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 = (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
    rw [this]; exact hQ
  have h_varpi_bound_2 : (ϖ : ℝ) * sc.G ^ 2 ≤ R' := by rw [h_varpi_pos_2]; exact choose_r_prime
  have hB := normalization_structure.main_construction_approximation h_omega_tends_zero (fun a => (J a).iterative_join) (fun a => (J a).le_one) J main_conjunction_third_group_holds hnm hQ'
    nonvanishing_log_representation hq' h_open_condition h_varpi_le_sc h_varpi_bound_2 (le_refl (Fintype.card σ₀ * R'))
  have hρ : ∀ v, normalization_structure.optional_nnreal_val 0 v = 0 := by intro v; cases v <;> simp [normalization_structure.optional_nnreal_val]
  have hA := weighted_sum_error_bound_approximation_counting_estimates h_varpi_ne_zero (Fintype.card σ₀ * R')
    (z := fun v => sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
      (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
    (z' := fun v => sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v (normalization_structure.optional_nnreal_val 0 v)
      (sieve_equidistribution.scaled_zmod_module (Q := fun _ : σ₀ × Fin (r + 1) => Q₁) (normalization_structure.optional_nnreal_val 0 v) fun α => J α.1))
    (fun v => by
      dsimp only
      rw [hρ v]
      exact sieve_equidistribution.transform_preserves_approximation v 0 (sieve_support_bounds.sieve_multilinear_bound w r J))
  have bound_holds : ∀ a, corner_distance_structure (normalization_structure.construct_from_J r 0 (J a) Q₀ ϖ R')
      (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (r + 1) => (J₀ (a, β.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (Θ ^ (-(A + 1))) := fun a =>
    hN c hc1 Θ B x w sc h η m r (Fintype.card (σ₀ × Fin (r + 1))) (g a) graded_ring_inst matrix_reduction hrM h1r hrm hmn
      ⟨fun _ k => h_intro_ctx.1 a k, fun _ k => h_intro_ctx.2 a k⟩ h_omega_tends_zero Q₁ Q₀ hQ nonvanishing_log_representation prod_monic (J a) (fun l => J₀ (a, l)) R'
      choose_r_prime h_r_prime_ge_two
  have h_ten_r_ne_zero : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have hE := scalar_inverse_swap h_ten_r_ne_zero
    (sieve_support_bounds.polynomial_identity_modular w r h1r (q' := Q₀) fun a l => (J₀ (a, l)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
  set ε : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ 6)) with set_eps
  have h_approx_bound_15 : zmod_equidistribution_main.sieve_decay_power sc 6 = ε := rfl
  have hu : (ϖ : ℝ)⁻¹ ≤ ε := by
    have h1 : (ϖ : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ valuation_subring_integral h_open_condition
    have h2 : sc.T⁻¹ ≤ ε := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  have h_eps_sum_bound : ε * 10 ^ 6 ≤ Θ ^ (-A) := by
    have h1 : ε ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h_scaled_bound_le_threshold (by norm_num)
    have h2 : (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) = Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le]; ring_nf
    have hermitian_matrix_eq : (729 * (|A| + 3) : ℝ) ≤ c :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈729 * (|A| + 3)⌉₊ ≤ c by omega))
    have h3 : Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) ≤ Θ ^ (-(A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by have := le_abs_self A; nlinarith)
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 3)) * Θ ^ ((3 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_cast_nonneg_4]; congr 1; push_cast; ring
    rw [Real.rpow_natCast] at hsplit
    have theta_cubed_bound : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
      calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
        _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 3
    have hp : 0 ≤ Θ ^ (-(A + 3)) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
    rw [h2] at h1
    nlinarith
  have hxA : Θ ^ (-(A + 1)) * 100 ≤ Θ ^ (-A) := by
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 1)) * Θ ^ ((1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_cast_nonneg_4]; congr 1; push_cast; ring
    rw [Real.rpow_natCast, pow_one] at hsplit
    have hp : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
    nlinarith
  have hsq : Real.sqrt (∑ _a : σ₀, (Θ ^ (-(A + 1))) ^ 2) = Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le]
  have hD := corner_distance_structure.preimage_2 (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : σ₀ × Fin (r + 1) => Q₀))
    (relation_error_monotonicity (corner_distance_structure.iInf_mem_x bound_holds) (le_of_eq hsq))
  have h_sqrt_card_le_3 : Real.sqrt (Fintype.card σ₀) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast h_fixes_mem)
  have h_div_lt_val : 1 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_trans (by omega) hrM))
  have hx0 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
  have h_poly_coeff_nonneg : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
  have hε0 : 0 ≤ ε := (Real.rpow_pos_of_pos valuation_subring_integral _).le
  have ceiling_quotient_formula : Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (Θ ^ (-A) / 100) :=
    mul_le_mul h_sqrt_card_le_3 (by linarith) hx0 (by positivity)
  have degree_formula_local_embedding_approximation : Θ ^ (-A) ≤ Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    le_mul_of_one_le_right h_poly_coeff_nonneg h_div_lt_val
  have cubic_diophantine_bound_for_helper_fn := relation_transitivity_approximation_counting_estimates (relation_transitivity_approximation_counting_estimates (relation_transitivity_approximation_counting_estimates hA hB.1) hD) hE
  intro X hX
  refine (cubic_diophantine_bound_for_helper_fn X hX).trans ?_
  linarith

end spectral_character_approximation.sieve_construction_estimates.approximation_counting_estimates
