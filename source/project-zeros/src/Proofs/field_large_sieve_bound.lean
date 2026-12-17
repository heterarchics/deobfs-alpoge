module
public import Proofs.shifted_derivative_independence
public import Proofs.rational_approx_covering

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_large_sieve_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

theorem field_large_sieve_bound_2 (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2) (hc₁ : 100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k)
    {X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2} (hX : uniform_random_variable fun o i => X i o) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ B₁ ≤ (D.N * D.scale_params_2.T) ^ (c₁ + 2) ∧ 0 ≤ B₂ ∧ B₂ ≤ (D.N * D.scale_params_2.T) ^ (c₁ + 2) ∧
      w.approximation_sequence (kernel_quotient_path_construction w.W fun o i => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)) (D.scale_params_2.T ^ (c₁ + 110)) B₁
        (D.scale_params_2.T ^ 20)⁻¹ ∧
      w.approximation_sequence (kernel_quotient_path_construction w.W fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)) (D.scale_params_2.T ^ (c₁ + 110)) B₁
        (D.scale_params_2.T ^ 20)⁻¹ ∧
      w.approximation_sequence ((⌈D.scale_params_2.T ^ 10⌉₊ : ℝ).toNNReal • D.build_matrix_field X) (D.scale_params_2.T ^ (c₁ + 110)) B₂ (D.scale_params_2.T ^ 20)⁻¹ := by
  set T := D.sc.T with ht_def
  set S := D.scale_params_2.T with h_s_def_2
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.q_le_two_x
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have hST : S = T ^ k := D.scaled_config_compat.2.2.2.2.1
  have transfer_prop_a : 2 ≤ k := by omega
  have hTS : T ^ 2 ≤ S := hST ▸ pow_le_pow_right₀ analytic_approx transfer_prop_a
  have h_le_trans_4 : T ≤ S := le_trans (le_self_pow₀ analytic_approx (by norm_num)) hTS
  have sixteen_le_s : (64 : ℝ) ≤ S := by
    rw [hST]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) iterated_tower_bounds_2 6
      _ ≤ T ^ k := pow_le_pow_right₀ analytic_approx (by omega)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.ratio_pos_x
  have h_contradiction : (D.N : ℝ) ≤ S := by
    have h1 : D.sc'.T ^ c₁ = T ^ (20 * c₁) := by rw [D.inner'.2.2.2.2.1, ← pow_mul]
    have h2 : T ^ (20 * c₁) + 1 ≤ T ^ (20 * c₁ + 1) := by
      have h3 : (1 : ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ analytic_approx
      rw [pow_succ]; nlinarith
    calc (D.N : ℝ) ≤ D.sc'.T ^ c₁ + 1 := D.lattice_norm_exp_bound
      _ = T ^ (20 * c₁) + 1 := by rw [h1]
      _ ≤ T ^ (20 * c₁ + 1) := h2
      _ ≤ S := hST ▸ pow_le_pow_right₀ analytic_approx (by omega)
  have supported_by_k_3 : w.supported_by_K_only ≤ S := by
    have c_lt_length : w.supported_by_K_only ^ 10 ≤ T := D.beta_T_bounds.2.2.2
    by_cases h : 1 ≤ w.supported_by_K_only
    · exact le_trans (le_trans (le_self_pow₀ h (by norm_num)) c_lt_length) h_le_trans_4
    · push_neg at h; linarith
  have norm_nonneg_z : 0 ≤ D.z := by
    have hq : (1 : ℝ) ≤ rho_image_in_ball_2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne rho_image_in_ball_2)
    have := Real.log_nonneg hq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) this) D.card_log_bound_5
  have h_continuous_on_3 : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul]
    have hκ : (Fintype.card κ : ℝ) ≤ T := D.card_le
    calc ((Fintype.card κ : ℝ) * D.N) * ((Fintype.card w.D : ℝ) * Real.log rho_image_in_ball_2)
        ≤ ((Fintype.card κ : ℝ) * D.N) * D.z := mul_le_mul_of_nonneg_left D.card_log_bound_5 (by positivity)
      _ ≤ (T * S) * T := by
          apply mul_le_mul (mul_le_mul hκ h_contradiction (by positivity) (by linarith)) D.kappa_z_bound norm_nonneg_z (by positivity)
      _ = T ^ 2 * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hTS hS0.le
      _ = S ^ 2 := by ring
  have deriv_integrable : Loc (fun o i => X i o) := hX.1
  have measurable_quotient : measurable_wrt (fun o (i : κ × Fin D.N) => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have measurable_split : measurable_wrt (fun o (i : κ × Fin D.N) => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (X i o))
      (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have eval_mv_poly_times_discriminant_power : measurable_wrt (fun o i => D.pair_with_residue_construction X i o) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [large_construction_data.pair_with_residue_construction, large_construction_data.lift_to_ring_of_integers, large_construction_data.residue_map_algebraic_independence_transformed_family, main_construction_data_additive_combinatorics_sieve.twisted_module_map, hi]
  set e : ℝ := (S ^ 20)⁻¹ with e_def
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c₁ + 110) := by
    rw [e_def, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
  have h_log_height_sum : w.supported_by_K_only * (S + 1) ≤ S ^ 3 := by
    calc w.supported_by_K_only * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right supported_by_k_3 (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have one_le_product : 1 ≤ (D.N : ℝ) * S := one_le_mul_of_one_le_of_one_le hN1 hS1
  have house_pow_le_pow_house : ∀ m : ℕ, m ≤ c₁ + 2 → S ^ m ≤ (D.N * S) ^ (c₁ + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  set ρ : ℕ := ⌈S ^ 10⌉₊ with rho_def
  have rho_cont_diff : (1 : ℝ) ≤ ρ := by
    have : 0 < ρ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have h_pow_bound_13 : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have h_delta_bound_3 : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ (Nat.cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, house_pow_le_pow_house 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := house_pow_le_pow_house 14 (by omega)
  · have hA := local_field_predicate_bound w (Loc.pair_relation_base deriv_integrable measurable_quotient) hS1 he0 he1 ((entropy_deterministic_map deriv_integrable measurable_quotient).trans h_continuous_on_3)
    exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hA hrange h_log_height_sum le_rfl
  · have hA := local_field_predicate_bound w (Loc.pair_relation_base deriv_integrable measurable_split) hS1 he0 he1 ((entropy_deterministic_map deriv_integrable measurable_split).trans h_continuous_on_3)
    exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hA hrange h_log_height_sum le_rfl
  · have h_e_over_rho_pos : 0 < e / ρ := div_pos he0 h_delta_bound_3
    have h_div_le_one_4 : e / ρ ≤ 1 := (div_le_one h_delta_bound_3).mpr (he1.trans rho_cont_diff)
    have hA := main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul w
      (local_field_predicate_bound w (Loc.pair_relation_base deriv_integrable eval_mv_poly_times_discriminant_power) hS1 h_e_over_rho_pos h_div_le_one_4 ((entropy_deterministic_map deriv_integrable eval_mv_poly_times_discriminant_power).trans h_continuous_on_3)) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [e_def]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left h_log_height_sum h_delta_bound_3.le
    · exact le_of_eq (by field_simp)

end additive_combinatorics_sieve.Field.field_galois_approximation.field_large_sieve_bound
