module

public import Proofs.spectral_approximation_main
public import Proofs.energy_residual_bounds
public import Proofs.elliptic_curve_uniform_bound
public import Proofs.indep_concentration_bound
public import Proofs.relation_type_transfer
public import Proofs.equivariant_lattice_pairing
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.equidistribution_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem energy_form_bound (E : main_structure_spectral_character_approximation L) {m q : ℕ} {a : bounded_measurable_function L} (h : E.parameter_size_constraints_complexity_degree_bounds m a q) :
    chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
  ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩

theorem pair_in_relation_from_extension_data (E : main_structure_spectral_character_approximation L) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {X : product_finite_type → vec_mod_q E.w.D q}
    (h : E.parameter_size_constraints_complexity_degree_bounds m a q) (hX : uniform_random_variable X) : (E.ℛ.sieve_map_definition a q X, E.ℛ.sieve_map_definition a q X) ∈ pair_set_spectral_character_approximation E.ℛ E.g :=
  ⟨m, q, inferInstance, a, a, X, h.1, h.2.1, h.2.2.2.1, h.2.2.2.1, h.2.2.2.2, hX, rfl⟩

theorem relation_closed_under_group_action (E : main_structure_spectral_character_approximation L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y u : E.w.W.M.F) (h : (y, u) ∈ pair_set_spectral_character_approximation E.ℛ E.g) :
    (g • y, g • u) ∈ pair_set_spectral_character_approximation E.ℛ E.g := by
  obtain ⟨m, q, hq, a, a', X, h1, h2, ha, ha', hadm, hX, he⟩ := h
  have hy : y = E.ℛ.sieve_map_definition a q X := congrArg Prod.fst he
  have hu : u = E.ℛ.sieve_map_definition a' q X := congrArg Prod.snd he
  refine ⟨m, q, hq, a, a', loc_action g X, h1, h2, ha, ha', hadm, hX.loc_action g, ?_⟩
  rw [hy, hu, E.ℛ.eqv ⟨h1, h2, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha⟩ hadm g X hX,
    E.ℛ.eqv ⟨h1, h2, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha'⟩ hadm g X hX]

theorem single_step : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q) {Γ : Type} [Fintype Γ] (T' : product_finite_type → Γ)
      (z v : E.w.W.M.F), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable (fun ω => (X ω, T' ω)) → stabilizer_of_coloring T' z → stabilizer_of_coloring T' v → E.stewart_theorem_identity z →
      E.stewart_theorem_identity v → inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a q X ⊞₂ z)) (E.S.residual_map v) ≤ inner_product_form (E.S.residual_map z) (E.S.residual_map v) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 1, fun E hE m q _ a X Γ _ T' z v h_good_regime hU hz boolean_component_weight hzt hvt => ?_⟩
  obtain ⟨-, h_continuous_3, h_continuous_2⟩ := hE
  have hX : uniform_random_variable X := (show uniform_random_variable (shifted_pair X T') from hU).fst_2
  have hfix : stabilizer_of_coloring X (E.ℛ.sieve_map_definition a q X) := E.ℛ.fix X (energy_form_bound E h_good_regime) h_good_regime.2.2.2.2 hX
  have hap : approximable_by_cones E.w.toExt {E.ℛ.sieve_map_definition a q X} {z, v} := by
    refine spectral_character_approximation.dense_embedding_data.relation_transfer_between_types (T := X) (T' := T') hU ?_ ?_
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hfix
    · intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact boolean_component_weight
  have log_bound_8 := E.indep.strip _ _ (pair_in_relation_from_extension_data E h_good_regime hX) z v hzt.1 hvt.1 hap _
    (inv_nonneg.2 (sq_nonneg _)) hvt.2
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_set_eq_2 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h_one_le_pow_25 : (1 : ℝ) ≤ E.Z ^ k := one_le_pow₀ (by linarith)
  have analytic_approx : E.Z * E.Z ^ k ≤ E.sc.T := by rw [← pow_succ']; exact h_continuous_3
  have not_in_t1 : (1 : ℝ) ≤ E.sc.T := by nlinarith
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  have hγ : E.γ ≤ E.sc.T⁻¹ :=
    h_continuous_2.trans (inv_anti₀ h_t_pos_2 (le_self_pow₀ not_in_t1 (by omega)))
  have type_nonempty : E.sc.T ≠ 0 := h_t_pos_2.ne'
  have h3 : 3 * E.sc.T * (E.sc.T ^ 2)⁻¹ = 3 * E.sc.T⁻¹ := by
    field_simp
  have h4 : 4 * E.sc.T⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_a4_ne_zero : E.Z ^ k ≤ E.sc.T / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ E.Z by linarith) h_set_eq_2.le]
    calc 4 * E.sc.T⁻¹ = (E.sc.T / 4)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ h_set_eq_2 h_a4_ne_zero
  linarith

theorem flat_measure_construction (k κ : ℕ) {Z s γ : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hs : Z ^ (5 * k + κ + 10) ≤ s) (h_diag_bound : 0 ≤ γ)
    (hγ : γ ≤ (s ^ 2)⁻¹) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * N * (Z + Z ^ κ) ≤ s ^ 2 ∧ 2 * (N : ℝ) ≤ s ∧ 2 * N * Z ^ κ ≤ s ∧
      Z / Real.sqrt N + 4 * N * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (Z ^ k)⁻¹ := by
  have jac_det_field : (1 : ℝ) ≤ Z := by linarith
  have h_z_nonneg : (0 : ℝ) < Z := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Z ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Z ^ κ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = A ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ jac_det_field
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ jac_det_field
  have h_poly_coeff_nonneg : 0 < A := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ jac_det_field)
  have evaluation_property : A ^ 5 * B * Z ^ 10 ≤ s := by
    have e : Z ^ (5 * k + κ + 10) = A ^ 5 * B * Z ^ 10 := by rw [hA, hB]; ring
    rw [← e]; exact hs
  have h_omega_bound_2 : 80 ≤ B * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hB1 (sq_nonneg Z)]
  have hK1 : 80 * (A * M ^ 2) ≤ s :=
    calc 80 * (A * M ^ 2) = 80 * (A ^ 5 * Z ^ 8) := by rw [hM]; ring
      _ ≤ (B * Z ^ 2) * (A ^ 5 * Z ^ 8) := mul_le_mul_of_nonneg_right h_omega_bound_2 (by positivity)
      _ = A ^ 5 * B * Z ^ 10 := by ring
      _ ≤ s := evaluation_property
  have h_degree_lower_bound_3 : 8 ≤ A ^ 3 * Z ^ 5 := by
    have h1 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
    have h2 : Z ≤ Z ^ 5 := le_self_pow₀ jac_det_field (by norm_num)
    nlinarith
  have h_nonneg_product_18 : 0 ≤ M * Z * B := mul_nonneg (mul_nonneg (by linarith) h_z_nonneg.le) (by linarith)
  have hK2 : 8 * (M * Z * B) ≤ s :=
    calc 8 * (M * Z * B) ≤ (A ^ 3 * Z ^ 5) * (M * Z * B) := mul_le_mul_of_nonneg_right h_degree_lower_bound_3 h_nonneg_product_18
      _ = A ^ 5 * B * Z ^ 10 := by rw [hM]; ring
      _ ≤ s := evaluation_property
  have h_one_le_mul_3 : 1 ≤ Z * B := one_le_mul_of_one_le_of_one_le jac_det_field hB1
  have m_le_m_z_b : M ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left h_one_le_mul_3 (show 0 ≤ M by linarith)]
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨N, card_def_x⟩ : ∃ N : ℕ, N = ⌈M⌉₊ := ⟨_, rfl⟩
  have hMN : M ≤ N := by rw [card_def_x]; exact Nat.le_ceil M
  have hNM : (N : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    rw [← card_def_x] at this
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
  refine ⟨N, hN1, ?_, by linarith, ?_, ?_⟩
  · have h_support_subset_6 : Z + B ≤ 2 * (Z * B) := by nlinarith
    calc 2 * (N : ℝ) * (Z + B) ≤ 2 * (2 *     M) * (2 * (Z * B)) :=
          mul_le_mul (by linarith) h_support_subset_6 (by linarith) (by linarith)
      _ = 8 * (M * Z * B) := by ring
      _ ≤ s := hK2
      _ ≤ s ^ 2 := by nlinarith
  · have h1 : 2 * (N : ℝ) * B ≤ 2 * (2 * M) * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : M * B ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left jac_det_field (show 0 ≤ M * B by nlinarith)]
    linarith
  · have step_bound_2 : A * Z ^ 2 ≤ Real.sqrt N := by
      have h : (A * Z ^ 2) ^ 2 ≤ (N : ℝ) := by
        rw [show (A * Z ^ 2) ^ 2 = M by rw [hM]; ring]; exact hMN
      calc A * Z ^ 2 = Real.sqrt ((A * Z ^ 2) ^ 2) := (Real.sqrt_sq (mul_nonneg h_poly_coeff_nonneg.le (sq_nonneg Z))).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h
    have hr0 : 0 < Real.sqrt N := lt_of_lt_of_le (mul_pos h_poly_coeff_nonneg (by positivity)) step_bound_2
    have hinv : 0 ≤ (2 * A)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : Z / Real.sqrt N ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hr0]
      calc Z ≤ (2 * A)⁻¹ * (A * Z ^ 2) := by
            rw [show (2 * A)⁻¹ * (A * Z ^ 2) = Z ^ 2 / 2 by field_simp]
            nlinarith
        _ ≤ (2 * A)⁻¹ * Real.sqrt N := mul_le_mul_of_nonneg_left step_bound_2 hinv
    have height_of_finite_family_nonneg : 0 < (s ^ 2)⁻¹ := by positivity
    have hg : γ + 4 * N * (s ^ 2)⁻¹ ≤ 9 * M * (s ^ 2)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_right hNM height_of_finite_family_nonneg.le, mul_le_mul_of_nonneg_right hM1 height_of_finite_family_nonneg.le]
    have hg0 : 0 ≤ γ + 4 * N * (s ^ 2)⁻¹ := by positivity
    have h_param_bound_8 : (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (5 * M / s) ^ 2 :=
      calc (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (2 * M) * (9 * M * (s ^ 2)⁻¹) :=
            mul_le_mul hNM hg hg0 (by linarith)
        _ = 18 * (M ^ 2 * (s ^ 2)⁻¹) := by ring
        _ ≤ 25 * (M ^ 2 * (s ^ 2)⁻¹) := by nlinarith [mul_nonneg (sq_nonneg M) height_of_finite_family_nonneg.le]
        _ = (5 * M / s) ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 5 * M / s :=
      calc Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ Real.sqrt ((5 * M / s) ^ 2) := Real.sqrt_le_sqrt h_param_bound_8
        _ = 5 * M / s := Real.sqrt_sq (div_nonneg (by linarith) hs0.le)
    have h_bound_86 : 40 * M ^ 2 / s ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hs0]
      calc 40 * M ^ 2 = (2 * A)⁻¹ * (80 * (A * M ^ 2)) := by field_simp; ring
        _ ≤ (2 * A)⁻¹ * s := mul_le_mul_of_nonneg_left hK1 hinv
    have h5 : 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (2 * A)⁻¹ :=
      calc 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 4 * (2 * M) * (5 * M / s) :=
            mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 40 * M ^ 2 / s := by ring
        _ ≤ (2 * A)⁻¹ := h_bound_86
    have e : (2 * A)⁻¹ + (2 * A)⁻¹ = A⁻¹ := by field_simp; ring
    linarith

theorem weighted_triangle_inequality : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q) {Γ : Type} [Fintype Γ] (T' : product_finite_type → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable (fun ω => (X ω, T' ω)) → stabilizer_of_coloring T' z → stabilizer_of_coloring T' v →
      z.step_mean = 0 → norm_from_origin z ≤ E.Z ^ κ → approximable_within_error E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a q X ⊞₂ z)) v ≤ inner_product_form (E.S.residual_map z) v + norm_from_origin v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := sqrt_scale_approximation (L := L)
  obtain ⟨c₂, hc₂⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  refine ⟨max (max c₁ c₂) (10 * k + 2 * κ + 20),
    fun E hE m q _ a X Γ _ T' z v h_good_regime hU hz boolean_component_weight norm_nonneg_z h_z_eq_neg_sum h_coord_3 => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (by omega)
  obtain ⟨-, h_continuous_3, h_continuous_2⟩ := hE
  have hX : uniform_random_variable X := (show uniform_random_variable (shifted_pair X T') from hU).fst_2
  have hypotheses_imply_all_satisfying := energy_form_bound E h_good_regime
  have hfix : stabilizer_of_coloring X (E.ℛ.sieve_map_definition a q X) := E.ℛ.fix X hypotheses_imply_all_satisfying h_good_regime.2.2.2.2 hX
  have h_13 : is_nonpositive_on_special_set (E.ℛ.sieve_map_definition a q X) := E.ℛ.apply_satisfies X hypotheses_imply_all_satisfying h_good_regime.2.2.2.2 hX
  have r_eq_aeval_ratio := hc₁ E h_approx_condition m q a X h_good_regime hX
  have norm_sq_bound_8 := hc₂ E h_prob_indep_bound_5 m q a X h_good_regime hX
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have norm_nonneg_shifted : 0 ≤ norm_from_origin (E.ℛ.sieve_map_definition a q X) := dist_nonneg
  have hny : norm_from_origin (E.ℛ.sieve_map_definition a q X) ≤ E.Z := by nlinarith
  have hT : E.Z ^ (10 * k + 2 * κ + 20) ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field (by omega)).trans h_continuous_3
  have analytic_approx : 1 ≤ E.sc.T := (one_le_pow₀ jac_det_field).trans hT
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  have type_nonempty : E.sc.T ≠ 0 := h_t_pos_2.ne'
  have hss : Real.sqrt E.sc.T ^ 2 = E.sc.T := Real.sq_sqrt h_t_pos_2.le
  have hs : E.Z ^ (5 * k + κ + 10) ≤ Real.sqrt E.sc.T :=
    calc E.Z ^ (5 * k + κ + 10) = Real.sqrt ((E.Z ^ (5 * k + κ + 10)) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (by linarith) _)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt (by
          rw [← pow_mul, show (5 * k + κ + 10) * 2 = 10 * k + 2 * κ + 20 by ring]; exact hT)
  have hγ : E.γ ≤ (Real.sqrt E.sc.T ^ 2)⁻¹ := by
    rw [hss]
    exact h_continuous_2.trans (inv_anti₀ h_t_pos_2 (le_self_pow₀ analytic_approx (by omega)))
  obtain ⟨N, hN1, sieve_card_bound, h_divisibility_3, partition_prop, h_sum_bound_3⟩ := flat_measure_construction k κ one_point_weighted_sum_probabilistic_independence_bounds hs E.gamma_pos_x.le hγ
  rw [hss] at sieve_card_bound h_sum_bound_3
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨γ', hγ'⟩ : ∃ g : ℝ, g = E.γ + 4 * N * E.sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hγ'] at h_sum_bound_3
  have four_n_le_bound : 0 ≤ 4 * (N : ℝ) * E.sc.T⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 h_t_pos_2.le)
  have log_sum_bound_4 : 0 ≤ γ' := by rw [hγ']; linarith [E.gamma_pos_x]
  have hS' : Indep E.S (pair_set_spectral_character_approximation E.ℛ E.g) (E.g.β * E.Z).toNNReal E.sc.T γ' :=
    spectral_character_approximation.Indep.mono E.S E.indep subset_rfl (by rw [hγ']; linarith)
  have ho : (E.sc.T ^ 2)⁻¹ ≤ γ' / (4 * N * E.sc.T) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) valuation_bound_submodule_2) h_t_pos_2)]
    have e : (E.sc.T ^ 2)⁻¹ * (4 * N * E.sc.T) = 4 * N * E.sc.T⁻¹ := by field_simp <;> ring
    rw [e, hγ']
    linarith [E.gamma_pos_x]
  have h_t_sq_le_t_cube : (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have hr : ∀ r : ℝ, 0 ≤ r → 2 * N * r ≤ Real.sqrt E.sc.T →
      r * Real.sqrt E.sc.T ≤ E.sc.T / (2 * N) := by
    intro r hr0 h
    rw [le_div_iff₀ (mul_pos (by norm_num) valuation_bound_submodule_2)]
    have hs0 : 0 ≤ Real.sqrt E.sc.T := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h hs0]
  have h_r'_prop : approximable_within_error E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) (E.ℛ.sieve_map_definition a q X) := by
    obtain ⟨y', h1, h2⟩ := r_eq_aeval_ratio
    refine ⟨y', h1.mono ?_, h2.trans (h_t_sq_le_t_cube.trans ho)⟩
    have := hr 1 (by norm_num) (by linarith)
    simpa using this
  have h_good_ring : approximable_within_error E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) z := by
    obtain ⟨z', h1, h2⟩ := h_coord_3
    exact ⟨z', h1.mono (hr _ (pow_nonneg (by linarith) _) partition_prop), h2.trans ho⟩
  have mono_estimates : 2 * (N : ℝ) * (norm_from_origin (E.ℛ.sieve_map_definition a q X) + norm_from_origin z) ≤ E.sc.T := by
    have : 2 * (N : ℝ) * (norm_from_origin (E.ℛ.sieve_map_definition a q X) + norm_from_origin z) ≤ 2 * N * (E.Z + E.Z ^ κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have log_bound_8 := spectral_character_approximation.dense_embedding_data.indep_concentration_bound E.S hS' (relation_closed_under_group_action E) (pair_in_relation_from_extension_data E h_good_regime hX) h_13
    (T := X) (T' := T') hU hfix hz norm_nonneg_z v boolean_component_weight N hN1 log_sum_bound_4 mono_estimates h_r'_prop h_good_ring
  have cons_le_sum_pairs : 0 ≤ norm_from_origin v := dist_nonneg
  have fr_implies_property : norm_from_origin (E.ℛ.sieve_map_definition a q X) / Real.sqrt N ≤ E.Z / Real.sqrt N :=
    div_le_div_of_nonneg_right hny (Real.sqrt_nonneg _)
  have h_sum_bound_16 : norm_from_origin (E.ℛ.sieve_map_definition a q X) / Real.sqrt N + 4 * N * Real.sqrt (N * γ') ≤ (E.Z ^ k)⁻¹ := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h_sum_bound_16 cons_le_sum_pairs]

end spectral_character_approximation.equidistribution_approximation_bounds

end

