module
public import Proofs.weighted_sum_distributivity
public import Proofs.measurable_partition_fiber
public import Proofs.index_restriction_decomposition
public import Proofs.elliptic_curve_reduction_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.approximation_parameter_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section parameter_structure_modular_frame_parameters

variable {E : main_structure_spectral_character_approximation L}

theorem Y_at_least_one_additive_combinatorics_sieve (sc : sieve_parameter_context) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  linarith [(sc.scaled_component_has P hP).2]

theorem E_upsilon_ge_one (E : main_structure_spectral_character_approximation L) : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)

theorem E_Z_at_least_five (E : main_structure_spectral_character_approximation L) : (5 : ℝ) ≤ E.Z := by
  have hc : Fintype.card E.w.D = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hd : 1 ≤ Fintype.card E.w.D := by
    rw [hc]
    exact Nat.card_pos
  have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
  calc (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := h5
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ (by linarith) (by omega)
    _ ≤ E.Z := E.pow_le

theorem exp_Z_squared_le_top (E : main_structure_spectral_character_approximation L) : Real.exp (E.Z ^ 2) ≤ (E.top : ℝ) := by
  have one_point_weighted_sum_probabilistic_independence_bounds := E_Z_at_least_five E
  have hP : (3 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.lower_bound_on_M
    exact_mod_cast (by omega : 3 ≤ (E.p.1.P : ℕ))
  have linear_bound_sq : E.Z ^ 2 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) (Nat.le_ceil _)
  calc Real.exp (E.Z ^ 2) ≤ Real.exp (⌈E.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 linear_bound_sq
    _ = Real.exp 1 ^ ⌈E.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (E.top : ℝ) := by
        simp only [main_structure_spectral_character_approximation.top, Nat.cast_pow]

theorem q_times_upsilon_le_top (F : E.construction_parameters_structure) : F.q * E.Υ ≤ E.top := by
  have h : ((F.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
    push_cast
    exact F.q_satisfies_weight_condition.trans (exp_Z_squared_le_top E)
  exact_mod_cast h

theorem top_witness (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h : E.good_norm_condition m r q) : E.good_norm_condition m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have lo_sq_bound : 1 ≤ E.Υ := E_upsilon_ge_one E
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q lo_sq_bound) h3
    · exact h3.le
  exact ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

theorem double_r (F : E.construction_parameters_structure) : E.good_norm_condition F.m (2 * F.r) F.q := by
  obtain ⟨h1, h2, h3⟩ := F.side
  have lo_sq_bound : 1 ≤ E.Υ := E_upsilon_ge_one E
  have h_sc_lo_sq : (1 : ℝ) ≤ E.Υ := by exact_mod_cast lo_sq_bound
  have hY : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (zero_le_one.trans (Y_at_least_one_additive_combinatorics_sieve E.sc)) _
  refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_sc_lo_sq (by norm_num)) hY
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo_sq_bound (by norm_num))

theorem E_zero_q1 (F : E.construction_parameters_structure) : E.good_norm_condition F.m (2 * F.r) F.q₁ := by
  obtain ⟨h1, h2, -⟩ := F.side
  have lo_sq_bound : 1 ≤ E.Υ := E_upsilon_ge_one E
  have h_upsilon_nonneg : 0 < E.Υ := lo_sq_bound
  have h_q1_le_q_3 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hqt := q_times_upsilon_le_top F
  refine ⟨?_, ?_, Or.inl (h_q1_le_q_3.trans ((Nat.le_mul_of_pos_right _ lo_sq_bound).trans hqt))⟩
  · have hy : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (Y_at_least_one_additive_combinatorics_sieve E.sc)
    rcases Nat.eq_or_lt_of_le lo_sq_bound with h | h
    · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← h, Nat.div_one]
      have h_coeff_eq_5 : (E.Υ : ℝ) = 1 := by exact_mod_cast h.symm
      rw [hq, h_coeff_eq_5]
      rw [h_coeff_eq_5] at h1
      simpa using h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h
      have hdm := Nat.div_add_mod F.q E.Υ
      have hml := Nat.mod_lt F.q h_upsilon_nonneg
      have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        rw [F.q₁_eq]
        have : F.q < (F.q / E.Υ + 1) * E.Υ := by
          rw [add_mul, one_mul, mul_comm]
          omega
        exact_mod_cast this
      set y := E.sc.Y ^ F.m
      set u := (E.Υ : ℝ)
      have h3 : y * u ^ 3 < F.q₁ + 1 := by
        have hmul : y * u ^ 3 * u < ((F.q₁ : ℝ) + 1) * u := by
          calc y * u ^ 3 * u = y * u ^ 4 := by ring
            _ ≤ (F.q : ℝ) := h1
            _ < _ := hlt
        exact lt_of_mul_lt_mul_right hmul (by linarith)
      have hu2 : 4 ≤ u ^ 2 := by nlinarith
      have h_y_le_u_sq : 1 ≤ y * u ^ 2 := by nlinarith
      have reduce_polynomial_identity_to_S : y * u ^ 2 + 1 ≤ y * u ^ 3 := by
        have : y * u ^ 3 = y * u ^ 2 * u := by ring
        rw [this]
        nlinarith
      linarith
  · rw [F.q₁_eq, Nat.le_div_iff_mul_le h_upsilon_nonneg]
    calc E.P ^ (2 * F.r) * E.Υ ^ 2 * E.Υ = E.P ^ (2 * F.r) * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo_sq_bound (by norm_num))
      _ ≤ F.q := h2

end parameter_structure_modular_frame_parameters

section Parameters

variable {E : main_structure_spectral_character_approximation L}

theorem i_lt_V_second (F : E.construction_parameters_structure) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have hq : 0 < (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_bounded_by_prime; omega) hm
  show F.i < F.i + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem g_applied_m (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.sigma_r_V := by
  unfold construction_parameters_structure.sigma_r_V
  refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [main_structure_spectral_character_approximation.single_pair_truncation]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.filtration_bound k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [main_structure_spectral_character_approximation.single_pair_truncation]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.sigma_antitone (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [main_structure_spectral_character_approximation.single_pair_truncation]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem bounded_automorphism_family_at_c (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.c := by
  unfold construction_parameters_structure.c
  refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E F.r (fun _ _ k => F.filtration_bound k) τ j k
  · split_ifs
    · exact le_rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_antitone_in_k E F.r (fun _ _ => F.sigma_antitone) τ j k
  · split_ifs
    · rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_vanishes_beyond_r E _ (F.r_le.trans hk) τ j

theorem bounded_automorphism_family_at_constant_sigma_r (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.constant_sigma_r := by
  unfold construction_parameters_structure.constant_sigma_r
  refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E F.r (fun _ _ k => F.filtration_bound k) τ j k
  · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_antitone_in_k E F.r (fun _ _ => F.sigma_antitone) τ j k
  · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_vanishes_beyond_r E _ (F.r_le.trans hk) τ j

theorem bounded_automorphism_family_at_y (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.y := by
  refine approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => ?_)
  simp only [single_embedding_indicator]
  split_ifs
  · exact F.f_eval_valuation_le_one.trans F.r_le
  · exact Nat.zero_le _

theorem bounded_automorphism_family_at_s (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.s := by
  refine approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => ?_)
  have hV := i_lt_V_second F
  have hf := F.f_eval_valuation_le_one
  have hr := F.r_le
  simp only [Pi.add_apply, single_embedding_indicator]
  split_ifs with h1 h2 <;> omega

end Parameters

theorem main_approximation_existence_approximation_parameter_bounds : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (∀ a ∈ [F.y, F.s, F.sigma_r_V, F.constant_sigma_r, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.parameter_size_constraints_complexity_degree_bounds F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.good_norm_condition F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top := by
  obtain ⟨c₁, h₁⟩ := modular_reduction_counting_independence.reduction_preserves_relation (L := L)
  refine ⟨c₁, fun E hE F => ?_⟩
  have lo_sq_bound := E_upsilon_ge_one E
  have hqt : F.q * E.Υ ≤ E.top := q_times_upsilon_le_top F
  have h_q1_le_q_3 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have q_yota_le_top : F.q₁ * E.Υ ≤ E.top := h_q1_le_q_3.trans ((Nat.le_mul_of_pos_right _ lo_sq_bound).trans hqt)
  have q1_le_top_2 : F.q₁ ≤ E.top := (Nat.le_mul_of_pos_right _ lo_sq_bound).trans q_yota_le_top
  have sq := double_r F
  have sq₁ := E_zero_q1 F
  have st := top_witness E sq
  have h_good_regime : ∀ a, bounded_measurable_function.is_pull_family E.g F.m a → E.parameter_size_constraints_complexity_degree_bounds F.m a F.q := fun a ha =>
    ⟨F.m_ge_one, F.m_le_n, F.m_le_z, ha, F.adm⟩
  have hon : ∀ a ∈ [F.y, F.s, F.sigma_r_V, F.constant_sigma_r, F.c], bounded_measurable_function.is_pull_family E.g F.m a := by
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact bounded_automorphism_family_at_y F
    · exact bounded_automorphism_family_at_s F
    · exact g_applied_m F
    · exact bounded_automorphism_family_at_constant_sigma_r F
    · exact bounded_automorphism_family_at_c F
  refine ⟨fun a ha q hq => ?_, fun q hq => ?_, hqt, q_yota_le_top⟩
  · have h0 := h_good_regime a (hon a ha)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h0
    · exact h₁ E hE F.m (2 * F.r) F.q F.q₁ a h0 sq₁ q1_le_top_2
    · exact h₁ E hE F.m (2 * F.r) F.q E.top a h0 st le_rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact sq
    · exact sq₁
    · exact st

theorem approximation_scaling {E : main_structure_spectral_character_approximation L} {m : ℕ} {a : bounded_measurable_function L} (h : bounded_measurable_function.is_pull_family E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    bounded_measurable_function.is_pull_family E.g m (t • a) := by
  intro τ
  obtain ⟨h1, h2, h3⟩ := h τ
  refine ⟨?_, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩, fun k μ => ?_⟩
  · unfold decreasing_truncated_sequence_prop at h1 ⊢
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h1
    refine ⟨fun k => ?_, ⟨B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply]
      exact (hm k).const_smul t
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left bot_le ht).trans (hB k μ)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd k μ) bot_le
    · simp only [Pi.smul_apply, hz k hk, _root_.smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, h2.1 k i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul, h2.2 k μ hμ, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_one' ht (h3 k μ)

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.approximation_parameter_bounds

end
