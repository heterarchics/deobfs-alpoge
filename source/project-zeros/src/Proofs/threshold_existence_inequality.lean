module
public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.flat_indicator_diophantine
public import Proofs.flat_function_bounds
public import Proofs.index_restriction_decomposition
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.threshold_existence_2

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_threshold_x : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ)
    (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p : R.supp,
      (R.L' p).alg_closure_zmod_p_unitary_approximation_setup * (R.L' p).g.η + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * (R.L' p).g.η) ≤
        8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨x₀, ?_⟩
  intro scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B tendsto_to_zero_transverse_tendsto R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hxpos : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_height_bound_23 : 2 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.a_nonneg
  have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
  set carlson_lucks_ideal : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with quotient_group_bound
  set h_structure : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have h_d_bound_2 : 0 ≤ |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_log_nonneg_37 : 0 ≤ |carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg _) (by linarith)
  have pair_correct : 3 * (|carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x) + |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x + 3 ≤ tendsto_to_zero_transverse_tendsto.x := by
    have e : (3 * |carlson_lucks_ideal| + |h_structure|) * Real.log tendsto_to_zero_transverse_tendsto.x = 3 * (|carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x) + |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := by ring
    linarith
  intro p
  have norm_bound_6 : (R.L' p).N₁ = ⌈tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30))⌉₊ := R.n_one_eq p.1 p.2
  have h_m1_eq_ceil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊ := R.m_one_def p.1 p.2
  have h_shifted_arg_fin : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).eta_decay_rate
  have h_intersection_eq : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).alg_closure_zmod_p_unitary_approximation_setup := (R.L' p).frame_K_transformation
  have exp_nilpotent_intertiner : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).exp_neg_keta_le_three_pow
  have h_eta_times_n1 : (R.L' p).eta_times_n1_minus_one = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have squared_norm_bound_3 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).h_n1_lower_bound
  have m1_ge_one : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).m_one_ge_one
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set derivation_value_valuation_bound : ℝ := ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with eta_def_3
  set t : ℝ := tendsto_to_zero_transverse_tendsto.x ^ (a + 30) with ht
  have log_prime_pos : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_eta_pos : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_shifted_arg_fin ▸ log_prime_pos
    exact pos_of_mul_pos_right h0 (by positivity)
  have log_bound_5 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, h_m1_eq_ceil]; exact Nat.le_ceil _
  have h_n1_eta_t_le : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left log_bound_5 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← h_shifted_arg_fin]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h log_prime_pos
  have h_x_pow_le_n1 : tendsto_to_zero_transverse_tendsto.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ ((60 : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, norm_bound_6]
    exact h1.trans (Nat.le_ceil _)
  have k_eta_bound_2 : derivation_value_valuation_bound * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * derivation_value_valuation_bound := by rw [h_intersection_eq]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) exp_nilpotent_intertiner
    rw [Real.log_exp, hK] at h
    linarith
  have norm_sum_pos : 0 < R.Z := by linarith [R.lower_bound_z]
  have h_log_bound_166 : Real.log R.Z ≤ |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h := Real.log_le_log norm_sum_pos R.Z_O_i_le_S
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have x_pow_pos_x : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by positivity
  have h_n1_pos : 0 < n1 := by linarith
  have house_pow_le_pow_house : tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : derivation_value_valuation_bound * η * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : derivation_value_valuation_bound * η * n1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
    have h2 : derivation_value_valuation_bound * η * n1 * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 x_pow_pos_x.le]
    have h3 : derivation_value_valuation_bound * η * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 h_n1_pos
  have hu1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have left_kernel_of_one_minus_eps : (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3))
    linarith
  have hut : tendsto_to_zero_transverse_tendsto.x ^ (a + 3) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).eta_times_n1_minus_one + 2 * η ≤ 2 * (n1 * η) := by
    rw [h_eta_times_n1]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left h_eta_pos.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ 4 := by
    have h_last_bound_3 : 0 ≤ (R.L' p).eta_times_n1_minus_one + 2 * η := by
      rw [h_eta_times_n1]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) h_eta_pos.le
      linarith
    calc (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ)
        ≤ (2 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3)) * (2 * (n1 * η)) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (tendsto_to_zero_transverse_tendsto.x ^ (a + 3) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) = 8 / tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ x_pow_pos_x]
  have e : (derivation_value_valuation_bound * η + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η)) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) =
      derivation_value_valuation_bound * η * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


set_option maxHeartbeats 800000 in
theorem existence_of_threshold_c :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p : R.supp, ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
      dist (R.construct_height_function X)
          (span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) ^ 2 ≤
        (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (-25 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨hx_lower_bound, hB⟩ := existence_of_threshold_x (L := L) β₀ A a K₀ Q cH
  refine ⟨max cF 8, fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have hcF : cF ≤ threshold_n := le_trans (le_max_left _ _) hc
  have h_iterate_ge_two : 8 ≤ threshold_n := le_trans (le_max_right _ _) hc
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, hxF⟩ := hF threshold_n hcF scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max j_invariant_formula_sigma_embedding_derivations hx_lower_bound) (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1)), fun tendsto_to_zero_transverse_tendsto R hx p X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  have h_exists_f : j_invariant_formula_sigma_embedding_derivations ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have x_le_analytic_bound : hx_lower_bound ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have beta_t_bound : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_upper_tail_2 : 100 ≤ tendsto_to_zero_transverse_tendsto.x := by nlinarith
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  obtain ⟨h_intro_23, h_intro_var_14, -, h_main_2, h_analytic_closure_6, -, -, -, -, -, card_bound_10, -⟩ := hxF tendsto_to_zero_transverse_tendsto R h_exists_f
  have hX1 := hB scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B tendsto_to_zero_transverse_tendsto R x_le_analytic_bound p
  set E : main_structure_spectral_character_approximation L := R.L' p with hE
  have intro_hypothesis : E.valid_encoding_structure_conditional_midpoint_protocol threshold_n := R.valid_encoding_conditional p.1 p.2
  set f : R.irreducible_complex_representation_data → main_structure_spectral_character_approximation.quotient_valid_sections L := fun k => E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) with h_def_f
  have analytic_sum_eq : ∀ (b : Fin tendsto_to_zero_transverse_tendsto.I) τ u, ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b},
      R.S k.1 (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
    intro b τ u
    have := h_intro_var_14 p b τ u
    simpa only [flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b] using this
  have q_minus_n_nonneg : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 := by positivity
  have h_deriv_ne : ∀ k τ j, f k τ j ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 :=
      flat_function_bounds.flat_bound_by_uniform_M (h_intro_23 p (R.index_to_component k)) q_minus_n_nonneg (analytic_sum_eq (R.index_to_component k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by linarith [show (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling from Nat.cast_nonneg _]
    exact_mod_cast h2
  have ha := R.a_nonneg
  have jac_det_field : (1 : ℝ) ≤ R.Z := by linarith [R.lower_bound_z]
  have h_q0_ge_one : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have x_pow_le_rz : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_q0_ge_one
    have h3 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.z_upper_bound]
  have h_is_integral_14 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ x_pow_le_rz
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hnx : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x := by
    have hn := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq
    have hce := Nat.ceil_lt_add_one hx0.le
    rw [hn]
    linarith
  have h_z_nonneg : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.nat_matrix_to_real := le_trans h_iterate_ge_two intro_hypothesis.1
  have hU : uniform_random_variable (fun o (k : R.irreducible_complex_representation_data) => X k o) :=
    independent_family_measure.indep_fst (E := fun o (k : R.irreducible_complex_representation_data) => X k o) (E' := fun o (b : Fin tendsto_to_zero_transverse_tendsto.I) => full_theorem_hypotheses_bundle b o) h_encard_le
  have h_upper_bound_7 : ∀ k, uniform_random_variable (X k) := fun k => (indep_pi_iff.mp hU).1 k
  have h_continuous_3 : ∀ k, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling (E.mk_word (f k)) := fun k =>
    ⟨(h_main_2 k).1, (h_main_2 k).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => h_deriv_ne k τ j)⟩
  set h_eventual_log_bound : R.irreducible_complex_representation_data → tendsto_to_zero_transverse_tendsto.w.W.M.F := fun k => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k) with h_y_le_u_sq
  set point_y_coordinate : R.irreducible_complex_representation_data → tendsto_to_zero_transverse_tendsto.w.W.M.F := fun k => R.ℛ.sieve_map_definition (E.mk_word (f k)) tendsto_to_zero_transverse_tendsto.q (X k) with hyc
  have h_modular_form_eq : R.construct_height_function X = span_of_finset_pairwise Finset.univ h_eventual_log_bound := rfl
  show dist (R.construct_height_function X) (span_of_finset_pairwise Finset.univ point_y_coordinate) ^ 2 ≤ (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (-25 : ℝ)
  have h_sq_le_mq_bound : dist (R.construct_height_function X) (span_of_finset_pairwise Finset.univ point_y_coordinate) ^ 2 = ∑ k, dist (h_eventual_log_bound k) (point_y_coordinate k) ^ 2 := by
    rw [h_modular_form_eq]
    exact sieve_data_structure_spectral_character_approximation.product_dist_squared_equals_sum_dist_squared (w := tendsto_to_zero_transverse_tendsto.w) hU h_eventual_log_bound point_y_coordinate
      (fun k => R.ℛ.apply_satisfies (X k) (h_main_2 k) h_analytic_closure_6 (h_upper_bound_7 k)) (fun k => R.ℛ.apply_satisfies (X k) (h_continuous_3 k) h_analytic_closure_6 (h_upper_bound_7 k))
      (fun k => R.ℛ.fix (X k) (h_main_2 k) h_analytic_closure_6 (h_upper_bound_7 k)) (fun k => R.ℛ.fix (X k) (h_continuous_3 k) h_analytic_closure_6 (h_upper_bound_7 k))
  have hk : ∀ k, dist (h_eventual_log_bound k) (point_y_coordinate k) ^ 2 ≤
      energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.dist_xi_zeta_bound (by omega) (by omega) (h_main_2 k) (h_continuous_3 k) h_analytic_closure_6 (h_upper_bound_7 k)
  have h_reindex : ∀ b : Fin tendsto_to_zero_transverse_tendsto.I, ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b},
      energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1)) (E.mk_word (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (main_structure_spectral_character_approximation.flat_weighted_sum_bound (h_intro_23 p b) tendsto_to_zero_transverse_tendsto.log_sq_ceiling) ?_
    exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have h_sum_eq_3 : ∑ k, energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) ≤
      tendsto_to_zero_transverse_tendsto.I * (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.index_to_component (fun k => energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)))]
    calc _ ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_reindex b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have analytic_approx : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.sc_T_lower_bound
  have valuation_subring_integral : 0 < R.sc'.T := by linarith
  have h_ramification_tower : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have cast_expansion_eq : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ jac_det_field h_iterate_ge_two) intro_hypothesis.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos valuation_subring_integral 8) cast_expansion_eq)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 valuation_subring_integral.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_z_nonneg 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_z_nonneg 2) (pow_le_pow_right₀ jac_det_field (by norm_num))
  have h_card_sc_bound : (Fintype.card R.irreducible_complex_representation_data : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.irreducible_complex_representation_data : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul card_bound_10 h_ramification_tower (mul_nonneg R.sc'.chain_edge_lengths_positive.le (sq_nonneg _)) h_z_nonneg.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_z_nonneg.ne', one_mul]
  have hs1 : ∑ k, dist (h_eventual_log_bound k) (point_y_coordinate k) ^ 2 ≤ ∑ k, energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) +
      Fintype.card R.irreducible_complex_representation_data * (R.sc'.e * R.sc'.T ^ 2) := by
    calc _ ≤ ∑ k, (energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_exp_lower_bound_2 : tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have linear_bound_sq : tendsto_to_zero_transverse_tendsto.x ^ (-25 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  set u : ℝ := (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hx2 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x ^ 2 := by positivity
  have h_inv_pow_eq_2 : (tendsto_to_zero_transverse_tendsto.x ^ 27)⁻¹ = u * (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹ := by
    rw [hu, show tendsto_to_zero_transverse_tendsto.x ^ 27 = tendsto_to_zero_transverse_tendsto.x ^ 25 * tendsto_to_zero_transverse_tendsto.x ^ 2 by ring, mul_inv]
  have hdx : 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * tendsto_to_zero_transverse_tendsto.sc.n * 8 ≤ (16 / 100) * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnx moller_character_formula
    have h2 := mul_le_mul_of_nonneg_right hdx hx0.le
    nlinarith
  have hB1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) ≤ (16 / 100) * u := by
    rw [h_exp_lower_bound_2, h_inv_pow_eq_2]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * (u * (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * tendsto_to_zero_transverse_tendsto.sc.n * 8) * (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹ * u := by ring
      _ ≤ ((16 / 100) * tendsto_to_zero_transverse_tendsto.x ^ 2) * (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹ * u := by gcongr
      _ = (16 / 100) * u := by field_simp
  have h_mem_z : R.Z⁻¹ ≤ u / 100 := by
    have h1 : 100 * tendsto_to_zero_transverse_tendsto.x ^ 25 ≤ R.Z := by
      have h2 : 100 * tendsto_to_zero_transverse_tendsto.x ^ 25 ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 25 := mul_le_mul_of_nonneg_right h_upper_tail_2 (by positivity)
      have h3 : tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 25 ≤ tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    calc R.Z⁻¹ ≤ (100 * tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ := inv_anti₀ (by positivity) h1
      _ = u / 100 := by rw [hu, mul_inv]; ring
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have hI0 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by linarith
  have log_bound_8 : (tendsto_to_zero_transverse_tendsto.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ))) ≤
      tendsto_to_zero_transverse_tendsto.I * ((16 / 100) * u) := mul_le_mul_of_nonneg_left hB1 hI0
  rw [h_sq_le_mq_bound, linear_bound_sq]
  have smul_is_unit_submodule : u / 100 ≤ tendsto_to_zero_transverse_tendsto.I * u / 100 := by
    have := mul_le_mul_of_nonneg_right hI1 hu0.le
    linarith
  nlinarith [hs1, h_sum_eq_3, h_card_sc_bound, log_bound_8, h_mem_z, smul_is_unit_submodule]

end spectral_character_approximation.threshold_existence_2

end
