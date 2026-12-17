module

public import Proofs.box_character_product
public import Proofs.multidimensional_sieve_approximation
public import Proofs.height_increment_crt
public import Proofs.approximate_linear_combination
public import Proofs.zmod_lift_independence
public import Proofs.weighted_prime_exception_bound
public import Proofs.rational_approximation_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.approximation_bounds_3

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

private theorem sum_of_constrained_elements_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] (x : σ → w.A.M.F)
    {T G e : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (h_ideal_gen_prop : T ^ (c₁ + 3) ≤ G) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (he : e ≤ (T ^ (c₁ + 3))⁻¹) (hx0 : ∀ i, (x i).step_mean = 0) (hx : ∀ i, w.approximation_sequence (x i) G G e) :
    w.approximation_sequence (span_of_finset_pairwise Finset.univ x) (8 * G ^ 2) (10 ^ 6 * G ^ 6) (T ^ (c₁ + 1))⁻¹ := by
  classical
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_continuous_3 : T ≤ T ^ (c₁ + 3) := le_self_pow₀ analytic_approx (by omega)
  have h_iterate_le : T ≤ G := h_continuous_3.trans h_ideal_gen_prop
  have h_min_spec : 0 < G := by linarith
  have hpos : 0 < T ^ (c₁ + 3) := by positivity
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (T ^ (c₁ + 3))⁻¹ := ⟨_, rfl⟩
  have h_e0_pos : 0 < e₀ := by rw [he₀]; positivity
  have h_one_le_half_div : e₀ ≤ 1 := by rw [he₀]; exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  obtain ⟨N, card_def_x⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [card_def_x]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * T := by rw [card_def_x]; push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = N * (G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_exists_bound_2 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc (N : ℝ) * (G + 2) ≤ (2 * G) * (2 * G) := by gcongr <;> linarith
      _ = 4 * G ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have nonvanishing_log_representation : Real.log (2 * S / e₀) ≤ 8 * G ^ 3 := by
    have hq : 2 * S / e₀ = 2 * S * T ^ (c₁ + 3) := by rw [he₀, div_inv_eq_mul]
    rw [hq]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * S * T ^ (c₁ + 3) by positivity)
    have h2 : 2 * S * T ^ (c₁ + 3) ≤ 2 * (4 * G ^ 2) * G := by gcongr
    nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * S / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_e0_pos]
    linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := prime_weight_structure_exists_for_large_x (x := max (10 ^ 6)
      (8 * S * (N : ℝ) ^ 3 * ((N : ℝ) * G + 2000 * N * S * Real.log (2 * S / e₀)) / (1 / 2 : ℝ) ^ 3))
      (le_max_left _ _)
  have hsum := (w.approximate_linear_combination_bound Finset.univ (N := N) (by rw [card_def_x]; simp) (by rw [card_def_x]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S) (fun i _ => hx0 i)
    (fun i _ => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl)
    (by linarith) h_min_spec.le h_e0_pos h_one_le_half_div (by norm_num) hS ((le_max_right _ _).trans hΛ)).1
  simp only [one_smul] at hsum
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hsum (by linarith) ?_ ?_
  · have three_n_le_gn : (N : ℝ) ≤ 2 * G := by linarith
    have h1 : (N : ℝ) * G ≤ 2 * G ^ 6     := by
      have : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : 2000 * (N : ℝ) * S * Real.log (2 * S / e₀) ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 3) := by
      gcongr
    nlinarith
  · have hp : T ^ (c₁ + 3) = T ^ (c₁ + 1) * T ^ 2 := by rw [← pow_add]
    have hp0 : 0 < T ^ (c₁ + 1) := by positivity
    calc 20 * (N : ℝ) * e₀ ≤ 20 * (2 * T) * e₀ := by gcongr
      _ = (T ^ (c₁ + 1))⁻¹ * (40 / T) := by rw [he₀, hp]; field_simp; ring
      _ ≤ (T ^ (c₁ + 1))⁻¹ * 1 := by
          gcongr
          rw [div_le_one valuation_subring_integral]; linarith
      _ = (T ^ (c₁ + 1))⁻¹ := mul_one _

private theorem setup_bounds_T_lo {c c₁ : ℕ} (hc : c₁ + 5 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) : sc.T ^ (c₁ + 5) ≤ sc.G ∧ sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  unfold main_hypothesis_bundle_main_sieve_estimate integral_section_main at hR
  obtain ⟨⟨he, -⟩, -, -, hβ, -⟩ := hR
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hβ
  have h1 : sc.T ^ (c₁ + 5) ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
  have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) one_le_exp_beta) c
  refine ⟨h1.trans (h2.trans hG), he.trans ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))

private theorem box_evaluation_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ) (c₁ : ℕ) (hT : 100 ≤ sc.T) (h_ideal_gen_prop : sc.T ^ (c₁ + 3) ≤ sc.G)
    (hcard : (Fintype.card σ : ℝ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹) (X : product_finite_type → Box Q) (hX : uniform_random_variable X) :
    w.approximation_sequence ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y X) (8 * sc.G ^ 2) (10 ^ 6 * sc.G ^ 6)
      (sc.T ^ (c₁ + 1))⁻¹ := by
  classical
  have hY : uniform_random_variable fun o => e.rel_update u (X o) := matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) X hX
  have co_intertwining : ∀ α, uniform_random_variable fun o => e.rel_update u (X o) α :=
    ((indep_pi_iff (E := fun α o => e.rel_update u (X o) α)).mp hY).1
  exact sum_of_constrained_elements_bound (fun α => (J α).Y fun o => e.rel_update u (X o) α) c₁ hT h_ideal_gen_prop hcard he
    (fun α => (J α).mean _ (co_intertwining α)) (fun α => (J α).approx _ (co_intertwining α))

private theorem card_sigma_le_sc_T {sc : sieve_parameter_context} {σ : Type} [Fintype σ]
    (h : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) : (Fintype.card σ : ℝ) ≤ sc.T := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  refine h.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 : ℝ) / 100 ≤ 1 by norm_num)

theorem main_bound_approximation_bounds_4 (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      matrix_word_data.shift_invariance_bounds (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u _ X hX
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h_setup_bounds, he⟩ := setup_bounds_T_lo hc hR hG
  have h_ideal_gen_prop : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_setup_bounds
  have hG : 100 ≤ sc.G := (le_self_pow₀ analytic_approx (by omega)).trans h_ideal_gen_prop |>.trans' hT
  have h := box_evaluation_bound e J u c₁ hT h_ideal_gen_prop (card_sigma_le_sc_T hC.card_le) he X hX
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h ?_ ?_ ?_
  · have term_pfijol : 100 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  · have one_minus_s_sq : (100 : ℝ) ^ 14 ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have reduction_coordinate_height_dichotomy : 0 ≤ sc.G ^ 6 := by positivity
    have : sc.G ^ 20 = sc.G ^ 6 * sc.G ^ 14 := by ring
    rw [this]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))

theorem main_bound_variant (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      matrix_word_data.shift_invariance_bounds (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ jet_data_structure_analytic_stratification_jets hC J u _ X hX
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_setup_bounds, he⟩ := setup_bounds_T_lo hc hR hG
  have h_ideal_gen_prop : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_setup_bounds
  have h_pow_le_11 : sc.T ^ 5 ≤ sc.G := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_setup_bounds
  have sc_t_le_g : sc.T ≤ sc.G := (le_self_pow₀ analytic_approx (by omega)).trans h_pow_le_11
  have h_g_le_iterate : (10 : ℝ) ^ 10 ≤ sc.G := by
    refine le_trans ?_ h_pow_le_11
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hcard := card_sigma_le_sc_T hC.card_le
  have hAdd : uniform_random_variable fun o => zmod_shift_add (X o).1 (X o).2 := matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map X hX
  have hA := box_evaluation_bound e J u c₁ hT h_ideal_gen_prop hcard he _ hAdd
  have hfst : uniform_random_variable fun o => (X o).1 := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid X hX
  have hH : H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    have h1 := additive_combinatorics_sieve.entropy_upper_bound_log_card hfst.1
    have h_card_bound_20 : (Fintype.card (canonical_submodule_pair.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp [canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card]
    have h2 : Real.log (∏ α, (Q α : ℝ)) = ∑ α, Real.log (Q α) :=
      Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))
    have h3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun α => Real.log (Q α)) (sc.T / 100)
        (fun α _ => hC.log_q_bound_4 α)
      simpa [nsmul_eq_mul] using this
    rw [h_card_bound_20, h2] at h1
    have h4 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) := by gcongr
    nlinarith
  have h_min_spec : 0 < sc.G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith
  have field_descent_to_valuation : sc.G ≤ sc.G ^ 3 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := prime_weight_structure_exists_for_large_x (x := max (10 ^ 6) ((sc.G ^ 24) ^ 140)) (le_max_left _ _)
  have hr : matrix_word_data.height_increment_crt.main_hypothesis_bundle_main_sieve_estimate (sc.G ^ 24) (sc.G ^ 3) (1 / (4 * sc.G ^ 3)) := by
    refine ⟨by linarith, le_of_eq (by ring), le_rfl, ?_, ⟨ω, (le_max_right _ _).trans hΛ⟩⟩
    rw [div_le_one (by positivity)]
    linarith
  have hB := matrix_word_data.height_increment_crt.height_increment_step hr hA (by nlinarith) (by
      have one_le_pow_eighteen : (4 * 10 ^ 6 : ℝ) ≤ sc.G ^ 18 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_g_le_iterate 18)
      have : sc.G ^ 24 = sc.G ^ 6 * sc.G ^ 18 := by ring
      rw [this]
      nlinarith [pow_pos h_min_spec 6])
    1 (by simpa using one_le_pow₀ wronskian_valuation_bounds_2) hfst.1 (σ := sc.T) analytic_approx (by linarith) hH (η := 1 / sc.G ^ 24) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ wronskian_valuation_bounds_2) (by positivity))
  simp only [NNReal.coe_one, one_mul] at hB
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hB ?_ ?_ ?_
  ·
    have hq : sc.T / (1 / (4 * sc.G ^ 3)) = 4 * sc.T * sc.G ^ 3 := by rw [one_div, div_inv_eq_mul]; ring
    have h_log_nonneg_57 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith)
    have h5 : 4 * sc.T * sc.G ^ 3 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G * sc.G ^ 3 := by ring
      rw [this]
      gcongr
      linarith
    have hl : Real.log (sc.T / (1 / (4 * sc.G ^ 3))) ≤ 5 * sc.G := by
      rw [hq]
      calc Real.log (4 * sc.T * sc.G ^ 3) ≤ Real.log (sc.G ^ 5) := Real.log_le_log (by positivity) h5
        _ = 5 * Real.log sc.G := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * sc.G := by linarith
    have h_last_bound_3 : 0 ≤ 1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
      have : 0 ≤ Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
        rw [hq]; apply Real.log_nonneg; nlinarith [one_le_pow₀ (n := 3) wronskian_valuation_bounds_2]
      linarith
    have hR1 : 20 * sc.T * (1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3)))) ≤ 20 * sc.G * (6 * sc.G) := by
      gcongr
      linarith
    have hη : 1 / sc.G ^ 24 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ wronskian_valuation_bounds_2) (by positivity)
    have term_pfijol : 1000 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  ·
    have h_log_nonneg_57 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith)
    have hl : Real.log (sc.G ^ 24) ≤ 24 * sc.G := by rw [Real.log_pow]; push_cast; linarith
    have h7 : (10 : ℝ) ^ 9 ≤ sc.G ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_g_le_iterate 7)
    have h_lift_2 : 0 ≤ sc.G ^ 13 := by positivity
    have e1 : 10 ^ 6 * sc.G ^ 6 ≤ 10 ^ 6 * sc.G ^ 13 := by
      gcongr
      · norm_num
    have e2 : 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * Real.log (sc.G ^ 24) ≤ 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) := by
      gcongr
    have eval_rename_sum_inr_eq_aeval_map : (2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) : ℝ) = 48 * 10 ^ 6 * sc.G ^ 13 := by ring
    have bounded_rational_projection_from_linear_map : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
    rw [bounded_rational_projection_from_linear_map]
    nlinarith
  ·
    have ht : 0 < (sc.T ^ c₁)⁻¹ := by positivity
    have e1 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [pow_succ, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) ht.le
    have e2 : 1 / sc.G ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [one_div]
      refine (inv_anti₀ (by positivity) h_setup_bounds).trans ?_
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) ht.le
      exact hT.trans (le_self_pow₀ analytic_approx (by norm_num))
    have eval_rename_sum_inr_eq_aeval_map : 1 / (4 * sc.G ^ 3) ≤ 1 / sc.G := one_div_le_one_div_of_le h_min_spec (by linarith)
    have bounded_rational_projection_from_linear_map : 1 / sc.G ^ 24 ≤ 1 / sc.G := one_div_le_one_div_of_le h_min_spec (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
    linarith

end spectral_character_approximation.global_zeta_properties.approximation_bounds_3
