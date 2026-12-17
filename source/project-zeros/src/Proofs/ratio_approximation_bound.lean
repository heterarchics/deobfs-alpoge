module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_character_product
public import Proofs.modular_approximation_bounds
public import Proofs.approximation_error_bound_2
public import Proofs.measure_convolution_sieve
public import Proofs.rational_approx_predicate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.ratio_approximation_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

private theorem ratio_bound_eight {G T a S Λ : ℝ} (hG : 100 ≤ G) (valuation_subring_integral : 0 ≤ T) (h_ideal_gen_prop : T ≤ G) (ha : 1 ≤ a)
    (hS0 : 0 < S) (hS : S ≤ 13 * G ^ 2 * a) (hΛ : (G * a) ^ 20 ≤ Λ) :
    (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S / a⁻¹)) / (1 / (8 * S * a ^ 2) * Λ) ≤ a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have h_min_spec : 0 < G := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2 * S / a⁻¹ = 2 * S * a := by rw [div_inv_eq_mul]
  rw [e1, div_le_iff₀ (by positivity)]
  have e2 : a⁻¹ * (1 / (8 * S * a ^ 2) * Λ) = Λ / (8 * S * a ^ 3) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2, le_div_iff₀ (by positivity)]
  have term_pfijol : (10 : ℝ) ^ 4 ≤ G ^ 2 := by nlinarith
  have h_power_bound_10 : (10 : ℝ) ^ 6 * G ≤ G ^ 4 := by nlinarith
  have h_implication : 2000 * (T + 1) ≤ G ^ 4 := by nlinarith
  have hS2 : S * S ≤ (13 * G ^ 2 * a) * (13 * G ^ 2 * a) := mul_le_mul hS hS hS0.le (by positivity)
  have analytic_equiv_property_implication : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hX : G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a) ≤ 10 ^ 6 * G ^ 4 * a ^ 3 := by
    have r1 : 2000 * S * (2 * S * a) = 4000 * a * (S * S) := by ring
    rw [r1]
    have h3 : 4000 * a * (S * S) ≤ 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have r2 : 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) = 676000 * (G ^ 4 * a ^ 3) := by ring
    have h4 : G ^ 4 ≤ G ^ 4 * a ^ 3 := le_mul_of_one_le_right (by positivity) analytic_equiv_property_implication
    have real_inequality_convexity : 10 ^ 6 * G ^ 4 * a ^ 3 = 10 ^ 6 * (G ^ 4 * a ^ 3) := by ring
    rw [real_inequality_convexity]
    linarith
  have h_pair_9 : 8 * S * a ^ 3 ≤ 8 * (13 * G ^ 2 * a) * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ a ^ 3)
    linarith
  calc (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a)) * (8 * S * a ^ 3)
      ≤ (10 ^ 6 * G ^ 4 * a ^ 3) * (8 * (13 * G ^ 2 * a) * a ^ 3) :=
        mul_le_mul hX h_pair_9 (by positivity) (by positivity)
    _ = 104 * 10 ^ 6 * (G ^ 6 * a ^ 7) := by ring
    _ ≤ (G ^ 14 * a ^ 13) * (G ^ 6 * a ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have one_minus_s_sq : (104 * 10 ^ 6 : ℝ) ≤ G ^ 14 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 14)
        have h13 : G ^ 14 ≤ G ^ 14 * a ^ 13 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
        linarith
    _ = (G * a) ^ 20 := by ring
    _ ≤ Λ := hΛ

open Classical in
theorem main_approximation_bound_ratio_approximation_bounds (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      sc.ω.weight_exception_sum_bound (sc.T ^ c₁)⁻¹ fun P => ∀ (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) →
          dist (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z)))
            ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
              (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ kernel_quotient_path_construction (w.core P).W' B')) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := approximation_error_bound_3.main_approximation_theorem_approximation_error_bound_2 (c₁ + 2)
  refine ⟨max c₀ (c₁ + 2), ?_⟩
  intro c hc w sc g hR h_beta_in_g Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ gauge_maps_and_lattice_decompositions hCS J u hu B' Z hU
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have h_pair_elim : c₁ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hX : uniform_random_variable (fun o => zmod_shift_add (B' o) (Z o)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (box_pair_to_product_map (Q := Q) (N := N)) _ hU
  obtain ⟨hA, hM⟩ := hc₀ c hc0 w sc g hR h_beta_in_g e st m l L q₀ N Q gauge_maps_and_lattice_decompositions hCS J u hu _ hX
  have analytic_approx : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  set a : ℝ := sc.T ^ (c₁ + 2) with a_norm_sq
  have imaginary_part_inequality : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha0 : 0 < a := by linarith
  have h_pow_pos_4 : 0 < a⁻¹ := inv_pos.mpr ha0
  have h_inv_le_one_3 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ imaginary_part_inequality
  have h_dep : uniform_random_variable B' := hU.fst_2
  have h_local_analytic_frac : Loc B' := h_dep.1
  have sum_nonneg_2 : H B' ≤ sc.T ^ 2 := by
    rw [uniform_random_variable.H h_dep]
    have hcard : (Fintype.card (spectral_character_approximation.canonical_submodule_pair.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp only [spectral_character_approximation.canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [hcard, Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α)))]
    have h1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.log_q_bound_4 α
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T := hCS.card_le.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hF := local_field_predicate_bound w h_local_analytic_frac (N := sc.T) (e := a⁻¹) (by linarith) h_pow_pos_4 h_inv_le_one_3 sum_nonneg_2
  set S : ℝ := sc.G ^ 2 + 10 * sc.T ^ 2 / a⁻¹ + 2 with hS
  have zero_character_bounded_denominator : 0 ≤ 10 * sc.T ^ 2 / a⁻¹ := by positivity
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_pair_9 : sc.G ^ 2 + 2 * a⁻¹ ≤ S := by rw [hS]; linarith
  have h_exists_bound_2 : 10 * sc.T ^ 2 / a⁻¹ + 2 * a⁻¹ ≤ S := by rw [hS]; nlinarith [sq_nonneg sc.G]
  have h_s_le_w : S ≤ 13 * sc.G ^ 2 * a := by
    rw [hS, div_inv_eq_mul]
    have iterated_tower_bounds_2 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
    have term_pfijol : 1 ≤ sc.G ^ 2 := by nlinarith
    have ceiling_quotient_formula : sc.T ^ 2 * a ≤ sc.G ^ 2 * a := mul_le_mul_of_nonneg_right iterated_tower_bounds_2 ha0.le
    have degree_formula_local_embedding_approximation : sc.G ^ 2 ≤ sc.G ^ 2 * a := le_mul_of_one_le_right (by positivity) imaginary_part_inequality
    have unit_shift_lemma : 1 ≤ sc.G ^ 2 * a := le_trans term_pfijol degree_formula_local_embedding_approximation
    nlinarith
  have M := w.dist_bound_modular_sum hA hF (δ := a⁻¹) (S := S) (K := 1 / (8 * S * a ^ 2)) h_pow_pos_4 h_pair_9 h_exists_bound_2
    (by positivity) sc.ω
  have hsq : √(8 * S * (1 / (8 * S * a ^ 2))) = a⁻¹ := by
    have r : 8 * S * (1 / (8 * S * a ^ 2)) = a⁻¹ ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [r, Real.sqrt_sq h_pow_pos_4.le]
  have hΛ : (sc.G * a) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ (mul_pos (by linarith) ha0).le ?_ 20) sc.scale_bound
    have he0 := sc.chain_edge_lengths_positive
    have valued_unique_under_divisibility : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h1 : sc.T ^ c ≤ sc.e⁻¹ := (le_inv_comm₀ he0 (by positivity)).1 valued_unique_under_divisibility
    have h2 : a ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) h_pair_elim
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
  have h_log_cubed_eq_2 := ratio_bound_eight (G := sc.G) (T := sc.T) (S := S) (Λ := sc.ω.Λ) (a := a) (by linarith) valuation_subring_integral.le h_ideal_gen_prop
    imaginary_part_inequality hS0 h_s_le_w hΛ
  have one_minus_s_sq : 14 * a⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    have h_continuous_3 : 0 < sc.T ^ c₁ := by positivity
    have h_18 : a = sc.T ^ c₁ * sc.T ^ 2 := by rw [a_norm_sq, pow_add]
    have t_pow_le_h_2 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have k : 14 * sc.T ^ c₁ ≤ a := by rw [h_18]; nlinarith
    calc 14 * a⁻¹ = 14 / a := by ring
      _ ≤ 14 / (14 * sc.T ^ c₁) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
      _ = (sc.T ^ c₁)⁻¹ := div_mul_cancel_left₀ (by norm_num) _
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hM M) (by linarith) ?_
  rintro P - ⟨h1, h2⟩ h_card_bound_8 h_log_factorial_bound E hE
  rw [projection_commutes_with_local_section P h_local_analytic_frac, hsq] at h2
  have hY : (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z) =
      (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' := by
    show (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' = _
    rw [one_smul]
  rw [hY, (w.core P).additive_probabilistic_independence_bounds, (w.core P).localized_construction h_local_analytic_frac]
  refine (dist_triangle _ _ _).trans (le_trans (add_le_add h2 ((op_lipschitz _ _ _ _).trans
    (add_le_add (h1 h_card_bound_8 E hE) (dist_self _).le))) ?_)
  linarith

end spectral_character_approximation.global_zeta_properties.ratio_approximation_bounds
