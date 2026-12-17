import Mathlib
import Proofs.cardinality_fiber_bounds
import Proofs.multivariate_poly_vanishing
import Proofs.weighted_monomial_sum

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound

open Metric Finset

noncomputable section

variable {n : ℕ}

def mirror_pair_structure (P : analytic_data_structure n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, P.β u k₀ = w) ∧ Indep P (root_set_union S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def lie_submodule_congruence_data (P : analytic_data_structure n) (S : Finset (Fin n)) (i k i' k' : Fin n) (pure_shimura_bounds_composite_structure : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (pure_shimura_bounds_composite_structure : Set ℂ) ⊆ R ∧ (∀ u ∈ pure_shimura_bounds_composite_structure, mobius_fixed_point (extract_2x2_block 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ pure_shimura_bounds_composite_structure, mobius_fixed_point (extract_2x2_block 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ pure_shimura_bounds_composite_structure, is_nonscalar_matrix (extract_2x2_block 0 (x u))) ∧ (i' = k' → ∀ u ∈ pure_shimura_bounds_composite_structure, is_nonscalar_matrix (extract_2x2_block 1 (x u))) ∧
    (∀ u ∈ pure_shimura_bounds_composite_structure, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ root_set_union S i k i' k', P.e s = 0) ∨ ∀ u ∈ pure_shimura_bounds_composite_structure, u.im ≤ T)

theorem bounded_solution_subset {P : analytic_data_structure n} {S : Finset (Fin n)} {i k i' k' : Fin n} {pure_shimura_bounds_composite_structure : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : lie_submodule_congruence_data P S i k i' k' pure_shimura_bounds_composite_structure x T) {h_finset_subset : Finset ℂ} (hs : h_finset_subset ⊆ pure_shimura_bounds_composite_structure) :
    lie_submodule_congruence_data P S i k i' k' h_finset_subset x T := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => reduction_coordinate_height_dichotomy u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem lift_polynomial_set {P : analytic_data_structure n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : mirror_pair_structure P S i k i' k' v1 v2) {pure_shimura_bounds_composite_structure : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : lie_submodule_congruence_data P S i k i' k' pure_shimura_bounds_composite_structure x T) (z δ : ℕ) (hz2 : 2 ≤ z) (z_upper_bound : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : galois_descent_data_galois_descent_heights z δ (pure_shimura_bounds_composite_structure : Set ℂ) x) :
    ∃ Q : size_m_subsets (z - 1) → (Fin 8 → ℕ) → MvPolynomial (root_set_union S i k i' k') ℂ,
      (∀ J' : size_m_subsets (z - 1), ∃ α ∈ supported_antidiagonal_tuple J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : size_m_subsets (z - 1), ∀ u ∈ pure_shimura_bounds_composite_structure, ∑ α ∈ supported_antidiagonal_tuple J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : root_set_union S i k i' k' => P.β u s) (Q J' α) * monomial_product_monomial_span_quadratic_relation (x u) α = 0 := by
  obtain ⟨hc, -, h_val_condition, hv1, h_global_pres, h_bound_3_2, h_bound_55, global_presentation_existence_conjecture_trivial⟩ := hs
  obtain ⟨hR, omega1_relation, hM1, valuation_bound_submodule_2, hN1, -, -⟩ := h
  have H := fun J' : size_m_subsets (z - 1) => abc_analytic_foundation.H.multivariate_polynomial_vanishing_result n P S i k i' k' v1 v2 pure_shimura_bounds_composite_structure x z δ hc h_val_condition hv1 h_global_pres
    h_bound_3_2 h_bound_55 global_presentation_existence_conjecture_trivial (hR.trans R_subset) omega1_relation hM1 valuation_bound_submodule_2 hN1 hz2 z_upper_bound hδ hst J'.1 J'.2
  choose Q h_q_plus_one_bound card_lower_bound_3 h_quotient_prop using H
  exact ⟨Q, h_q_plus_one_bound, card_lower_bound_3, h_quotient_prop⟩

theorem vanishing_from_polynomial_relation (P : analytic_data_structure n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : size_m_subsets 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : size_m_subsets 1, ∑ α ∈ supported_antidiagonal_tuple J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * monomial_product_monomial_span_quadratic_relation (x u) α = 0)
    (U : Set ℂ) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : combinatorial_data_structure (box_theta_transform P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  funext ring_int_embedding
  let a : size_m_subsets 1 := ⟨{ring_int_embedding}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have diag_conjugator_low_eigenvalue : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have kernel_nonzero : box_theta_transform P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, box_theta_transform P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb kernel_nonzero => absurd (singleton_index_beta_unique ring_int_embedding d b hb α.1 α.2) kernel_nonzero)] at hr
  have hx : monomial_product_monomial_span_quadratic_relation (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold monomial_product_monomial_span_quadratic_relation at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, h_mem_biunion⟩ := pow_eq_zero_iff'.1 hj
  have j_eq_j_prime : j = ring_int_embedding := by
    by_contra hne'
    have h_alpha_snd := α.2
    simp only [supported_antidiagonal_tuple, Finset.mem_filter] at h_alpha_snd
    exact h_mem_biunion (h_alpha_snd.2 j (by simp [a, hne']))
  subst j_eq_j_prime
  simpa using hxj

theorem derivative_support_uniqueness {P : analytic_data_structure n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : mirror_pair_structure P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (pure_shimura_bounds_composite_structure : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → lie_submodule_congruence_data P S i k i' k' pure_shimura_bounds_composite_structure x T → galois_descent_data_galois_descent_heights (w + 2) δ (pure_shimura_bounds_composite_structure : Set ℂ) x →
        (pure_shimura_bounds_composite_structure.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨centralizing_element, h_lift_nonneg, hcov⟩ := diophantine_union P (root_set_union S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨centralizing_element * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T pure_shimura_bounds_composite_structure x hT h hst
    obtain ⟨Q, h_q_ne_bot, h_aeval_bound, not_in_vanishing_ideal⟩ := lift_polynomial_set hs h 2 δ le_rfl (by norm_num) hδ hst
    have iterated_tower_bounds_3 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, h_s_c_ne_zero, hW⟩ := hcov (2 - 1) Q h_aeval_bound h_q_ne_bot pure_shimura_bounds_composite_structure T (1 / 8) (1 / 8) h.1 iterated_tower_bounds_3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu hiff_2
          have h0 := vanishing_from_polynomial_relation P _ Q x u (fun J' => not_in_vanishing_ideal J' u hu) _ hc ⟨hiff_2, hu⟩
          have differentiability_of_matrix_determinant := (h.2.1 u hu).1
          rw [h0] at differentiability_of_matrix_determinant
          simp [extract_2x2_block, Matrix.det_fin_two] at differentiability_of_matrix_determinant
        rw [hempty]
        norm_num
      · exact hc
    have hcard := card_bound_by_covering pure_shimura_bounds_composite_structure m W h_s_c_ne_zero 3 hB
    have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
    have nonvanishing_log_representation : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have opaque_ten_hypothesis_implication_chain : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have z_sub_x_ne_zero : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, opaque_ten_hypothesis_implication_chain]
        apply Real.log_le_log (by positivity)
        have h_cube_lower_bound : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) iterated_tower_bounds_3 3
          norm_num at this
          linarith
        have h_t_pow : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [opaque_ten_hypothesis_implication_chain]; linarith)
      have := log_squared_bound_by_power_polynomial_vanishing_cardinality_bound T (3 * ε) analytic_approx_3 (by positivity)
      nlinarith
    calc (pure_shimura_bounds_composite_structure.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (centralizing_element * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (centralizing_element * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg h_lift_nonneg (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have moller_column_decomposition : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨product_triple_le, rho_cont_diff, spec_condition_a, monomial_span_relation⟩ := abc_analytic_foundation.H.H_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε moller_column_decomposition hε
    have hD1 : 1 ≤ scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ threshold_n_monomial_span_quadratic_relation ε := by
        unfold threshold_n_monomial_span_quadratic_relation
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ moller_column_decomposition
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * threshold_n_monomial_span_quadratic_relation ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold scaled_degree_bound_monomial_span_quadratic_relation degree_bound_monomial_span_quadratic_relation
      omega
    obtain ⟨C', ih_bound, h_bounded_growth_3⟩ := ih (by omega) (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨centralizing_element, h_lift_nonneg, hcov⟩ := diophantine_union P (root_set_union S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have h_rho_prime_pos : 0 < min product_triple_le (1 / 2) := lt_min rho_cont_diff (by norm_num)
    refine ⟨centralizing_element * (4 / (min product_triple_le (1 / 2)) ^ 2) *
      ((2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max spec_condition_a ih_bound) 2, ?_⟩
    intro T pure_shimura_bounds_composite_structure x hT h hst
    have valuation_subring_integral : spec_condition_a ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have not_in_t1 : ih_bound ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have iterated_tower_bounds_3 : 2 ≤ T := le_trans (le_max_right _ _) hT
    have h_symplectic_invariance : (2 : ℝ) ≤ T := by exact_mod_cast iterated_tower_bounds_3
    have h_t_pos_2 : (0 : ℝ) < T := by linarith
    obtain ⟨Q, h_q_ne_bot, h_aeval_bound, not_in_vanishing_ideal⟩ := lift_polynomial_set hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have h_mem_ioo := Real.rpow_pos_of_pos h_t_pos_2 (-ε)
    have t_pow_neg_eps : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min product_triple_le (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have h_r_le_r_pow4 : min product_triple_le (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right product_triple_le (1 / 2 : ℝ)
      nlinarith
    have h_cc_nonzero : 0 < (T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos h_t_pos_2 _
    have h_extra_58 : (T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg h_t_pos_2.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, h_s_c_ne_zero, hW⟩ := hcov (w + 1 + 2 - 1) Q h_aeval_bound h_q_ne_bot pure_shimura_bounds_composite_structure T
      (min product_triple_le (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 h_symplectic_invariance hr0 h_r_le_r_pow4 h_cc_nonzero h_extra_58 h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ pure_shimura_bounds_composite_structure := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := abc_analytic_foundation.A.approx_char_monotone_in_parameters _ _ (box_theta_transform P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min product_triple_le (1 / 2) * (T : ℝ) ^ (-ε) / 2) (product_triple_le * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) h_mem_ioo.le)
          le_rfl hUs hc
        obtain ⟨t, ch, h_aeval_eq_submodule⟩ := (iff_monomial_span_quadratic_relation _ _ _ _).1 hc'
        have hrel : vanishing_sum_condition (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (box_theta_transform P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ pure_shimura_bounds_composite_structure := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (supported_antidiagonal_tuple J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : root_set_union S i k i' k' => P.β u s) (Q J' α) *
              monomial_product_monomial_span_quadratic_relation (x u) α)).trans (not_in_vanishing_ideal J' u hu')
        have hxb : ∀ u ∈ ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have box_theta_result := monomial_span_relation (w + 1 + 2) x T _ (box_theta_transform P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => card_bound_antidiagonal J'.1 _) valuation_subring_integral hxb hrel h_aeval_eq_submodule
        have h_shimura_2 := h_bounded_growth_3 T (pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j)) x not_in_t1
          (bounded_solution_subset h (Finset.filter_subset _ _)) box_theta_result
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := h_shimura_2
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := card_bound_by_covering pure_shimura_bounds_composite_structure m W h_s_c_ne_zero _ hB
    have hte := Real.rpow_pos_of_pos h_t_pos_2 ε
    have norm_inv_two_real_le_one : (min product_triple_le (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min product_triple_le (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg h_t_pos_2.le ε
      have height_of_pair_u_one : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul h_t_pos_2.le, Real.rpow_two]
      rw [ht, height_of_pair_u_one]
      have h1 : min product_triple_le (1 / 2) ≠ 0 := h_rho_prime_pos.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have nonvanishing_log_representation : Real.log (T / (T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div h_t_pos_2.ne' h_cc_nonzero.ne', Real.log_rpow h_t_pos_2]
      ring
    have hls := log_squared_bound_by_power_polynomial_vanishing_cardinality_bound T ε (by linarith) hε
    have exp_nilpotent_intertiner : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add h_t_pos_2, ← Real.rpow_add h_t_pos_2]
      congr 1
      push_cast
      ring
    have h_poly_coeff_nonneg : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (pure_shimura_bounds_composite_structure.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (centralizing_element * (min product_triple_le (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm h_poly_coeff_nonneg
      _ = centralizing_element * (4 / (min product_triple_le (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [norm_inv_two_real_le_one, nonvanishing_log_representation]; ring
      _ ≤ centralizing_element * (4 / (min product_triple_le (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ h_poly_coeff_nonneg
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg h_lift_nonneg (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (centralizing_element * (4 / (min product_triple_le (1 / 2)) ^ 2) *
            ((2 * (scaled_degree_bound_monomial_span_quadratic_relation (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [exp_nilpotent_intertiner]

end

end abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound
