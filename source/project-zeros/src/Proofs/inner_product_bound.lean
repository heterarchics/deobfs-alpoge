module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.partition_counting_bound
public import Proofs.equidistribution_partition_bound
public import Proofs.partition_equidistribution
public import Proofs.box_projection_surjective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.partition_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

theorem main_bound_unit_empty (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      inner_product_form ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
                          (fun o => zmod_shift_add (B' o) (Z o))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ (sc.T ^ c₁)⁻¹ + 50 * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨power_of_two_bound_approximation_framework, hW⟩ := main_equidistribution_bound_partition_equidistribution hS (c₁ + 2)
  obtain ⟨mod_Mprime_lift, hC⟩ := main_approximation_bound_partition_equidistribution hS (c₁ + 1)
  refine ⟨max power_of_two_bound_approximation_framework mod_Mprime_lift, fun c hc w sc g hR hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi h_bound_70 J k ν hν hk h_length_bound_2 diff_helper σ' hσ h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_omega_bound_2 => ?_⟩
  have hP := hW c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi h_bound_70 J ν hν hk h_length_bound_2 diff_helper σ' hσ h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_omega_bound_2
  have hcard : (Fintype.card σ : ℝ) ≤ 2 := by
    have h2 : Fintype.card σ = 2 := by
      rw [← Fintype.card_congr e]
      simp
    rw [h2]
    norm_num
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.prime_norm_leq_threshold
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hδ : 0 ≤ ((sc.T ^ (c₁ + 2))⁻¹ + 40 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) := by positivity
  have h1 := hC c (le_of_max_le_right hc) w sc g hR hG m l L q₀ N Q hCS.prime hCS.prime_norm_leq_threshold hCS.weight_formula_mid_range
    hCS.exp_ceil_log_over_eta_bound hCS.depth hCS.n_at_least_eight hCS.q_lower_bound hCS.log_q_bound_4 hCS.q_lower_bound_4 hcard B' Z h_omega_bound_2 _ _ hδ hP
  refine h1.trans ?_
  have hθ : √(∑ α, Real.log (Q α)) ≤ sc.T := by
    have hs1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.log_q_bound_4 α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs1
    have pfaffian_as_determinant_of_submatrix : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by nlinarith
    calc √(∑ α, Real.log (Q α)) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt pfaffian_as_determinant_of_submatrix
      _ = sc.T := Real.sqrt_sq valuation_subring_integral.le
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e1, e2]
  have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ valuation_subring_integral]; linarith
  have hx : a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ := by
    calc a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ * sc.T⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have h_sigma_exists : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hy : 40 / (σ' : ℝ) * √(∑ α, Real.log (Q α)) ≤ 50 * √(∑ α, Real.log (Q α)) / σ' := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ h_sigma_exists.le
    nlinarith [Real.sqrt_nonneg (∑ α, Real.log (Q α))]
  have h_abs_bound_3 := mul_le_mul_of_nonneg_left hTi ha0.le
  nlinarith

end spectral_character_approximation.global_zeta_properties.partition_equidistribution

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

theorem main_bound_general_fintype (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      inner_product_form ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
                          (fun o => zmod_shift_add (B' o) (Z o))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
        (sc.T ^ c₁)⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨cS, hSp⟩ := partition_equidistribution.main_counting_bound_partition_equidistribution hS (c₁ + 1)
  obtain ⟨conditional_weight_function, hPl⟩ := partition_equidistribution.main_bound_unit_empty hS (c₁ + 1)
  refine ⟨max cS conditional_weight_function, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi h_bound_70 J k ν hν hk h_length_bound_2 diff_helper σ' hσ h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_omega_bound_2 => ?_⟩
  refine (hSp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi h_bound_70 J ν hν hk h_length_bound_2 diff_helper σ' hσ h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_omega_bound_2).trans ?_
  refine (add_le_add (add_le_add (Finset.sum_le_sum fun π _ =>
    hPl c (le_of_max_le_right hc) w sc g hR hG partition_equidistribution.unit_empty_equiv_fin_two (fun i => st (partition_equidistribution.index_pair_from_pi e π i)) m l
      L q₀ (fun i => N (partition_equidistribution.index_pair_from_pi e π i)) (fun i => Q (partition_equidistribution.index_pair_from_pi e π i)) H
      (partition_equidistribution.reindex_sieve_property e hCS π) lo hi (fun _ j μ h => hst _ j μ h) hhi h_bound_70
      (fun i => J (partition_equidistribution.index_pair_from_pi e π i)) ν hν hk h_length_bound_2 diff_helper σ' hσ h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 _ _
      (partition_equidistribution.partition_preserves_property e h_omega_bound_2 π)) le_rfl) le_rfl).trans ?_
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.prime_norm_leq_threshold
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_sigma_exists : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have nonvanishing_log_representation : ∀ α, 0 ≤ Real.log (Q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  set θ := √(∑ α, Real.log (Q α)) with h_theta_def
  have hθπ : ∀ π, √(∑ i, Real.log (Q (partition_equidistribution.index_pair_from_pi e π i))) ≤ θ := fun π => by
    apply Real.sqrt_le_sqrt
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun α => Real.log (Q α))
      (Finset.subset_univ (Finset.univ.map ⟨_, partition_equidistribution.index_pair_injective_partition_equidistribution e π⟩)) fun α _ _ => nonvanishing_log_representation α
    rw [Finset.sum_map] at h
    simpa using h
  have hsum : ∑ π, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * √(∑ i, Real.log (Q (partition_equidistribution.index_pair_from_pi e π i))) / (σ' : ℝ)) ≤
      Fintype.card Pl * ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / σ') := by
    calc _ ≤ ∑ h_perm : Pl, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / (σ' : ℝ)) := Finset.sum_le_sum fun π _ => by
            gcongr
            exact hθπ π
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_trans (add_le_add (add_le_add hsum le_rfl) le_rfl) ?_
  have h_conj_apply : (Fintype.card Pl : ℝ) * 2 + Fintype.card h_pl_type = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have threshold_x : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hCS.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have card_nonneg : (0 : ℝ) ≤ Fintype.card h_pl_type := Nat.cast_nonneg _
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  rw [e1]
  have wronskian_vanishing_membership : ((Fintype.card Pl : ℝ) + 1) * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one valuation_subring_integral]
    linarith
  set u := θ / (σ' : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have d1 : 50 * θ / (σ' : ℝ) = 50 * u := by rw [hu, mul_div_assoc]
  have d2 : 60 * (Fintype.card σ : ℝ) * θ / σ' = 60 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  have d3 : 100 * (Fintype.card σ : ℝ) * θ / σ' = 100 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  rw [d1, d2, d3]
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left wronskian_vanishing_membership ha0.le
  have degree_formula_local_embedding_approximation : (Fintype.card Pl : ℝ) * 2 * u ≤ Fintype.card σ * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu0
  nlinarith

end spectral_character_approximation.global_zeta_properties
