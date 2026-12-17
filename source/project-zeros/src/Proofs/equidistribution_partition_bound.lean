module
public import Proofs.sieve_reindex_partition
public import Proofs.equidistribution_error_bound_2
public import Proofs.convolution_pair_independence
public import Proofs.taylor_companion_matrix
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.partition_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair
open spectral_character_approximation.convolution_two_element additive_combinatorics_sieve.Cone

private theorem monotone_torsion_free_submodule_injectivity {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : decreasing_truncated_sequence_prop m a) (hmn : m ≤ n) : decreasing_truncated_sequence_prop n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

theorem main_equidistribution_bound_partition_equidistribution (hS : uniform_nonempty_property) (c₁ : ℕ) :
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
      sc.ω.weight_exception_sum_bound (1 / 4) fun P =>
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω α => E α ω) →
          (∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) ω) ≤ sc.τ) →
          inner_product_form (w.A.field_map P ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
          (fun o => zmod_shift_add (B' o) (Z o)))) (kernel_quotient_path_construction (w.A.res P) B') ≤
            inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (neighborhood_measure_from_union g m l L) (E α)) (kernel_quotient_path_construction (w.A.res P) B') +
              ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
  obtain ⟨cS, hS0⟩ := spectral_character_approximation.global_zeta_properties.polynomial_nonvanishing_eventually c₁
  refine ⟨max cS 1, fun c hc w sc g quadratic_fourier_bound hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi h_bound_70 J k ν hν hk h_length_bound_2
    diff_helper σ' hσ h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_omega_bound_2 => ?_⟩
  have imag_lower_bound : cS ≤ c := le_of_max_le_left hc
  have hc1 : 1 ≤ c := le_of_max_le_right hc
  have hB : uniform_random_variable (fun o => zmod_shift_add (B' o) (Z o)) :=
    spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds spectral_character_approximation.global_zeta_properties.box_pair_to_product_map _ h_omega_bound_2
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hβ : 1 ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := quadratic_fourier_bound.2.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    linarith
  have sieve_nonzero_cond : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h1 := hCS.j_n_bound ()
    have h_alg_indep_apply : 0 ≤ H := by linarith [hCS.H_at_least_one]
    have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) c
    have h3 : H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h_alg_indep_apply) (Nat.cast_nonneg _)
    exact h3.trans h1
  have h_approx_cond_14 := hS0 c imag_lower_bound e J hν hk h_length_bound_2 hCS.H_at_least_one diff_helper hCS.h_log_bound_128 sieve_nonzero_cond σ' hσ hΛ R hR1 valuation_compat s hs h_exp_bound_35 quadratic_fourier_bound.1.1 _ hB
  have cone_satisfaction := prime_avoidance_injection c hc1 sc g quadratic_fourier_bound ν hν h_length_bound_2 hCS.H_at_least_one hCS.h_log_bound_128 diff_helper s hs h_exp_bound_35
  refine prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.weight_exception_sum_bound.and_complexity _ h_approx_cond_14 cone_satisfaction) (by norm_num) fun P _ hP E trunc_error_bound h_coord_pair => ?_
  obtain ⟨hP1, h7, hinj, hsne⟩ := hP
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_sieve_bound_10 : valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) := ⟨trunc_error_bound, h_coord_pair⟩
  have h_injective_6 : Function.Injective fun v => ((ν v : ℤ) : algebraic_closure_zmod P) := by
    intro a b h
    apply hinj
    apply (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective
    simpa using h
  have hsK : ∀ v, (((s - ν v : ℤ)) : algebraic_closure_zmod P) ≠ 0 := by
    intro v h
    apply hsne v
    apply (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective
    rw [Int.cast_sub, sub_eq_zero] at h
    simpa using h
  have decreasing_sequence : ∀ α, decreasing_truncated_sequence_prop sc.n (st α) := fun α => monotone_torsion_free_submodule_injectivity (hCS.iterative_join α) hCS.depth
  obtain ⟨extended_node_to_base, h_conjunction_snd⟩ := multi_convolution_product_formula w P h7 e decreasing_sequence hCS.span_abbrev ν σ' s trunc_error_bound
  have hd := hP1 E h_sieve_bound_10 h_injective_6 hsK _ extended_node_to_base
  rw [h_conjunction_snd] at hd
  have h_local_analytic_frac : Loc B' := (uniform_random_variable.fst_2 h_omega_bound_2).1
  set X := w.A.field_map P ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
    (fun o => zmod_shift_add (B' o) (Z o))) with hX
  set y := core_W_prime_M_F w P h7 sc.n e st σ' E with hy
  set Y := (((k : ℝ≥0) * σ')⁻¹ • (w.core P).core_morphism_map (fibonacci_map_zmod_p (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S P ν) y
    (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P s))) with h_y_def_4
  have h_inner_bound_5 : inner_product_form X (kernel_quotient_path_construction (w.A.res P) B') ≤ inner_product_form Y (kernel_quotient_path_construction (w.A.res P) B') + dist X Y * norm_from_origin (kernel_quotient_path_construction (w.A.res P) B') := by
    have h4 := cross_inner_product_approx (kernel_quotient_path_construction (w.A.res P) B') X Y
    rw [inner_symm_normed_cone_structure (kernel_quotient_path_construction (w.A.res P) B') X, inner_symm_normed_cone_structure (kernel_quotient_path_construction (w.A.res P) B') Y] at h4
    have h5 := (abs_le.1 h4).2
    nlinarith [norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction (w.A.res P) B'), dist_nonneg (x := X) (y := Y)]
  have h_inner_product_eq_3 : inner_product_form Y (kernel_quotient_path_construction (w.A.res P) B') = inner_product_form (((k : ℝ≥0) * σ')⁻¹ • fibonacci_map_zmod_p (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S P ν) y
      (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P s)) (kernel_quotient_path_construction (w.core P).W' B') := by
    rw [h_y_def_4, ← (w.core P).nnonneg_smul, ← (w.core P).localized_construction h_local_analytic_frac, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
  have h_measurable_union : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.pairing_map i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  have h_ball_bound_2 : decreasing_truncated_sequence_prop sc.n (neighborhood_measure_from_union g m l L) := cone_ball hCS.depth h_measurable_union
  have hle : ∀ α j μ, st α j μ ≤ neighborhood_measure_from_union g m l L j μ := by
    intro α j μ
    by_cases h0 : st α j μ = 0
    · rw [h0]; exact zero_le
    have hjm : j < m := by
      by_contra hj
      exact h0 (by rw [(hCS.iterative_join α).2.2.2 j (not_lt.1 hj)]; rfl)
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ h0
    have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.pairing_map i := Set.mem_biUnion hi hμ
    have hind : (⋃ i ∈ Finset.Ico l (l + L), g.pairing_map i).indicator (1 : ℝ → ℝ≥0) μ = 1 :=
      Set.indicator_of_mem hmem _
    simp only [neighborhood_measure_from_union, sigma_reindexed_sum, hjm, ↓reduceIte, hind]
    exact hCS.le_one α j μ
  have hfr := main_inequality_two_element (w.sys P h7) w.rational_linear_map_integrality e decreasing_sequence hCS.span_abbrev h_ball_bound_2 hle hsupp ν hk hinj σ' hσ h_lo_bound_2 h_card_bound_25 s
    (E := fun ω α => E α ω) trunc_error_bound h_local_analytic_frac
  have g_lt_encard : (w.core P).core_morphism_map (cone_module_from_family (w.sys P h7) sc.n (fun _ => neighborhood_measure_from_union g m l L) fun ω α => E α ω) =
      span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (neighborhood_measure_from_union g m l L) (E α) := by
    rw [cone_module_from_family, additive_combinatorics_sieve.core_linear_map]
    simp [main_construction_data_additive_combinatorics_sieve.parallel_set, h7]
  have height_product_bound_height_invariance_and_dependence : inner_product_form Y (kernel_quotient_path_construction (w.A.res P) B') ≤ inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (neighborhood_measure_from_union g m l L) (E α))
      (kernel_quotient_path_construction (w.A.res P) B') := by
    rw [h_inner_product_eq_3, ← g_lt_encard, ← (w.core P).localized_construction h_local_analytic_frac, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
    exact hfr
  have h_red : norm_from_origin (kernel_quotient_path_construction (w.A.res P) B') ≤ √(∑ α, Real.log (Q α)) := by
    have h2 : norm_from_origin (kernel_quotient_path_construction (w.A.res P) B') ^ 2 = ∑ α, Real.log (Q α) := by
      rw [norm_sq_W_eq_H h_local_analytic_frac, (uniform_random_variable.fst_2 h_omega_bound_2).H, Fintype.card_pi, Nat.cast_prod,
        Real.log_prod (fun α _ => by rw [ZMod.card]; exact_mod_cast NeZero.ne (Q α))]
      simp [ZMod.card]
    rw [← h2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have h_sigma_exists : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hdn : dist X Y * norm_from_origin (kernel_quotient_path_construction (w.A.res P) B') ≤
      ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
    have h_pow_le_pow_48 : (sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ) ≤ (sc.T ^ c₁)⁻¹ + 40 / σ' := by
      gcongr
      norm_num
    calc dist X Y * norm_from_origin (kernel_quotient_path_construction (w.A.res P) B') ≤ ((sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) :=
          mul_le_mul hd h_red (norm_nonneg_normed_cone_structure_3 _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h_pow_le_pow_48 (Real.sqrt_nonneg _)
  linarith

end spectral_character_approximation.global_zeta_properties.partition_equidistribution
