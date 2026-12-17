module
public import Proofs.equidistribution_error_bound_2
public import Proofs.multidimensional_sieve_approximation
public import Proofs.cone_construction_identities
public import Proofs.weighted_sum_variance
public import Proofs.sieve_reindex_partition
public import Proofs.convolution_pair_independence
public import Proofs.weighted_integral_cone
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.encoding_fiber_decomposition

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

section Depth

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

private theorem scalar_mul_preserves_condition_encoding_fiber_decomposition {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hmeas, ⟨B, hB⟩, h_frobenius_defect_eq, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ha
  refine ⟨fun m => (hmeas m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_frobenius_defect_eq m μ) t.2
  · rw [Pi.smul_apply, house_zero_eq_zero_house_function_and_theta_polynomials m hm, _root_.smul_zero]

private theorem quadratic_form_scalar_homogeneity_encoding_fiber_decomposition (σ : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    cross_sum_p_adic p n (σ • a) (σ • a) = (σ : ℝ) ^ 2 * cross_sum_p_adic p n a a := by
  simp only [cross_sum_p_adic, Finset.mul_sum, inner_product_module_map_teichmuller]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [Set.indicator_of_notMem hμ]

private theorem bilinear_form_scalar_homogeneity_encoding_fiber_decomposition (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    combined_energy p n (σ • a) (σ • c) = (σ : ℝ) ^ 2 * combined_energy p n a c := by
  simp only [combined_energy, quadratic_form_scalar_homogeneity_encoding_fiber_decomposition, mul_add]

private theorem cross_term_scalar_homogeneity (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    integral_correction_term p n (σ • a) (σ • c) = (σ : ℝ) * integral_correction_term p n a c := by
  simp only [integral_correction_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem quadratic_form_level_invariance {m : ℕ} (hmn : m ≤ n) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop m a)
    (hc : decreasing_truncated_sequence_prop m c) (k : ℕ) :
    cross_sum_p_adic p n (cone_correction_term k a c) (cone_correction_term k a c) = cross_sum_p_adic p m (cone_correction_term k a c) (cone_correction_term k a c) := by
  obtain ⟨-, -, -, hza⟩ := ha
  obtain ⟨-, -, -, coeff_complex_height_bound⟩ := hc
  unfold cross_sum_p_adic
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have hasFDeriv_im_of_hasDerivAt : m ≤ i := by simpa using hi
  have h0 : cone_correction_term k a c i = 0 := by
    funext μ
    simp [cone_correction_term, hza i hasFDeriv_im_of_hasDerivAt, coeff_complex_height_bound i hasFDeriv_im_of_hasDerivAt]
  simp [h0, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, inner_product_module_map_teichmuller]

private theorem main_variance_bound_encoding_fiber_decomposition (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    {m : ℕ} (hmn : m ≤ n) (ham : decreasing_truncated_sequence_prop m a) (preservation : decreasing_truncated_sequence_prop m c)
    (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (sieve_nonzero_cond : ∀ m μ, a m μ = c m μ ∨ 1 / 2 ≤ (a m μ : ℝ) - c m μ) (h_card_bound_25 : 4 * hi ≤ N.card * σ)
    (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (σ • a) (σ • c) E₁ E₂ v) s) ^ 2 ≤
      (N.card : ℝ) ^ 2 * σ ^ 2 * combined_energy p n a c - 2 * N.card * σ * integral_correction_term p n a c +
        2 * m * hi ^ 2 * Real.log 2 := by
  have sigma_a_def := scalar_mul_preserves_condition_encoding_fiber_decomposition ha σ
  have h_derivation_in := scalar_mul_preserves_condition_encoding_fiber_decomposition hc σ
  have transition_matrix_existence : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_sigma_bounds : ∀ m, ∀ μ ∈ open_interval_one_to_p p, (σ • c) m μ ≤ (σ • a) m μ ∧ (σ • a) (m + 1) μ ≤ (σ • c) m μ :=
    fun m μ hμ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 σ.2, mul_le_mul_of_nonneg_left (hac m μ hμ).2 σ.2⟩
  have hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, (σ • a) m μ = (σ • c) m μ ∨
      (2 * μ / N.card ≤ ((σ • a) m μ : ℝ) - (σ • c) m μ ∧ ((σ • a) m μ : ℝ) - (σ • c) m μ ≤ μ) := by
    intro m μ _
    rcases sieve_nonzero_cond m μ with h | h
    · left
      simp only [Pi.smul_apply, h]
    · right
      have ha0 : a m μ ≠ 0 := by
        intro h0
        rw [h0, NNReal.coe_zero] at h
        have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
        linarith
      obtain ⟨twelve_sum_le_mu, obtain_component⟩ := hsupp m μ ha0
      have h_submodule_base_ge_one : (a m μ : ℝ) ≤ 1 := by exact_mod_cast imaginary_part_inequality m μ
      have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
      have h_sigma_exists : (0 : ℝ) ≤ σ := NNReal.coe_nonneg _
      have h_lo_bound_2 : (σ : ℝ) ≤ lo := by exact_mod_cast hσ
      have h_card_bound_11 : 4 * (hi : ℝ) ≤ N.card * σ := by exact_mod_cast h_card_bound_25
      have e : ((σ • a) m μ : ℝ) - (σ • c) m μ = σ * ((a m μ : ℝ) - c m μ) := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring
      rw [e]
      constructor
      · rw [div_le_iff₀ transition_matrix_existence]
        nlinarith
      · nlinarith
  have support_subset_insert : ∀ m μ, (σ • a) m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi := fun m μ h => by
    refine hsupp m μ fun h0 => h ?_
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have h_approx_cond_14 := weighted_sum_variance.weighted_sum_variance_bound_weighted_sum_variance (p := p) (n := m) (fun m μ hμ => (h_sigma_bounds m μ hμ).1) hlo hhi support_subset_insert
    (k := N.card) (by omega)
  rw [cone_construction_identities.squared_expansion_cone_construction_identities S hW sigma_a_def h_derivation_in h_sigma_bounds N hk hd hE s, bilinear_form_scalar_homogeneity_encoding_fiber_decomposition, cross_term_scalar_homogeneity,
    quadratic_form_level_invariance hmn (scalar_mul_preserves_condition_encoding_fiber_decomposition ham σ) (scalar_mul_preserves_condition_encoding_fiber_decomposition preservation σ)]
  nlinarith

end Depth

section Rat

variable {p : ℕ} [Fact p.Prime]

private theorem integrability_on_positive_reals_encoding_fiber_decomposition {a : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {lo : ℝ} (over_preserves_membership : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 lo) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioo 1 lo) :=
    Integrable.mono' hI (ham m).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast imaginary_part_inequality m μ)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  by_contra h
  exact hμ.2 (over_preserves_membership m μ (fun h0 => h (by simp [h0])))

private theorem bilinear_decomposition (hW : prime_interval_and_condition_prop) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (over_preserves_membership : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    combined_energy p n a c = weighted_integral_sum_additive_combinatorics_sieve n a a + weighted_integral_sum_additive_combinatorics_sieve n c c := by
  unfold combined_energy
  rw [cone_eq hW hlo over_preserves_membership over_preserves_membership, cone_eq hW hlo hcs hcs]

private theorem main_identity_difference (hW : prime_interval_and_condition_prop) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (ham : ∀ m, Measurable (a m)) (preservation : ∀ m, Measurable (c m)) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    (hc1 : ∀ m μ, c m μ ≤ 1) (over_preserves_membership : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    integral_correction_term p n a c = sum_of_integrals n a - sum_of_integrals n c := by
  unfold integral_correction_term sum_of_integrals
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have complex_structure_sq : open_interval_one_to_p p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hmeas : MeasurableSet (open_interval_one_to_p p) := complex_structure_sq ▸ measurableSet_Ioo
  rw [← integral_indicator hmeas, measure_integral_transform (p := p)]
  · rw [← integral_sub (integrability_on_positive_reals_encoding_fiber_decomposition ham imaginary_part_inequality over_preserves_membership m) (integrability_on_positive_reals_encoding_fiber_decomposition preservation hc1 hcs m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : μ ∈ open_interval_one_to_p p
    · simp only [Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, zero_div]
      have ha0 : a m μ = 0 := by
        by_contra h'
        exact h (complex_structure_sq ▸ ⟨(over_preserves_membership m μ h').1, lt_of_lt_of_le (over_preserves_membership m μ h').2 hlo⟩)
      have hc0 : c m μ = 0 := by
        by_contra h'
        exact h (complex_structure_sq ▸ ⟨(hcs m μ h').1, lt_of_lt_of_le (hcs m μ h').2 hlo⟩)
      simp [ha0, hc0]
  · intro μ hμ
    have h := Set.mem_of_indicator_ne_zero hμ
    rw [complex_structure_sq] at h
    exact h

end Rat

theorem main_existence_theorem_encoding_fiber_decomposition (hS : uniform_nonempty_property) (c₁ : ℕ) :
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
    ∀ B : product_finite_type → Box Q, uniform_random_variable B →
      ∃ h : ℝ, 0 ≤ h ∧
        h ^ 2 ≤ sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') + 2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ∧
        norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B) ≤
          h + (sc.T ^ c₁)⁻¹ + 20 / σ' := by
  obtain ⟨cs_property, h_inv_c_le_s⟩ := polynomial_nonvanishing_eventually c₁
  refine ⟨max cs_property 1, fun c hc w sc g quadratic_fourier_bound hG σ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh J k ν hν hk h_length_bound_2 diff_helper
    σ' hσ1 h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs1 h_exp_bound_35 B hB => ?_⟩
  have imag_lower_bound : cs_property ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_bound_122 : sc.T ^ c ≤ g.β := quadratic_fourier_bound.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have h_continuous_3 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have sieve_nonzero_cond : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.j_n_bound ()
    have hH : 0 ≤ H := by linarith [hC.H_at_least_one]
    have hQ : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_continuous_3 hH) hQ
      _ ≤ _ := h
  have h_approx_cond_14 := h_inv_c_le_s c imag_lower_bound e J hν hk h_length_bound_2 hC.H_at_least_one diff_helper hC.h_log_bound_128 sieve_nonzero_cond σ' hσ1 hΛ R hR1 valuation_compat s hs1 h_exp_bound_35 quadratic_fourier_bound.1.1 B hB
  have hgp := convolution_two_element.prime_avoidance_injection c hc1 sc g quadratic_fourier_bound ν hν h_length_bound_2 hC.H_at_least_one hC.h_log_bound_128 diff_helper s hs1 h_exp_bound_35
  obtain ⟨P, h_weighted_homog_sum, ⟨h7, hinj, hsne⟩, h_remainder_2⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hgp h_approx_cond_14)
    (by norm_num)
  have : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have h_diag := sc.scaled_component_has P h_weighted_homog_sum
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have h_bound_for_k : g.β ≤ (g.β * sc.T) ^ c :=
    le_trans (by nlinarith : g.β ≤ g.β * sc.T) (le_self_pow₀ h_product_ge_one (by omega))
  have hQP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 h_diag.2 _) (by positivity)) (hC.q_lower_bound_4 α)
  have hPQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h := hQP α
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_product_ge_one)
    exact_mod_cast h1.trans h
  obtain ⟨E, trunc_error_bound, h_coord_pair⟩ := additive_combinatorics_sieve.independent_mod_reduction (X := fun α o => B o α) hB hPQ
  have h_sieve_bound_10 : valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => B o α) := by
    refine ⟨trunc_error_bound, fun α => (h_coord_pair α).trans ?_⟩
    have q_pos_3 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have prime_factor_result : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    push_cast
    rw [div_le_iff₀ q_pos_3]
    calc ((P : ℕ) : ℝ) ^ sc.n ≤ g.β⁻¹ * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) := by
          rw [← mul_assoc, mul_comm g.β⁻¹, mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_inv_mul_iff₀ (by linarith)]
          simpa using h_bound_for_k
      _ ≤ sc.τ * Q α := mul_le_mul quadratic_fourier_bound.1.2 (hQP α) (by positivity) (le_trans (by positivity) quadratic_fourier_bound.1.2)
  have h_injective_6 : Function.Injective fun v => ((ν v : ℤ) : algebraic_closure_zmod P) := by
    intro v v' h
    refine hinj ((algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective ?_)
    simp only [map_intCast]
    exact h
  have hsK : ∀ v, (((s - ν v : ℤ)) : algebraic_closure_zmod P) ≠ 0 := by
    intro v h
    refine hsne v ?_
    have h2 : ((s - ν v : ℤ) : ZMod (P : ℕ)) = 0 :=
      (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective (by rw [map_intCast, map_zero]; exact h)
    rw [Int.cast_sub, sub_eq_zero] at h2
    exact h2
  have commutator_in_r := convolution_two_element.multi_convolution_product_formula w P h7 e (fun α => (J α).iterative_join) hC.span_abbrev ν σ' s trunc_error_bound
  have hd := h_remainder_2 E h_sieve_bound_10 h_injective_6 hsK _ commutator_in_r.1
  rw [commutator_in_r.2] at hd
  set X := norm_from_origin (fibonacci_map_zmod_p (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S P ν) (convolution_two_element.core_W_prime_M_F w P h7 sc.n e st σ' E)
    (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P s)) with hX
  have hK : (0 : ℝ) < (k : ℝ) * σ' := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℝ) < (σ' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hσ1
    positivity
  have h_log_height_nonneg_4 : 0 ≤ X := by rw [hX]; exact dist_nonneg
  refine ⟨((k : ℝ) * σ')⁻¹ * X, by positivity, ?_, ?_⟩
  · have h_lo_nonneg_2 : (0 : ℝ) ≤ lo := by linarith [hσ1, (show (1 : ℝ) ≤ σ' by exact_mod_cast hσ1)]
    have h_ratio_nonneg : (0 : ℝ) ≤ hi := by linarith
    have h_coe_to_nnreal_2 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal lo h_lo_nonneg_2
    have coe_to_nnreal_eq : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal hi h_ratio_nonneg
    have hcard : (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S (P : ℕ) ν).card = k := entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.three_elements_card hinj
    have hwit := main_variance_bound_encoding_fiber_decomposition (w.sys        P h7) w.rational_linear_map_integrality (a := st (e.up ())) (c := st (e.lo ()))
      (J _).iterative_join (J _).iterative_join hC.depth (hC.iterative_join _) (hC.iterative_join _)
      (fun j μ _ => ⟨(hC.span_abbrev () j  μ).1, (hC.span_abbrev () j μ).2.1⟩) (J _).le_one
      (lo := lo.toNNReal) (hi := hi.toNNReal)
      (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_one, h_coe_to_nnreal_2]
        exact le_trans (by exact_mod_cast hσ1) h_lo_bound_2))
      (by rw [coe_to_nnreal_eq, h_coe_to_nnreal_2]; exact hhi)
      (fun j μ h => by rw [h_coe_to_nnreal_2, coe_to_nnreal_eq]; exact hs _ j μ h)
      (convolution_two_element.distinct_columns_independent                 trunc_error_bound (convolution_two_element.up_lo_distinct e))
      (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S (P : ℕ) ν) (by rw [hcard]; exact hk)
      (σ := σ') (NNReal.coe_le_coe.mp  (by rw [h_coe_to_nnreal_2]; exact h_lo_bound_2))
      (fun j μ => (hC.span_abbrev () j μ).2.2.2)
      (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, coe_to_nnreal_eq, hcard]
        exact h_card_bound_25))
      (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime (P : ℕ) s)
    have h_exists_bounded : sc.lo ≤ ((P : ℕ) : ℝ) := h_diag.1
    rw [bilinear_decomposition w.rational_linear_map_integrality h_exists_bounded (J _).supp (J _).supp,
      main_identity_difference w.rational_linear_map_integrality h_exists_bounded (J _).iterative_join.1 (J _).iterative_join.1 (J _).le_one (J _).le_one (J _).supp (J _).supp,
      hcard] at hwit
    rw [coe_to_nnreal_eq] at hwit
    have hsq : sum_st_diagonal sc.n st = weighted_integral_sum_additive_combinatorics_sieve sc.n (st (e.up ())) (st (e.up ())) +
        weighted_integral_sum_additive_combinatorics_sieve sc.n (st (e.lo ()))    (st (e.lo ())) := by
      unfold sum_st_diagonal
      rw [(convolution_two_element.two_element_type_univ e).1,       Finset.sum_pair (convolution_two_element.two_element_type_univ e).2]
    have main_theorem_assembly_3 : sum_st_difference_up_lo e sc.n st = sum_of_integrals sc.n (st (e.up ())) - sum_of_integrals sc.n (st (e.lo ())) := by
      unfold sum_st_difference_up_lo
      rw [Fintype.sum_unique]
    have h_span_bound : X ^ 2 ≤ ((k : ℝ) * σ') ^ 2 * sum_st_diagonal sc.n st - 2 * ((k : ℝ) * σ') * sum_st_difference_up_lo e sc.n st +
        2 * m * hi ^ 2 * Real.log 2    := by
      rw [hsq, main_theorem_assembly_3]
      have : X ^ 2 = norm_from_origin (fibonacci_map_zmod_p (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S P ν)
          (fun v => cone_construction_cone_evaluation_decomposition_2 (w.sys P   h7) sc.n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v)
          (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P s)) ^ 2 := rfl
      rw [this]
      refine hwit.trans (le_of_eq ?_)
      ring
    calc (((k : ℝ) * σ')⁻¹ * X) ^ 2    = X ^ 2 / ((k : ℝ) * σ') ^ 2 := by
          rw [mul_pow, inv_pow, inv_mul_eq_div]
      _ ≤ (((k : ℝ) * σ') ^ 2 * sum_st_diagonal sc.n st - 2 * ((k : ℝ) * σ') * sum_st_difference_up_lo e sc.n st +
            2 * m * hi ^ 2 * Real.log  2) / ((k : ℝ) * σ') ^ 2 :=
          div_le_div_of_nonneg_right   h_span_bound (by positivity)
      _ = _ := by
          field_simp
  · have h2 : norm_from_origin ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).core_morphism_map (fibonacci_map_zmod_p (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S P ν)
        (convolution_two_element.core_W_prime_M_F w P h7 sc.n e st σ' E) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P s))) = ((k : ℝ) * σ')⁻¹ * X := by
      rw [normed_smul_metric_space.norm_smul_nnreal, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
      push_cast
      rfl
    have h1 : norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B) =
        norm_from_origin (w.A.field_map P ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B)) :=
      (matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _).symm
    rw [h1]
    have h3 := dist_triangle (w.A.field_map P ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
      lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B))
      ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).core_morphism_map (fibonacci_map_zmod_p (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S P ν)
        (convolution_two_element.core_W_prime_M_F w P h7 sc.n e st σ' E) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P s))) 0
    change dist _ 0 ≤ _
    change _ ≤ _ + norm_from_origin _ at h3
    rw [h2] at h3
    linarith

end spectral_character_approximation.encoding_fiber_decomposition
