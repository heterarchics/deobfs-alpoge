module
public import Proofs.interpolation_swap_structure
public import Proofs.frobenius_ideal_structure
public import Proofs.prime_conductor_lower_bound
public import Proofs.binary_valued_function

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence.rational_weight_sum_disjointness

open additive_combinatorics_sieve

theorem distinct_indices_disjoint_support (g : Parameters) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.scaled_indicator i) (hj : μ ∈ g.scaled_indicator j) :
    False := by
  have h1 := hi.2
  have h2 := hj.1
  have hij' : i + 1 ≤ j := hij
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hc g.h_eta_pos_3.le
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_pos_x.le
  linarith

theorem indicator_of_support_at_element (g : Parameters) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.scaled_indicator j) (i : ℕ) :
    (g.scaled_indicator i).indicator (1 : ℝ → ℝ≥0) μ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [hμ]
  · rw [Set.indicator_of_notMem]
    intro hi
    rcases lt_or_gt_of_ne h with h' | h'
    · exact distinct_indices_disjoint_support g h' hi hμ
    · exact distinct_indices_disjoint_support g h' hμ hi

theorem windowed_indicator_evaluation (g : Parameters) (i₀ i₁ m : ℕ) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.scaled_indicator j) :
    g.interval_indicator_sum i₀ i₁ m μ = if m = 0 ∧ j ∈ Finset.Ico i₀ i₁ then 1 else 0 := by
  unfold Parameters.interval_indicator_sum
  by_cases hm : m = 0
  · simp [hm, indicator_of_support_at_element g hμ]
  · simp [hm]

theorem index_bound_property (g : Parameters) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.consistent_weighting (g.interval_indicator_sum i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · rw [windowed_indicator_evaluation g i₀ i₁ m hμ, windowed_indicator_evaluation g i₀ i₁ m hμ']
  · unfold Parameters.interval_indicator_sum
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (hμ i (by omega)) _
    · rfl

theorem zero_function_properties (g : Parameters) (n : ℕ) :
    decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) ∧ g.consistent_weighting (0 : ℕ → ℝ → ℝ≥0) ∧ ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
  ⟨⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence.rational_weight_sum_disjointness

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)}
  {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}

theorem existence_of_bounded_element_field_parameter_bounds_and_existence (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    (I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi') (hlo : lo ≤ lo') :
    ∃ signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y),
      decomposition_data_prop x y I.hxy X (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) σ lo signed_divisors ∧ signed_divisors.parameter_conditions lo' hi' := by
  classical
  have hx : ∀ m μ, main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (x, σ) m μ = auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ := by
    intro m μ
    simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
    rw [if_pos trivial, ← I.pos_eq_x, I.curve_exponent_enumeration_injective.extend_apply]
  have hy : ∀ τ m μ, main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
    split_ifs
    · rw [Function.extend_apply' _ _ _ (fun ⟨α, hα⟩ => I.y_not_in_range ⟨α, hα⟩)]
      rfl
    · rfl
  have hoff : ∀ γ τ, τ ≠ σ → main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (γ, τ) = 0 := by
    intro γ τ h
    simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
    rw [if_neg h]
  have hx1 : ∀ m μ, 1 ≤ m → auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ = 0 := by
    intro m μ hm
    simp [auxiliary_nonneg_function, Parameters.interval_indicator_sum, show m ≠ 0 by omega]
  have analytic_approx_3 : 1 ≤ r_val := by linarith [K.h_lower_bound_17]
  have not_in_t1 : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ analytic_approx_3
  have h_continuous_4 : sc.T ^ c ≤ g.β := K.jacobian_u_bound_exp.1.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ not_in_t1).trans h_continuous_4
  have hΓ : sc.T ^ c ≤ (K.Γ : ℝ) := by
    have h1 : g.β ≤ g.β * r_val := le_mul_of_one_le_right (by linarith) analytic_approx_3
    have h2 : 1 ≤ g.β * r_val := one_le_exp_beta.trans h1
    have h3 : g.β * r_val ≤ (g.β * r_val) ^ 3 := le_self_pow₀ h2 (by norm_num)
    linarith [K.cubic_bound_8]
  have hQ : (algebraic_closure_Q_in_C y : ℝ) * sc.T ^ c ≤ algebraic_closure_Q_in_C x :=
    (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)).trans I.ratio
  have consistency_condition_masking : lo ≤ g.β * sc.T ^ 2 := by
    have t_le_l30 : r_val ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ analytic_approx_3 (by norm_num)
    have h2 : r_val ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) t_le_l30 2
    calc lo ≤ hi := I.lo_le
      _ ≤ g.β * r_val ^ 2 := I.upper_bound_epsilon_bound_formulas_2
      _ ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hν : (Fintype.card ν : ℝ) ≤ r_val ^ 4 + 2 := by linarith [I.card]
  have hN : K.U.good_sequence_properties (fun α => algebraic_closure_Q_in_C (pos α)) := K.weak_norm_gives_coverage fun α => K.good_implies_weak_norm (I.aux_height_data_2 α)
  have h_morphism_eval_4 : ∀ α, decreasing_truncated_sequence_prop sc.n (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) ∧ g.consistent_weighting (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) ∧
      ∀ m μ, auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p) m μ ≤ 1 := by
    intro α
    have J := K.U.truncated_polynomial_derivative_eval α (algebraic_closure_Q_in_C (pos α)) (hN α).2.1 (hN α).2.2
    refine ⟨?_, rational_weight_sum_disjointness.index_bound_property g (K.threshold_le α), J.le_one⟩
    have hs := J.iterative_join
    rw [K.h_params_match.2.1] at hs
    exact hs
  have complex_sign_to_zmod2 : ∀ γ τ, main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (γ, τ) = 0 ∨
      ∃ α, main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (γ, τ) = auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p) := by
    intro γ τ
    by_cases hτ : τ = σ
    · by_cases hγ : ∃ α, pos α = γ
      · obtain ⟨α, rfl⟩ := hγ
        refine Or.inr ⟨α, ?_⟩
        simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
        rw [if_pos hτ, I.curve_exponent_enumeration_injective.extend_apply]
      · refine Or.inl ?_
        simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
        rw [if_pos hτ, Function.extend_apply' _ _ _ hγ]
        rfl
    · exact Or.inl (hoff γ τ hτ)
  have h_open_cover : K.bounded_family_condition algebraic_closure_Q_in_C (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) := by
    refine ⟨fun i => ?_, I.ok.2⟩
    obtain ⟨γ, τ⟩ := i
    rcases complex_sign_to_zmod2 γ τ with h | ⟨α, h⟩
    · rw [h]
      exact rational_weight_sum_disjointness.zero_function_properties g sc.n
    · rw [h]
      exact h_morphism_eval_4 α
  have hint : ∀ m μ, main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (y, σ) m μ ≤ main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (x, σ) m μ ∧
      main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (x, σ) (m + 1) μ ≤ main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (y, σ) m μ := by
    intro m μ
    simp only [hy, hx]
    rw [hx1 (m + 1) μ (by omega)]
    exact ⟨bot_le, le_rfl⟩
  have sieve_nonzero_cond : ∀ m μ, (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (x, σ) m μ : ℝ) - main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (y, σ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ lo * ((main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (x, σ) m μ : ℝ) -
        main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (y, σ) m μ) ∧
      lo * ((main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (x, σ) m μ : ℝ) - main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (y, σ) m μ) ≤ μ := by
    intro m μ h
    simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
    rcases weight_evaluation_and_degree_bounds.binary_valued_function_weight_evaluation_and_degree_bounds g (K.iA α₀) (prime_power_exponent p) m μ with h0 | h1
    · exact absurd (by rw [h0]; rfl) h
    · have hw := I.mu_in_range m μ h
      rw [h1, NNReal.coe_one, mul_one]
      refine ⟨?_, hlo.trans hw.1⟩
      have hd : g.β / sc.T ^ 2 ≤ g.β := div_le_self (by linarith) (one_le_pow₀ not_in_t1)
      linarith [I.lower_endpoint_bound]
  have heq : ∀ τ', τ' ≠ σ → main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (x, τ') = main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) (y, τ') :=
    fun τ' h => by rw [hoff x τ' h, hoff y τ' h]
  obtain ⟨signed_divisors, h_weighted_bound_5⟩ := swap_decomposition_construction.swap_construction K hc hc₂ h_open_cover hν I.equiv_extension_preserves_injectivity I.hxy hQ σ I.lower_endpoint_bound consistency_condition_masking hint sieve_nonzero_cond heq
  refine ⟨signed_divisors, h_weighted_bound_5, ?_⟩
  intro m μ h
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_weighted_bound_5
  rw [ha, ha] at h
  have e1 : decode_node x y I.hxy none = x := rfl
  have e2 : decode_node x y I.hxy (some (.inr signed_divisors.j)) = y := rfl
  rw [e1, e2, hτ, hy, hx, NNReal.coe_zero, sub_zero] at h
  exact I.mu_in_range m μ h

theorem lo_le_hi (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi') :
    lo' ≤ hi' := by
  have hf1 : prime_ideal_conductor p ≠ 1 := fun h => I.hσ ((degree_one_iff_identity_automorphism p K.frob).1 h)
  have hf2 : 2 ≤ prime_ideal_conductor p := by
    have := field_prime_conductor_bound.prime_lower_bound_field_prime_conductor_bound p
    omega
  have hP2 : (2 : ℝ) ≤ prime_ideal_degree p := by exact_mod_cast p.1.P.2.two_le
  have hQ : (prime_ideal_degree p : ℝ) ≤ prime_power_exponent p := by
    unfold prime_power_exponent
    exact le_self_pow₀ (by linarith) (by omega)
  obtain ⟨hm, -, -, -⟩ := sieve_step_bound g (K.iA α₀) (show 1 ≤ prime_power_exponent p by linarith)
  have hpos : 0 < single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p)) := by
    have hl : Real.log 2 ≤ Real.log (prime_power_exponent p) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    have h3 := g.eta_bound_5
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) 0 μ : ℝ) ≠ 0 := by
    by_contra h0
    push_neg at h0
    have h_val_bound_10 : single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p)) = 0 := by simp [single_weight_integral_sum, h0]
    linarith
  exact (I.mu_in_range 0 μ hμ).1.trans (I.mu_in_range 0 μ hμ).2

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence
