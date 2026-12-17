module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.sieve_support_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measurable_step_function_sieve_support_properties {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') : Measurable f := by
  have h : f = (fun j : ℤ => f (j * η)) ∘ (fun u => ⌊u / η⌋) := by
    funext u
    show f u = f (⌊u / η⌋ * η)
    exact hf _ _ (by simp [hη.ne'])
  rw [h]
  exact measurable_from_top.comp ((measurable_id.div_const η).floor)

theorem measurable_discretized_function {a₀ η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') (d : ℕ) : Measurable (indicator_def a₀ f d) := by
  have hg : Measurable fun μ : ℝ => f (Real.log (a₀ / μ)) :=
    (measurable_step_function_sieve_support_properties hη hf).comp (Real.measurable_log.comp (measurable_const.div measurable_id))
  unfold indicator_def
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const hg)) measurable_const measurable_const

theorem floor_log_ratio_formula (g : Parameters) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {i : ℕ}
    {μ : ℝ} (hμ : μ ∈ g.pairing_map i) : ⌊Real.log (a₀ / μ) / g.η⌋ = (g.K : ℤ) - i - 1 := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have hμ0 : 0 < μ := lt_trans (by positivity) h1
  have hl : Real.log (a₀ / μ) = Real.log g.β + g.K * g.η - Real.log μ := by
    rw [ha, Real.log_div (by positivity) hμ0.ne', Real.log_mul hβ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have l1 : Real.log g.β + i * g.η < Real.log μ := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have choice_q_H_pi_bound : Real.log μ ≤ Real.log g.β + (i + 1) * g.η := by
    have := Real.log_le_log hμ0 h2
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Int.floor_eq_iff, hl]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; nlinarith
  · rw [div_lt_iff₀ hη]; nlinarith

theorem log_ratio_sign_or_lower_bound (g : Parameters) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {μ : ℝ} (hμ0 : 0 < μ)
    (hoff : ∀ i < g.K, μ ∉ g.pairing_map i) : Real.log (a₀ / μ) < 0 ∨ g.K * g.η ≤ Real.log (a₀ / μ) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hu0, hu1⟩ := hc
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have exp_nilpotent_intertiner : Real.exp (Real.log (a₀ / μ)) = a₀ / μ := Real.exp_log (div_pos ha0 hμ0)
  generalize hu : Real.log (a₀ / μ) = u at hu0 hu1 exp_nilpotent_intertiner
  have hj1 : (⌊u / g.η⌋₊ : ℝ) ≤ u / g.η := Nat.floor_le (div_nonneg hu0 hη.le)
  have hj2 : u / g.η < ⌊u / g.η⌋₊ + 1 := Nat.lt_floor_add_one _
  have j_not_in_k : ⌊u / g.η⌋₊ < g.K := by
    rw [Nat.floor_lt (div_nonneg hu0 hη.le), div_lt_iff₀ hη]; exact hu1
  apply hoff (g.K - 1 - ⌊u / g.η⌋₊) (by omega)
  have hμ : μ = g.β * Real.exp (g.K * g.η - u) := by
    rw [Real.exp_sub, ← mul_div_assoc, ← ha, exp_nilpotent_intertiner]
    field_simp
  have hcast : ((g.K - 1 - ⌊u / g.η⌋₊ : ℕ) : ℝ) = g.K - 1 - ⌊u / g.η⌋₊ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [le_div_iff₀ hη] at hj1
  rw [div_lt_iff₀ hη] at hj2
  unfold Parameters.pairing_map
  rw [hμ, hcast]
  constructor
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hβ
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem discretized_function_properties (g : Parameters) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {m : ℕ} {f : ℝ → ℝ}
    (hcell : ∀ u u', ⌊u / g.η⌋ = ⌊u' / g.η⌋ → f u = f u') (hle : ∀ u, f u ≤ m)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ u, u < 0 ∨ g.K * g.η ≤ u → f u ≤ 0) :
    decreasing_truncated_sequence_prop m (indicator_def a₀ f) ∧ g.consistent_weighting (indicator_def a₀ f) ∧ ∀ d μ, indicator_def a₀ f d μ ≤ 1 := by
  have h1 : ∀ d μ, indicator_def a₀ f d μ ≤ 1 := by
    intro d μ; unfold indicator_def; split_ifs <;> simp
  refine ⟨⟨fun d => measurable_discretized_function g.h_eta_pos_4 hcell d, ⟨1, h1⟩, ?_, ?_⟩, ⟨?_, ?_⟩, h1⟩
  · intro d μ
    unfold indicator_def
    by_cases h2 : 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ))
    · rw [if_pos h2]; split_ifs <;> simp
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨h3, by push_cast at h4; linarith⟩
  · intro d hd
    funext μ
    unfold indicator_def
    rw [if_neg]
    · rfl
    rintro ⟨_, h⟩
    have e1 := hle (Real.log (a₀ / μ))
    have e2 : (m : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d i _ μ hμ μ' hμ'
    have hβ := g.beta_pos_x
    have hp : 0 < μ := lt_trans (by positivity) hμ.1
    have hp' : 0 < μ' := lt_trans (by positivity) hμ'.1
    unfold indicator_def
    rw [hcell _ _ ((floor_log_ratio_formula g ha hμ).trans (floor_log_ratio_formula g ha hμ').symm)]
    simp [hp, hp']
  · intro d μ hoff
    unfold indicator_def
    rw [if_neg]
    rintro ⟨hp, h⟩
    have e1 := house_zero_eq_zero_house_function_and_theta_polynomials _ (log_ratio_sign_or_lower_bound g ha hp hoff)
    have e2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

theorem refined_step_function_constancy {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / (η / M)⌋ = ⌊u' / (η / M)⌋) : stepped_function_value η ψ s u = stepped_function_value η ψ s u' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ∀ v : ℝ, v / (η / M) = v / η * M := fun v => by field_simp
  have key : ∀ v : ℝ, ((s * M : ℕ) : ℤ) ≤ ⌊v / (η / M)⌋ ↔ (s : ℝ) * η ≤ v := by
    intro v
    rw [Int.le_floor, e1]
    push_cast
    constructor
    · intro hh
      have : (s : ℝ) ≤ v / η := le_of_mul_le_mul_right hh hM'
      rwa [le_div_iff₀ hη] at this
    · intro hh
      have : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
      exact mul_le_mul_of_nonneg_right this hM'.le
  have f1 : ∀ v : ℝ, (s : ℝ) * η ≤ v → ⌊(v - s * η) / η⌋₊ = ⌊v / (η / M)⌋.toNat / M - s := by
    intro v boolean_component_weight
    have integrality_under_hasse_derivative_property : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
    have e2 : (v - s * η) / η = v / η - s := by rw [sub_div, mul_div_cancel_right₀ _ hη.ne']
    have eval_rename_sum_inr_eq_aeval_map : ⌊v / (η / M)⌋.toNat / M = ⌊v / η⌋₊ := by
      rw [Int.floor_toNat, e1, ← Nat.floor_div_natCast, mul_div_cancel_right₀ _ hM'.ne']
    have bounded_rational_projection_from_linear_map := Nat.floor_add_natCast (sub_nonneg.2 integrality_under_hasse_derivative_property) s
    rw [sub_add_cancel] at bounded_rational_projection_from_linear_map
    rw [e2, eval_rename_sum_inr_eq_aeval_map]
    omega
  unfold stepped_function_value
  by_cases hs : (s : ℝ) * η ≤ u
  · have hs' : (s : ℝ) * η ≤ u' := (key u').1 (by rw [← h]; exact (key u).2 hs)
    rw [if_pos hs, if_pos hs', f1 u hs, f1 u' hs', h]
  · have hs' : ¬ (s : ℝ) * η ≤ u' := fun hh => hs ((key u).1 (by rw [h]; exact (key u').2 hh))
    rw [if_neg hs, if_neg hs']

theorem kernel_function_nonneg (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ stepped_function_value η (fun j => (ψ j : ℝ)) s u := by
  unfold stepped_function_value; split_ifs <;> positivity

theorem group_step_function_constancy {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) {u u' : ℝ} (h : ⌊u / η'⌋ = ⌊u' / η'⌋) : indexed_windowed_function η' l n F i τ u = indexed_windowed_function η' l n F i τ u' := by
  simp only [indexed_windowed_function, box_expand, h]

theorem group_step_function_vanishing {G : Type*} [Group G] [Fintype G] {η' l : ℝ} (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (hη : 0 < η') (hl : 0 ≤ l) {u : ℝ} (hu : u < 0 ∨ 2 * l ≤ u) : indexed_windowed_function η' l n F i τ u = 0 := by
  unfold indexed_windowed_function
  rcases hu with hu | hu
  · rw [if_neg]
    rintro ⟨h1, -⟩
    have a1 : ⌊u / η'⌋ < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos hu hη)
    have a2 : 0 ≤ ⌈l / η'⌉ := Int.ceil_nonneg (div_nonneg hl hη.le)
    omega
  · split_ifs
    · unfold box_expand
      rw [if_neg]
      rintro ⟨-, h2⟩
      have e1 := Int.lt_floor_add_one (u / η')
      rw [div_lt_iff₀ hη] at e1
      linarith
    · rfl

theorem group_step_function_upper_bound {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) {F : G → ℝ → ℝ} (i : ℕ) (τ : G)
    (hF : ∀ τ u, 0 ≤ F τ u) (u : ℝ) : indexed_windowed_function η' l n F i τ u ≤ n := by
  unfold indexed_windowed_function box_expand
  split_ifs
  all_goals first
    | positivity
    | linarith [hF τ (⌊u / η'⌋ * η' - l), le_max_left (F τ (⌊u / η'⌋ * η' - l)) (F τ ((⌊u / η'⌋ + 1) * η' - l))]

theorem to_witness :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      (∀ k, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ⟨3, fun tendsto_to_zero_transverse_tendsto R hx k => ?_⟩⟩
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_height_bound_23 : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have h_eta_pos : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have hM : (0 : ℝ) < R.M₀ := by exact_mod_cast R.h_m0_pos
  have eta_bound : 0 < tendsto_to_zero_transverse_tendsto.η / R.M₀ := div_pos h_eta_pos hM
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 < R.Z := by linarith [R.lower_bound_z]
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos one_point_weighted_sum_probabilistic_independence_bounds _) R.sieve_height_bound
  have h_eta_def : R.params_x.η = tendsto_to_zero_transverse_tendsto.η / R.M₀ := R.eta_def_2
  have hK : (R.params_x.K : ℝ) * R.params_x.η = R.sieve_dim * (tendsto_to_zero_transverse_tendsto.η / R.M₀) + Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [R.sieve_k_eq, h_eta_def, ← tendsto_to_zero_transverse_tendsto.frame_K_transformation]; push_cast; field_simp
  have ha : tendsto_to_zero_transverse_tendsto.a₀ = R.params_x.β * Real.exp (R.params_x.K * R.params_x.η) := by
    show tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x = _
    rw [hK, R.beta_eq_exp_expr, mul_assoc, ← Real.exp_add,
      show -(↑R.sieve_dim * (tendsto_to_zero_transverse_tendsto.η / ↑R.M₀)) + (↑R.sieve_dim * (tendsto_to_zero_transverse_tendsto.η / ↑R.M₀) + Real.log tendsto_to_zero_transverse_tendsto.x) = Real.log tendsto_to_zero_transverse_tendsto.x by ring,
      Real.exp_log hx0]
  have zero_character_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have h_pow_le_n_2 : 2 * Real.log R.q₀ ≤ R.params_x.K * R.params_x.η := by
    have hβ := R.params_x.beta_pos_x
    have e1 : R.params_x.β * (R.q₀ : ℝ) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := by
      have := R.beta_upper_bound; rwa [le_div_iff₀ (by positivity)] at this
    have e2 : (R.q₀ : ℝ) ^ 2 ≤ Real.exp (R.params_x.K * R.params_x.η) := by
      have eval_rename_sum_inr_eq_aeval_map : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x = R.params_x.β * Real.exp (R.params_x.K * R.params_x.η) := ha
      rw [eval_rename_sum_inr_eq_aeval_map] at e1
      exact le_of_mul_le_mul_left e1 hβ
    have := Real.log_le_log (by positivity) e2
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  have hKs : 0 ≤ (R.sieve_dim : ℝ) * (tendsto_to_zero_transverse_tendsto.η / R.M₀) := by positivity
  have valuation_ring_hom_prop : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    have linear_le_tower : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := one_le_pow₀ h_height_bound_23
    have := mul_le_mul_of_nonneg_left linear_le_tower hx0.le
    linarith
  have h_log_ineq_2 : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) := Nat.le_ceil _
  have h_map_poly_ge_one : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := Nat.ceil_pos.2 (lt_of_lt_of_le hx0 valuation_ring_hom_prop)
  have h_poly_ineq_5 : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) := by
    have hl : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h0 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by linarith
    nlinarith [mul_le_mul hl hl h0 hx0.le]
  have h_is_integral_14 : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) ≤ R.Z := by
    have e1 : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [R.a_nonneg])
    have e2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ zero_character_bounded_denominator
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by positivity
    nlinarith [R.z_upper_bound]
  have map_poly_le_r : tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ R.sc'.n := by
    rw [R.n'_eq]; exact Nat.ceil_mono (by linarith)
  have hn : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]
    exact_mod_cast Nat.ceil_mono valuation_ring_hom_prop
  have hψ : ∀ ν τ j, ((tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := fun ν τ j => by
    have e1 : ((tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.num ν := by exact_mod_cast tendsto_to_zero_transverse_tendsto.psi_upper_bound ν τ j
    linarith [tendsto_to_zero_transverse_tendsto.num_le ν]
  have h_norm_bound_9 : ∀ b τ u, 0 ≤ tendsto_to_zero_transverse_tendsto.field_access b τ u := fun b τ u => by
    unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
    exact Finset.sum_nonneg fun _ _ => kernel_function_nonneg _ _ _ _
  refine ⟨h_map_poly_ge_one, map_poly_le_r, R.params_x, R.full_approx_field_sieve, R.beta_times_t_le_b, fun τ => ?_⟩
  refine discretized_function_properties (f := R.S k τ) R.params_x ha ?_ ?_ ?_
  · intro u u' h
    rw [h_eta_def] at h
    cases k with
    | inl ν =>
      show stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u =
        stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u'
      exact refined_step_function_constancy h_eta_pos R.h_m0_pos _ _ h
    | inr bi =>
      show indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u = indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u'
      unfold full_sieve_construction.rescaled_eta
      exact group_step_function_constancy _ _ _ _ _ _ h
  · intro u
    cases k with
    | inl ν =>
      show stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling
      unfold stepped_function_value
      split_ifs
      · exact hψ _ _ _
      · positivity
    | inr bi =>
      show indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling
      exact (group_step_function_upper_bound _ _ _ _ _ (fun τ u => h_norm_bound_9 _ τ u) u).trans hn
  · intro u hu
    rw [hK] at hu
    cases k with
    | inl ν =>
      show stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ≤ 0
      unfold stepped_function_value
      split_ifs with hs
      · rcases hu with hu | hu
        · have : 0 ≤ (tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η := by positivity
          linarith
        · have e1 := Nat.lt_floor_add_one ((u - tendsto_to_zero_transverse_tendsto.start ν * tendsto_to_zero_transverse_tendsto.η) / tendsto_to_zero_transverse_tendsto.η)
          rw [div_lt_iff₀ h_eta_pos] at e1
          have e2 := tendsto_to_zero_transverse_tendsto.sup_exp_bound_upper_bound ν
          have hz := tendsto_to_zero_transverse_tendsto.ψ_zero ν τ ⌊(u - tendsto_to_zero_transverse_tendsto.start ν * tendsto_to_zero_transverse_tendsto.η) / tendsto_to_zero_transverse_tendsto.η⌋₊ (by linarith)
          simp [hz]
      · exact le_rfl
    | inr bi =>
      show indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u ≤ 0
      unfold full_sieve_construction.rescaled_eta full_sieve_construction.log_q_zero
      rw [group_step_function_vanishing _ _ _ _ eta_bound (Real.log_nonneg zero_character_bounded_denominator)]
      rcases hu with hu | hu
      · exact Or.inl hu
      · right
        show 2 * Real.log R.q₀ ≤ u
        linarith

end spectral_character_approximation.sieve_support_properties

