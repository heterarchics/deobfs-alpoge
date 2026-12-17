module

public import Proofs.siegel_lemma_conditions
public import Proofs.grid_weighted_sums
public import Proofs.unbounded_heights_exist
public import Proofs.galois_field_nonempty
public import Proofs.galois_valuation_combining
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.logarithmic_power_inequalities
public import Proofs.galois_solution_existence

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_existence_bound_main_existence_growth_bound (w₀ : main_construction_data_additive_combinatorics_sieve L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (h : ℝ),
      w.tomasking_structure = w₀.tomasking_structure ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → galois_siegel_lemma_conditions w c B x sc h') ∧
      ∀ g : Parameters, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.scaled_approximation_condition_field_sieve_construction c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  exact main_existence_growth_bound.main_existence_bound_main_existence_growth_bound L w₀ c c' hc

theorem monotone_condition_decreases_exponent {w : main_construction_data_additive_combinatorics_sieve L} {c c' : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hc : c' ≤ c)
    (hx : 1 ≤ x) (hs : galois_siegel_lemma_conditions w c B x sc h) : galois_siegel_lemma_conditions w c' B x sc h := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have house_pow_le_pow_house : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) house_pow_le_pow_house
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hs.t_pow_le_h
  have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have hp2 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_t hc
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  refine ⟨⟨(pow_le_pow_right₀ hx hc).trans hs.sc_T_lower_bound, hs.n_eq, hs.linear_log_cubic_bound.trans hinv, hs.h_inv_le_tau, hs.t_bound,
    house_pow_le_pow_house.trans hs.t_pow_le_h, hp2.trans hs.lower_endpoint_bound, hp2.trans hs.scale_bound, hs.lo_is_nat_floor, ?_, hs.Y_sandwich_bound, hs.log_y_bound_4, hp2.trans hs.threshold_bound_5,
    (pow_le_pow_right₀ wronskian_valuation_bounds_2 hc).trans hs.sieve_bound_2⟩, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w hinv hs.field_sieve_condition, hs.bound_le_S⟩
  intro P hP
  exact ⟨(hs.thin P hP).1,
    (hs.thin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem existence_of_witness_with_bounds (hH : uniform_nonempty_property L) (c₁ : ℕ) : ∃ c' : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters),
    (sc.T ^ c₁)⁻¹ ≤ sc.e → w.scaled_approximation_condition_field_sieve_construction c' sc g sc.T → (g.β * sc.T) ^ c' ≤ sc.G →
    sc.τ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal) (q : ℕ) [NeZero q],
      (∀ τ, decreasing_truncated_sequence_prop sc.n (a τ)) → (∀ τ, g.consistent_weighting (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q → 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.valuation_lifting sc q a) := by
  obtain ⟨cH, h_continuous_on⟩ := hH c₁
  refine ⟨cH + 40, ?_⟩
  intro w sc g h_ramification_tower hW hG hτ term_dkpmwk a q _ ha h_main_implication_2 hle height_product_bound_height_invariance_and_dependence apply_extension hq
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  obtain ⟨⟨hK, k_eta_bound_2, h_beta_bound_12, hlo, hΛ, -, -, -⟩, h_height_bound_lin, supported_by_k_3⟩ := id hW
  have one_le_exp_beta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_beta_bound_12
  have beta_in_t : 1 < g.β * sc.T := by nlinarith
  have h_product_pos : 0 < g.β * sc.T := by linarith
  have power_membership : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
  have prime_ideal : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ analytic_approx (by omega)
  have pow_le_pow_scaled : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta.le) _
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_q : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_inverse_eq : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_le_q moller_column_decomposition) hq
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp zero_character_bounded_denominator).1 h_log_inverse_eq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.scaled_component_has P hP).2
  have hW' : w.scaled_approximation_condition_field_sieve_construction cH sc g sc.T := main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w hW analytic_approx (by omega)
  have valuation_bound_5 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left power_membership (pow_nonneg hY _)).trans height_product_bound_height_invariance_and_dependence
  have hR : sc.T ^ cH ≤ sc.G := prime_ideal.trans (pow_le_pow_scaled.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ one_le_exp_beta.le (by omega)) prime_ideal (by positivity) (by positivity)
  have h_witness_8 : w.tendsto_to_zero_transverse_tendsto sc.ω := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid w h_height_bound_lin
  have hsupp : ∀ approximation_step_frobenius_approximation_convergence m μ, a approximation_step_frobenius_approximation_convergence m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro approximation_step_frobenius_approximation_convergence m μ hμ
    obtain ⟨i, hi, h_is_integral_8⟩ : ∃ i < g.K, μ ∈ g.pairing_map i := by
      by_contra kernel_nonzero_2
      push Not at kernel_nonzero_2
      exact hμ ((h_main_implication_2 approximation_step_frobenius_approximation_convergence).2 m μ kernel_nonzero_2)
    obtain ⟨h_mu_property, mu_existence⟩ := h_is_integral_8
    have hη := g.h_eta_pos_4
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := mu_existence
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans k_eta_bound_2
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ beta_in_t (by omega)
      _ ≤ sc.lo := hlo
  have rescaled_eta : ∀ approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L, Nonempty (w.field_sieve_data sc approximation_step_frobenius_approximation_convergence q (a approximation_step_frobenius_approximation_convergence)) := by
    intro approximation_step_frobenius_approximation_convergence
    obtain ⟨J⟩ := h_continuous_on w approximation_step_frobenius_approximation_convergence sc g hW' (a approximation_step_frobenius_approximation_convergence) q (ha approximation_step_frobenius_approximation_convergence) (h_main_implication_2 approximation_step_frobenius_approximation_convergence) (hle approximation_step_frobenius_approximation_convergence) valuation_bound_5 hq'
    obtain ⟨J', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J hR hB h_ramification_tower hτ h_ramification_tower
    exact ⟨⟨J', h_witness_8, ha approximation_step_frobenius_approximation_convergence, hle approximation_step_frobenius_approximation_convergence, hsupp approximation_step_frobenius_approximation_convergence, apply_extension, hq⟩⟩
  exact ⟨fun approximation_step_frobenius_approximation_convergence => Classical.choice (rescaled_eta approximation_step_frobenius_approximation_convergence)⟩

theorem constructed_function_satisfies_properties (g : Parameters) {m : ℕ} (f : ℤ → ℕ) (hfm : ∀ i, f i ≤ m)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i < g.K) :
    decreasing_truncated_sequence_prop m (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved f) g.β g.η) ∧ g.consistent_weighting (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved f) g.β g.η) ∧
      ∀ j μ, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved f) g.β g.η j μ ≤ 1 := by
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have h_forall_mu : ∀ (μ : ℝ), 0 < μ → ∀ i : ℕ,
      μ ∈ g.pairing_map i ↔ ⌈Real.log (μ / g.β) / g.η⌉ = (i : ℤ) + 1 := by
    intro μ hμ i
    have hq : 0 < μ / g.β := div_pos hμ hβ
    rw [Int.ceil_eq_iff, Parameters.pairing_map, Set.mem_Ioc]
    push_cast
    rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη]
    have e1 : g.β * Real.exp (i * g.η) < μ ↔ (i : ℝ) * g.η < Real.log (μ / g.β) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hβ, mul_comm (Real.exp _) g.β]
    have e2 : μ ≤ g.β * Real.exp ((i + 1) * g.η) ↔ Real.log (μ / g.β) ≤ ((i : ℝ) + 1) * g.η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hβ, mul_comm (Real.exp _) g.β]
    rw [e1, e2]
  have h_indicator_pos : ∀ i : ℕ, ∀ μ ∈ g.pairing_map i, 0 < μ := fun i μ hμ =>
    lt_trans (mul_pos hβ (Real.exp_pos _)) hμ.1
  have h_scaled_indicator_prop : ∀ j (i : ℕ), ∀ μ ∈ g.pairing_map i,
      grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved f) g.β g.η j μ = if j < f i then 1 else 0 := by
    intro j i μ hμ
    have h0 := h_indicator_pos i μ hμ
    have hc := (h_forall_mu μ h0 i).1 hμ
    simp only [grid_function_type.iterative_join, grid_function_type.exists_J_prime_halved, if_pos h0, hc, add_sub_cancel_right]
  have join_vanishes : ∀ j μ, (∀ i < g.K, μ ∉ g.pairing_map i) → grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved f) g.β g.η j μ = 0 := by
    intro j μ hμ
    unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
    split_ifs with h0 hj
    · exfalso
      set k : ℤ := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      have rational_in_zmultiples_implies_zero : f k ≠ 0 := by omega
      obtain ⟨transition_matrix_existence, h_log_le_sub_one_2⟩ := hf k rational_in_zmultiples_implies_zero
      have main_result_q_submodule_and_formal_series : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg transition_matrix_existence
      refine hμ k.toNat (by omega) ((h_forall_mu μ h0 k.toNat).2 ?_)
      rw [main_result_q_submodule_and_formal_series, hk]
      ring
    · rfl
    · rfl
  refine ⟨⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_,
    fun j μ hμ => join_vanishes j μ hμ⟩, fun j μ => ?_⟩
  · unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (fun k : ℤ => if j < f (k - 1) then (1 : NNReal) else 0)).comp
      (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))
  · unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
    split_ifs <;> simp
  · unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zero_le _ | omega
  · funext μ
    unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
    split_ifs with h0 hj
    · have := hfm (⌈Real.log (μ / g.β) / g.η⌉ - 1)
      omega
    · rfl
    · rfl
  · rw [h_scaled_indicator_prop j i μ hμ, h_scaled_indicator_prop j i μ' hμ']
  · unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
    split_ifs <;> simp

