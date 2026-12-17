module

public import Proofs.component_vector_construction
public import Proofs.exponential_interval_sieve_2
public import Proofs.sieve_polynomial_bounds
public import Proofs.lipschitz_reduction_sieve

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2.log_bound_and_embedding_existence

theorem log_x_bounded_by_x_squared (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₂ : ℝ, 4 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x → (x + 2) * (C * Real.log x) ≤ x ^ 2 := by
  refine ⟨max 4 ((4 * C) ^ 2), le_max_left _ _, fun x hx => ?_⟩
  have h_x_le_shift : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have nonvanishing_log_representation : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt hx0] at h1
    linarith
  have hsC : 4 * C ≤ Real.sqrt x := by
    calc 4 * C = Real.sqrt ((4 * C) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
  calc (x + 2) * (C * Real.log x) ≤ (2 * x) * (C * (2 * Real.sqrt x)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left nonvanishing_log_representation hC)
          (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)
    _ = 4 * C * Real.sqrt x * x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsC hs0) hx0
    _ = x ^ 2 := by rw [hss]; ring

theorem galois_field_nonempty_embedding (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (bi : Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index) (τ : L ≃ₐ[ℚ] L),
      Nonempty (haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2; tendsto_to_zero_transverse_tendsto.w.approximation_structure_field_sieve_construction R.sc'.ω τ tendsto_to_zero_transverse_tendsto.q tendsto_to_zero_transverse_tendsto.sc.n (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)) τ)
        (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH)) (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79))) (tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12)))) R.sc'.τ
        (tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12))))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := rational_approximation_existence_2.exponential_interval_and_sieve_properties.existence_of_bounded_element_exponential_interval_and_sieve_properties (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, h_log_bound_117, hx₂⟩ := log_x_bounded_by_x_squared (max B 0) (le_max_right _ _)
  refine ⟨max x₁ x₂, fun tendsto_to_zero_transverse_tendsto R hx bi τ => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  obtain ⟨g, h_g_exists, h_analytic_membership, h_le_add, hgexp, h_analytic_closure_2⟩ := hx₁ tendsto_to_zero_transverse_tendsto R ((le_max_left _ _).trans hx) bi
  have ha₀ : tendsto_to_zero_transverse_tendsto.a₀ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := rfl
  rw [ha₀] at h_g_exists h_analytic_membership
  have hxx : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := (le_max_right _ _).trans hx
  have h_x_le_shift : 4 ≤ tendsto_to_zero_transverse_tendsto.x := h_log_bound_117.trans hxx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have hS := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = tendsto_to_zero_transverse_tendsto.x ^ (a + 12) := ⟨_, rfl⟩
  have h_prod_ne_zero : tendsto_to_zero_transverse_tendsto.x ≤ T := by
    rw [hT]
    calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx12 : tendsto_to_zero_transverse_tendsto.x ^ (12 : ℕ) ≤ T := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have analytic_approx : 1 ≤ T := hx1.trans h_prod_ne_zero
  have h_sc_lower_bound : 100 ≤ T := by
    have : (100 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (12 : ℕ) :=
      calc (100 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ tendsto_to_zero_transverse_tendsto.x ^ 12 := pow_le_pow_left₀ (by norm_num) h_x_le_shift 12
    linarith
  have h_d2_x_zero : 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ T := by
    have h : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 10 :=
      calc (2 : ℝ) ≤ 4 ^ 10 := by norm_num
        _ ≤ tendsto_to_zero_transverse_tendsto.x ^ 10 := pow_le_pow_left₀ (by norm_num) h_x_le_shift 10
    have : 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ (12 : ℕ) :=
      calc 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 10 * tendsto_to_zero_transverse_tendsto.x ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = tendsto_to_zero_transverse_tendsto.x ^ 12 := by ring
    linarith
  have t_pow_le_truncation : ∀ k : ℕ, tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (k : ℝ)) = T ^ k := fun k => by
    rw [hT, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have h_t_le_sq : tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12))) = (T ^ 20)⁻¹ := by
    have e : (-(20 * (a + 12)) : ℝ) = -((a + 12) * ((20 : ℕ) : ℝ)) := by push_cast; ring
    rw [e, Real.rpow_neg hx0.le, t_pow_le_truncation]
  have q_pos_4 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have h_q0_ge_one : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have indep_on_z : T ^ cH * tendsto_to_zero_transverse_tendsto.x ^ (10 * (a + 8)) ≤ R.q₀ := by
    rw [← t_pow_le_truncation cH, ← Real.rpow_add hx0]
    exact R.analytic_closure_bound
  have h_x_le_pow8 : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ (10 * (a + 8)) := Real.one_le_rpow hx1 (by linarith)
  have h_one_le_pow_19 : 1 ≤ T ^ cH := one_le_pow₀ analytic_approx
  have h_witness_7 : T ^ cH ≤ R.q₀ := le_trans (le_mul_of_one_le_right (le_trans zero_le_one h_one_le_pow_19) h_x_le_pow8) indep_on_z
  have h_t_upper_bound : T ≤ T ^ cH := le_self_pow₀ analytic_approx (Nat.one_le_iff_ne_zero.mp R.c_h_lower_bound)
  have hxq : tendsto_to_zero_transverse_tendsto.x ≤ R.q₀ := h_prod_ne_zero.trans (h_t_upper_bound.trans h_witness_7)
  have h_card_bound_37 : T ≤ tendsto_to_zero_transverse_tendsto.sc.T := by
    have hp : T ^ (cH + 1) ≤ tendsto_to_zero_transverse_tendsto.sc.T := by rw [hT]; exact R.power_bound_16
    exact (le_self_pow₀ analytic_approx (Nat.succ_ne_zero cH)).trans hp
  have sieve_cond := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have hc : cH ≤ c := R.ch_le_c
  have norm_le_one_2 : 1 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ (by linarith)) hS.t_pow_le_h
  have jac_det_field : 1 ≤ R.Z := by linarith [R.lower_bound_z]
  have h_is_hermitian : R.Z ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (le_self_pow₀ jac_det_field (by omega)) R.sieve_height_bound
  have hcard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_quadratic_eq : (R.q₀ : ℝ) ^ 10 ≤ R.Z :=
    calc (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := pow_le_pow_right₀ h_q0_ge_one (by omega)
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
      _ ≤ R.Z := R.z_upper_bound
  have h_bound_122 : T ^ cH ≤ g.β := by
    refine le_trans ?_ h_g_exists
    rw [le_div_iff₀ (by positivity)]
    calc T ^ cH * (R.q₀ : ℝ) ^ 3 ≤ R.q₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h_witness_7 (by positivity)
      _ = (R.q₀ : ℝ) ^ 4 := by ring
      _ ≤ (R.q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_q0_ge_one (by norm_num)
      _ ≤ R.Z := h_quadratic_eq
      _ ≤ tendsto_to_zero_transverse_tendsto.h := h_is_hermitian
      _ ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := le_mul_of_one_le_right (by linarith) hx1
  have quot_bound : g.β ≤ tendsto_to_zero_transverse_tendsto.h := h_analytic_membership.trans (by
    rw [div_le_iff₀ q_pos_4]
    exact mul_le_mul_of_nonneg_left hxq (by linarith))
  have beta_in_t : g.β * T ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := mul_le_mul quot_bound h_card_bound_37 (by linarith) (by linarith)
  have house_pow_le_pow_house : (g.β * T) ^ cH ≤ (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T) ^ c :=
    (pow_le_pow_left₀ (mul_nonneg g.beta_pos_x.le (by linarith)) beta_in_t cH).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 (by linarith)) hc)
  have h_power_le_closure : T ^ cH ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c :=
    (pow_le_pow_left₀ (by linarith) h_card_bound_37 cH).trans (pow_le_pow_right₀ (by linarith) hc)
  have hinv : (tendsto_to_zero_transverse_tendsto.sc.T ^ c)⁻¹ ≤ (T ^ cH)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one h_one_le_pow_19) h_power_le_closure
  have supported_by_k_3 : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 ≤ T := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith [hS.bound_le_S]
  have hY := additive_combinatorics_sieve.field_bound_chains.lo_le_Y_and_seven_le_Y tendsto_to_zero_transverse_tendsto.sc
  have hn : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) < tendsto_to_zero_transverse_tendsto.x + 1 := by rw [hS.n_eq]; exact Nat.ceil_lt_add_one hx0.le
  have h_log_pos_3 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.sc.Y := Real.log_nonneg (by linarith [hY.2])
  have log_nonneg_21 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have h_le_log : Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ max B 0 * Real.log tendsto_to_zero_transverse_tendsto.x :=
    hS.log_y_bound_4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) log_nonneg_21)
  have hn1 : ((tendsto_to_zero_transverse_tendsto.sc.n : ℝ) + 1) * Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 :=
    (mul_le_mul (by linarith) h_le_log h_log_pos_3 (by linarith)).trans (hx₂ _ hxx)
  have log_height_bound_9 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ T := by
    have e : ((tendsto_to_zero_transverse_tendsto.sc.n : ℝ) + 1) * Real.log tendsto_to_zero_transverse_tendsto.sc.Y = tendsto_to_zero_transverse_tendsto.sc.n * Real.log tendsto_to_zero_transverse_tendsto.sc.Y + Real.log tendsto_to_zero_transverse_tendsto.sc.Y := by ring
    nlinarith [sq_nonneg tendsto_to_zero_transverse_tendsto.x]
  have zero_character_bounded_denominator : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne tendsto_to_zero_transverse_tendsto.q)
  have h_strict_witness : tendsto_to_zero_transverse_tendsto.sc.Y ^ (tendsto_to_zero_transverse_tendsto.sc.n + 1) ≤ tendsto_to_zero_transverse_tendsto.q := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith [hY.2]) _) zero_character_bounded_denominator, Real.log_pow]
    push_cast
    linarith [tendsto_to_zero_transverse_tendsto.x_sq_log_bound]
  have house_pow_le_y : (g.β * T) ^ cH ≤ tendsto_to_zero_transverse_tendsto.sc.Y := (house_pow_le_pow_house.trans hS.lower_endpoint_bound).trans hY.1
  have frobenius_power_eq : tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.sc.n * (g.β * T) ^ cH ≤ tendsto_to_zero_transverse_tendsto.q :=
    calc tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.sc.n * (g.β * T) ^ cH ≤ tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.Y :=
          mul_le_mul_of_nonneg_left house_pow_le_y (pow_nonneg (by linarith [hY.2]) _)
      _ = tendsto_to_zero_transverse_tendsto.sc.Y ^ (tendsto_to_zero_transverse_tendsto.sc.n + 1) := (pow_succ _ _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.q := h_strict_witness
  have h_norm_bound_52 : (tendsto_to_zero_transverse_tendsto.q : ℝ) ≤ Real.exp T :=
    calc (tendsto_to_zero_transverse_tendsto.q : ℝ) = Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := (Real.exp_log zero_character_bounded_denominator).symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 (tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds.trans h_d2_x_zero)
  let sc₁ := tendsto_to_zero_transverse_tendsto.sc.flat_set_T T log_height_bound_9 h_sc_lower_bound h_card_bound_37
  have hW : tendsto_to_zero_transverse_tendsto.w.scaled_approximation_condition_field_sieve_construction cH sc₁ g sc₁.T := by
    refine ⟨⟨?_, hgexp.trans (show (2 : ℝ) ≤ T by linarith), h_bound_122, house_pow_le_pow_house.trans hS.lower_endpoint_bound, house_pow_le_pow_house.trans hS.scale_bound, hS.lo_is_nat_floor,
      fun P hP => ⟨(hS.thin P hP).1, (hS.thin P hP).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (Nat.cast_nonneg _))⟩, hS.Y_sandwich_bound⟩,
      additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono tendsto_to_zero_transverse_tendsto.w hinv hS.field_sieve_condition, supported_by_k_3⟩
    show (g.K : ℝ) ≤ T
    rw [hT]
    exact h_le_add
  obtain ⟨ζ⟩ := R.exists_good_approximation τ sc₁ g hW (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi)) τ) tendsto_to_zero_transverse_tendsto.q (h_analytic_closure_2 τ).1 (h_analytic_closure_2 τ).2.1 (h_analytic_closure_2 τ).2.2
    frobenius_power_eq h_norm_bound_52
  have valuation_bound_9 : 100 ≤ R.sc'.T := R.sc'.sc_T_lower_bound
  have h_prod_measure : 0 < R.sc'.T := by linarith
  have h_case : 1 ≤ scalar_multiple_of_set_sequence := by
    rcases Nat.eq_zero_or_pos scalar_multiple_of_set_sequence with h0 | h0
    · have h1 : R.Z ^ scalar_multiple_of_set_sequence = 1 := by
        rw [show R.Z ^ scalar_multiple_of_set_sequence = R.Z ^ 0 from congrArg (R.Z ^ ·) h0, pow_zero]
      linarith [R.t_eq_z_pow]
    · exact h0
  have h_power_bound_23 : R.Z ≤ R.sc'.T := by
    rw [R.t_eq_z_pow]
    exact le_self_pow₀ jac_det_field (by omega)
  have coroot_commutes_with_other_e : R.sc'.e ≤ (R.sc'.T ^ 4)⁻¹ := by
    rw [R.e'_eq]
    exact inv_anti₀ (pow_pos h_prod_measure 4) (pow_le_pow_right₀ (by linarith) R.nat_matrix_to_real_2)
  have hτ' : R.sc'.τ ≤ (R.sc'.T ^ 20)⁻¹ := by
    have kernel_nonzero_2 : R.sc'.T ≠ 0 := h_prod_measure.ne'
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.tau_le_bound_2
      _ ≤ ((R.sc'.T ^ 4)⁻¹ / R.sc'.T) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg R.sc'.chain_edge_lengths_positive.le h_prod_measure.le) (div_le_div_of_nonneg_right coroot_commutes_with_other_e h_prod_measure.le) 4
      _ = (R.sc'.T ^ 20)⁻¹ := by field_simp
  have t_plus_s1_ne : T ^ 10 ≤ R.sc'.T :=
    (pow_le_pow_left₀ (by linarith) (h_t_upper_bound.trans h_witness_7) 10).trans (h_quadratic_eq.trans h_power_bound_23)
  have h_det_norm_lower_bound : T ^ (4 * 20 + 4) ≤ R.sc'.T ^ 20 :=
    calc T ^ (4 * 20 + 4) ≤ T ^ (10 * 20) := pow_le_pow_right₀ analytic_approx (by norm_num)
      _ = (T ^ 10) ^ 20 := pow_mul _ _ _
      _ ≤ R.sc'.T ^ 20 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) t_plus_s1_ne 20
  have hτ : R.sc'.τ ≤ (T ^ (4 * 20 + 4))⁻¹ :=
    hτ'.trans (inv_anti₀ (pow_pos (by linarith) _) h_det_norm_lower_bound)
  have hxe : tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) * tendsto_to_zero_transverse_tendsto.x ^ (10 * (a + 8)) = tendsto_to_zero_transverse_tendsto.x := by
    rw [← Real.rpow_add hx0, show -(10 * a + 79) + 10 * (a + 8) = (1 : ℝ) by ring, Real.rpow_one]
  have hB : g.β * T ^ cH ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) :=
    calc g.β * T ^ cH ≤ (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / R.q₀) * T ^ cH :=
          mul_le_mul_of_nonneg_right h_analytic_membership (pow_nonneg (by linarith) _)
      _ ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ q_pos_4]
          calc tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * T ^ cH
              = tendsto_to_zero_transverse_tendsto.h * (tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) * (T ^ cH * tendsto_to_zero_transverse_tendsto.x ^ (10 * (a + 8)))) := by
                rw [show tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) * (T ^ cH * tendsto_to_zero_transverse_tendsto.x ^ (10 * (a + 8))) =
                  T ^ cH * (tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) * tendsto_to_zero_transverse_tendsto.x ^ (10 * (a + 8))) by ring, hxe]
                ring
            _ ≤ tendsto_to_zero_transverse_tendsto.h * (tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) * R.q₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left indep_on_z (Real.rpow_nonneg hx0.le _)) (by linarith)
            _ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) * R.q₀ := by ring
  rw [R.omega_eq_2]
  obtain ⟨ζ', -⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono tendsto_to_zero_transverse_tendsto.w ζ (t_pow_le_truncation cH).ge hB h_t_le_sq.ge hτ h_t_le_sq.ge
  exact ⟨ζ'⟩

end rational_approximation_existence_2.log_bound_and_embedding_existence

end spectral_character_approximation
