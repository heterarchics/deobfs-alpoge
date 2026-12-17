module
public import Proofs.field_sieve_main_hypothesis
public import Proofs.galois_field_approximation_2
public import Proofs.measurable_density_bounds
public import Proofs.projection_module_properties
public import Proofs.sieve_bound_monotonicity
public import Proofs.transfinite_sieve_estimate
public import Proofs.additive_combinatorics_sieve_3

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.CoefficientData

set_option maxHeartbeats 800000 in
open additive_combinatorics_sieve.sieve_sum_log_bounds in
theorem galois_field_diophantine_approximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : main_prop_existence L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (g : Parameters) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q →
      w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := main_mixture_construction L hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd r h_intro_var_46 hr h_growth_conditions_2
  have quadratic_fourier_bound := h_intro_var_46.1
  have hreg := h_intro_var_46.main_hypothesis_implies_ultrafilter_growth
  have h_upper_tail_sup_2 := quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth
  have h_height_bound_10 : (100 : ℝ) ≤ S := h_upper_tail_sup_2.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_one_le_pow_19 : (10 : ℝ) ^ 6 ≤ m := quadratic_fourier_bound.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
  have hm0 : (0 : ℝ) < m := by linarith
  have h_mem_filter_5 : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans quadratic_fourier_bound.s_lower_bound_2
  have m_le_s : (m : ℝ) ≤ S := by simpa using h_mem_filter_5 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := quadratic_fourier_bound.ell_lower_bound_2
  have h_log_decomposition : Real.log m ≤ ℓ := (Real.log_le_log hm0 m_le_s).trans quadratic_fourier_bound.log_s_le_l
  have h_n0_lower : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_30 : (200 * ℓ) ^ (c + 50) ≤ m := quadratic_fourier_bound.power_bound_3
  have h_p_adic_exp : ℓ ≤ m := by
    have : 200 * ℓ ≤ (200 * ℓ) ^ (c + 50) := by
      simpa using pow_le_pow_right₀ h_n0_lower (show 1 ≤ c + 50 by omega)
    linarith
  have h_power_bound_6 : ℓ ^ (c + 3) ≤ m := by
    have h1 : ℓ ^ (c + 3) ≤ (200 * ℓ) ^ (c + 3) := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans ((pow_le_pow_right₀ h_n0_lower (by omega)).trans h_30)
  have h_power_bound_18 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ h_n0_lower (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have h_pow_bound_24 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul h_power_bound_6 h_p_adic_exp (by linarith) (by linarith)
  have h_one_le_pow_16 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have from_membership : (1 : ℝ) ≤ k := h_one_le_pow_16.trans quadratic_fourier_bound.cur_k_pow_60_le_T
  have h_k_ge_one_2 : 1 ≤ k := by exact_mod_cast from_membership
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have h_one_le_ks : (1 : ℝ) ≤ k * S := by nlinarith
  have sieve_bound_2 : g.β ≤ g.beta_times_exponential Lp := by
    unfold Parameters.beta_times_exponential Parameters.exponential_eta
    have h1 : 1 ≤ Real.exp (Lp * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le)
    have := g.beta_pos_x
    nlinarith
  have beta_exp_pos_2 : 0 < g.beta_times_exponential Lp := lt_of_lt_of_le g.beta_pos_x sieve_bound_2
  have beta_le_wd : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := quadratic_fourier_bound.h_eta_bound_5
    nlinarith
  have h_k_power_bound : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := quadratic_fourier_bound.kappa_constraint.trans beta_le_wd
  have h_one_le_pow_18 : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ h_one_le_ks
  have h_k_bound : ((k : ℝ) * S) ^ (c + 50) ≤ wd := by nlinarith
  have h_pow_le_wd : S ^ (c + 50) ≤ wd :=
    (pow_le_pow_left₀ hS0.le (by nlinarith) _).trans h_k_bound
  have h_w_c_inv_g : (1 : ℝ) ≤ wd := h_one_le_pow_16.trans h_pow_le_wd
  have h_nonneg_val_2 : (0 : ℝ) < wd := by linarith
  have h_pow_nonneg_7 : 4 * S ^ 47 ≤ wd := by
    have h1 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
    have h2 : S ^ 50 = S ^ 3 * S ^ 47 := by ring
    have h3 : (4 : ℝ) ≤ S ^ 3 := (by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_height_bound_10 3)
    have h4 : (0 : ℝ) ≤ S ^ 47 := by positivity
    nlinarith
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S := by
    have h1 : ((m : ℝ) ^ 4) ^ 2 ≤ S := by rw [← pow_mul]; exact h_mem_filter_5 8 (by omega)
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have m_ge_three : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by omega)
  have exponential_inverse_for_level_two : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have h_m_le_m_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have m_sq_le_s : (m : ℝ) ^ 2 ≤ S := h_mem_filter_5 2 (by omega)
  have h_m_pow_four_le_s : (m : ℝ) ^ 4 ≤ S := h_mem_filter_5 4 (by omega)

  have h_single_le_sum : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := quadratic_fourier_bound.infl_bound_via_A
  have hh := log_bound_on_exponent hm1 h_single_le_sum h_log_decomposition
  have monic_proof : (h : ℝ) ≤ 14 * m := by linarith
  have h_poly_coeff_nonneg : (0 : ℝ) < 2 ^ h := by positivity
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  haveI : NeZero q₁ := ⟨Nat.mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (by omega))⟩
  have h_ceil_ge_one : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by exact_mod_cast hceil
  have q1_formula : (q₁ : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by rw [hq₁]; push_cast; ring
  have ceiling_power_log_decomp : (q : ℝ) ≤ q₁ := by
    rw [q1_formula]; exact le_mul_of_one_le_right zero_character_bounded_denominator.le (one_le_pow₀ h_ceil_ge_one)
  have h_log_inverse_eq : Real.log q ≤ m * ℓ ^ 2 := h_growth_conditions_2.2
  have log_smooth : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := quadratic_fourier_bound.log_s_le_l
    push_cast at h2
    linarith
  have h_log_nonneg_36 : 0 ≤ Real.log (⌈S ^ 20⌉₊ : ℝ) := Real.log_nonneg h_ceil_ge_one
  have log_q_le_theta : Real.log q₁ ≤ 2 * m * ℓ ^ 2 := by
    rw [q1_formula, Real.log_mul zero_character_bounded_denominator.ne' (by positivity), Real.log_pow]
    have h1 : ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) := by
      push_cast
      linarith [mul_le_mul hh log_smooth h_log_nonneg_36 (by linarith : (0 : ℝ) ≤ 2 + 12 * ℓ)]
    have h2 : 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) ≤ m * ℓ ^ 2 := by
      have : (10 : ℝ) ^ 6 * ℓ ^ 2 ≤ m * ℓ ^ 2 := mul_le_mul_of_nonneg_right h_one_le_pow_19 (sq_nonneg _)
      nlinarith
    linarith
  have height_bound_9 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_p_adic_exp 2
  have h_cubic_le_quartic : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz3 : 2 * m * ℓ ^ 2 ≤ 2 * (m : ℝ) ^ 3 := by
    calc 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left height_bound_9 (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have h_witness_4 : 2 * m * ℓ ^ 2 ≤ Real.sqrt S := hz3.trans (h_cubic_le_quartic.trans hsq)
  have bound_chain : 2 * m * ℓ ^ 2 ≤ S := hz3.trans (h_cubic_le_quartic.trans h_m_pow_four_le_s)
  have one_le_l_sq : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  have one_le_m_l_sq : (1 : ℝ) ≤ m * ℓ ^ 2 := by simpa using mul_le_mul hm1 one_le_l_sq zero_le_one (by linarith)
  have coordinate_satisfies_H : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by linarith
  have h_m_le_s : m * ℓ ^ 2 ≤ S := by linarith
  have h_one_le_product : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_w_c_inv_g
  have four_a_sq_bound : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    calc 4 * S = 4 * 1 * S := by ring
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by gcongr
  have h_exp_le_x : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by linarith
  have hX1 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := by
    have h2 : (4 * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) four_a_sq_bound _
    have h3 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) :=
      pow_le_pow_right₀ h_exp_le_x (by omega)
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h_pos_x : (1 : ℝ) ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := one_le_pow₀ h_exp_le_x
  have h_pow_bound_3 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ (2 * m) * S ^ 20 ≤ q := fun P hP => by
    have h1 := h_growth_conditions_2.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have d_l_nonneg : (Fintype.card w.D : ℝ) ≤ ℓ := w.card_D_le_bound.trans h_intro_var_46.2.2
  have h_log_pos_5 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have h_log_nonneg_21 : 0 ≤ Real.log (q₁ : ℝ) := Real.log_natCast_nonneg q₁
  have cubic_bound_3 : ℓ * (m * ℓ ^ 2) ≤ (m : ℝ) ^ 4 := by
    have h1 := mul_le_mul h_p_adic_exp (mul_le_mul_of_nonneg_left height_bound_9 hm0.le) (by positivity) hm0.le
    nlinarith
  have h_pow_bound_4 : 2 * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    calc 2 * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 5 := by ring
  have h_m_pow_le_s : (m : ℝ) ^ 5 ≤ S := h_mem_filter_5 5 (by omega)
  have h_q_in_omega_set : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul d_l_nonneg h_log_inverse_eq h_log_pos_5 (by linarith)).trans (cubic_bound_3.trans h_m_pow_four_le_s)
  have h_card_log_le : (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S := by
    have h1 := mul_le_mul d_l_nonneg log_q_le_theta h_log_nonneg_21 (by linarith)
    linarith
  have h_complexity_bounds : w.parameter_size_constraints_complexity_degree_bounds ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨h_q_in_omega_set, h_pow_bound_3⟩
  have h_param_constraints_6 : w.parameter_size_constraints_complexity_degree_bounds ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨h_card_log_le, fun P hP => (h_pow_bound_3 P hP).trans ceiling_power_log_decomp⟩
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := h_pos_x.trans quadratic_fourier_bound.h_sieve_bound
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_log_y_eq : Real.log Y ≤ ℓ := by
    have h1 := (quadratic_fourier_bound.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (quadratic_fourier_bound.h_log_bound_17 P₀ hP₀)
  have volume_real_thin_eq : w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ :=
    main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) h_intro_var_46.2.1
  have k_power_bound : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_one_le_ks (by omega : c ≤ c + 50)) transition_matrix_existence.le).trans h_k_power_bound
  have h_pow_le_y_2 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ h_exp_le_x (by omega)).trans quadratic_fourier_bound.h_sieve_bound
  have hper := fun B hB => parameter_existence_bounds (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) h_one_le_pow_19 hr h_w_c_inv_g hℓ h_log_decomposition
    h_p_adic_exp h_power_bound_6 hB hsq h_m_pow_four_le_s hS1 transition_matrix_existence k_power_bound h_pow_le_y_2 quadratic_fourier_bound.h_bound_5
  have w_continuous_on : ∀ B : ℕ, (((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) =
      Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B := fun B =>
    Real.coe_toNNReal _ (log_weight_product_nonneg B)
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := sieve_sum_upper_bounds h_one_le_pow_19 hr h_nonneg_val_2 hℓ h_log_decomposition
  have hcard : ((Finset.Icc 2 (m_div_four_minus_one m)).card : ℝ) ≤ m := by
    have : (Finset.Icc 2 (m_div_four_minus_one m)).card ≤ m := by rw [Nat.card_Icc]; unfold m_div_four_minus_one; omega
    exact_mod_cast this
  have h_cost_tower_bound : 910 * ℓ * m ≤ S := by
    have h1 := mul_le_mul_of_nonneg_right h_p_adic_exp hm0.le
    have h2 := mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))
    linarith
  have h_summable_norm_2 : ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) * (iterative_update_exists_gamma B : ℝ) ≤ S := by
    simp only [w_continuous_on]; linarith
  have h_pow_nonneg_10 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg (by linarith) c
  have h_t_filter_eq : ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) *
        ((iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) =
      (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B *
        (iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) := by
    simp only [w_continuous_on]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h_iterate_sum_bound : (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B *
        (iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) ≤ 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    have coeff_complex_height_bound : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c := mul_nonneg (by positivity) h_pow_nonneg_10
    calc _ ≤ (6000 * ℓ ^ 2 * m * wd) * (2 * m * ℓ ^ 2 * ℓ ^ c) := mul_le_mul_of_nonneg_right hs1 coeff_complex_height_bound
      _ = 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by ring
  have h_ideal_gen_prop : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have s1 := mul_le_mul_of_nonneg_left h_pow_bound_24 (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd)
    have hB : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 := by
      have := mul_le_mul (show (100 : ℝ) ≤ (m : ℝ) ^ 4 by linarith) (one_le_pow₀ h_w_c_inv_g : (1 : ℝ) ≤ wd ^ 3)
        (by norm_num) (by positivity)
      linarith
    have s2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)
    have e1 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * ((m : ℝ) ^ 4 * wd * ((m : ℝ) ^ 4 * wd ^ 3)) := by ring
    have e2 : 12000 * (m : ℝ) ^ 2 * wd * (m : ℝ) ^ 2 = 12000 * ((m : ℝ) ^ 4 * wd) := by ring
    have hG := quadratic_fourier_bound.h_bound_5
    have h_log_height_nonneg_3 : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd := by positivity
    linarith
  have h_t_upper : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ (c + 50) / 2 := by
    have := mul_le_mul_of_nonneg_left h_power_bound_18 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)
    linarith
  have he₀ : ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
      ((((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (iterative_update_exists_gamma B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [w_continuous_on]
    have hsplit : ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), (Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) *
        ratio_b_plus_five B * (10 * (iterative_update_exists_gamma B : ℝ) / S) + 1 / S) = (10 / S) * ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
        Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B * (iterative_update_exists_gamma B : ℝ) +
        ((Finset.Icc 2 (m_div_four_minus_one m)).card : ℝ) * (1 / S) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have e1 : 10 / S * (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) *
        ratio_b_plus_five B * (iterative_update_exists_gamma B : ℝ)) + ((Finset.Icc 2 (m_div_four_minus_one m)).card : ℝ) * (1 / S) + 1 / S =
        (10 * (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) *
        ratio_b_plus_five B * (iterative_update_exists_gamma B : ℝ)) + ((Finset.Icc 2 (m_div_four_minus_one m)).card : ℝ) + 1) / S := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hS0.le
    have h1 := mul_le_mul_of_nonneg_right h_p_adic_exp hm0.le
    linarith
  have two_m_le_sqrt_s : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt S := by push_cast; linarith
  have compat_bounded : w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal •
          additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (sieve_weight_factor m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (iterative_update_exists_gamma B)) β (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) *
          ((iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (iterative_update_exists_gamma B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (m_div_four_minus_one m)) (fun B => sieve_weight_factor m wd r B)
      (fun B => B + 5) iterative_update_exists_gamma (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal)
      hreg h_intro_var_46.2.2 volume_real_thin_eq (by linarith) quadratic_fourier_bound.log_s_le_l quadratic_fourier_bound.log_g_le_l h_log_y_eq two_m_le_sqrt_s
      ((pow_le_pow_right₀ hS1 (by omega)).trans quadratic_fourier_bound.cur_k_pow_60_le_T) h_param_constraints_6 coordinate_satisfies_H log_q_le_theta h_witness_4 (hcard.trans m_le_s) hper h_summable_norm_2
      (by rw [h_t_filter_eq]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [h_upper_tail_sup_2.2.1])
  have h_sum_elim_eq : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal •
          additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (sieve_weight_factor m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (iterative_update_exists_gamma B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (sieve_sum_expression m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [sieve_sum_equals_partial_sum_identity (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (sieve_sum_expression_nonneg m k wd r μ i)]
  rw [h_sum_elim_eq] at compat_bounded
  have h_nonneg_m_l : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ h_n0_lower)
  exact additive_combinatorics_sieve.Field.field_galois_approximation.sieve_sum_log_bounds.hardness_reduction_transfer hreg h_one_le_pow_19 h_k_ge_one_2 h_nonneg_val_2 hr0 hq₁ h_complexity_bounds h_param_constraints_6 h_single_le_sum monic_proof (h_mem_filter_5 50 (by omega))
    (by rw [h_t_filter_eq]) (h_iterate_sum_bound.trans h_t_upper) (h_iterate_sum_bound.trans h_ideal_gen_prop) h_pow_nonneg_7 h_nonneg_m_l he₀ compat_bounded

end additive_combinatorics_sieve.Field.field_galois_approximation
