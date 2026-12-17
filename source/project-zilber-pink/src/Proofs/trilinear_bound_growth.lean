import Mathlib
import Proofs.gamma_transform_vanishing
import Proofs.quadratic_form_action
import Proofs.mobius_upper_half_plane_2
import Proofs.discriminant_cusp_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.trilinear_bound_growth_estimates

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

def theta_composed_with_alpha {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (α : ℂ → Fin n → ℂ) : ℂ → ℂ :=
  fun u => epsilon_lift θ (α u i) (α u k)

def morphism_data_spectral_diophantine_framework (g : SL(2, ℤ)) : ℝ :=
  |((g 0 0 : ℤ) : ℝ)| + |((g 0 1 : ℤ) : ℝ)| + |((g 1 0 : ℤ) : ℝ)| + |((g 1 1 : ℤ) : ℝ)|

theorem sl2z_entry_sum_norm_nonneg (g : SL(2, ℤ)) : 0 ≤ morphism_data_spectral_diophantine_framework g := by unfold morphism_data_spectral_diophantine_framework; positivity

theorem exists_polynomial_growth_bound (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖pairing_with_nu_definition θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  set T : ℝ := ∑ m : Fin 3, ∑ j : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ with hT
  have valuation_subring_integral : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨6 * T, by positivity, fun z w => ?_⟩
  have norm_nonneg_z := norm_nonneg z
  have hw0 := norm_nonneg w
  have boolean_component_weight : ∀ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m‖ ≤ 2 * (1 + ‖z‖) ^ 2 := by
    intro m
    fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
        Complex.norm_ofNat]; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_one]; nlinarith
  have h_log_height_bound_2 : ∀ j : Fin 3, ‖linear_map_extension θ ![z ^ 2, -2 * z, 1] j‖ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
    intro j
    calc ‖linear_map_extension θ ![z ^ 2, -2 * z, 1] j‖
        ≤ ∑ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m * ((θ (Pi.single m 1) j : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, 2 * (1 + ‖z‖) ^ 2 * ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          gcongr with m
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (boolean_component_weight m) (norm_nonneg _)
      _ = 2 * (1 + ‖z‖) ^ 2 * ∑ m : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
          gcongr
          exact Finset.sum_le_sum fun m _ =>
            Finset.single_le_sum (f := fun j => ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set p := linear_map_extension θ ![z ^ 2, -2 * z, 1] with hp
  have e : pairing_with_nu_definition θ z w = p 0 + p 1 * w + p 2 * w ^ 2 := rfl
  rw [e]
  have h0 := h_log_height_bound_2 0
  have h1 := h_log_height_bound_2 1
  have h2 := h_log_height_bound_2 2
  have hA : 0 ≤ 2 * (1 + ‖z‖) ^ 2 * T := by positivity
  calc ‖p 0 + p 1 * w + p 2 * w ^ 2‖ ≤ ‖p 0‖ + ‖p 1‖ * ‖w‖ + ‖p 2‖ * ‖w‖ ^ 2 := by
        calc _ ≤ ‖p 0 + p 1 * w‖ + ‖p 2 * w ^ 2‖ := norm_add_le _ _
          _ ≤ ‖p 0‖ + ‖p 1 * w‖ + ‖p 2 * w ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * (1 + ‖z‖) ^ 2 * T + 2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ +
          2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ ^ 2 := by gcongr
    _ ≤ 6 * T * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
        have hx : 1 + ‖w‖ + ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hx hA]

theorem mobius_norm_bound_trilinear_bound_growth_estimates (g : SL(2, ℤ)) (z : ℂ) :
    (1 + ‖gamma_order_equiv g z‖) * ‖(g 1 0 : ℂ) * z + (g 1 1 : ℂ)‖ ≤ morphism_data_spectral_diophantine_framework g * (1 + ‖z‖) := by
  set D := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  set N := (g 0 0 : ℂ) * z + (g 0 1 : ℂ) with hN
  have hm : gamma_order_equiv g z = N / D := rfl
  have h1 : ‖gamma_order_equiv g z‖ * ‖D‖ ≤ ‖N‖ := by
    rw [hm, norm_div]
    rcases eq_or_ne ‖D‖ 0 with h | h
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have h_sc_reaches : ‖N‖ ≤ |((g 0 0 : ℤ) : ℝ)| * ‖z‖ + |((g 0 1 : ℤ) : ℝ)| := by
    calc ‖N‖ ≤ ‖(g 0 0 : ℂ) * z‖ + ‖((g 0 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have h_param_power_bound : ‖D‖ ≤ |((g 1 0 : ℤ) : ℝ)| * ‖z‖ + |((g 1 1 : ℤ) : ℝ)| := by
    calc ‖D‖ ≤ ‖(g 1 0 : ℂ) * z‖ + ‖((g 1 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have a1 := abs_nonneg ((g 0 0 : ℤ) : ℝ)
  have a2 := abs_nonneg ((g 0 1 : ℤ) : ℝ)
  have a3 := abs_nonneg ((g 1 0 : ℤ) : ℝ)
  have a_le_t_minus_invR_times_J_with_Q := abs_nonneg ((g 1 1 : ℤ) : ℝ)
  have hz := norm_nonneg z
  unfold morphism_data_spectral_diophantine_framework
  nlinarith

theorem transformed_trilinear_bound (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) {K : ℝ} (h_k_nonneg_2 : 0 ≤ K)
    (hK : ∀ z w : ℂ, ‖pairing_with_nu_definition θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2) (g h : SL(2, ℤ))
    {z w : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) (hw : w ∈ bounded_coefficient_condition_bounded_growth_radical) :
    ‖epsilon_lift θ (gamma_order_equiv g z) (gamma_order_equiv h w)‖ ≤
      K ^ 6 * (morphism_data_spectral_diophantine_framework g * (1 + ‖z‖)) ^ 12 * (morphism_data_spectral_diophantine_framework h * (1 + ‖w‖)) ^ 12 * ‖discriminant_at_z z‖ * ‖discriminant_at_z w‖ := by
  set Dg := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  set valuation_ratio_condition_etale_subring_valuation := (h 1 0 : ℂ) * w + (h 1 1 : ℂ)
  have e : ‖epsilon_lift θ (gamma_order_equiv g z) (gamma_order_equiv h w)‖ =
      (‖pairing_with_nu_definition θ (gamma_order_equiv g z) (gamma_order_equiv h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖valuation_ratio_condition_etale_subring_valuation‖ ^ 12) * ‖discriminant_at_z z‖ * ‖discriminant_at_z w‖ := by
    simp only [epsilon_lift, cross_product_quadratic_form_action.discriminant_weight12_transform g hz, cross_product_quadratic_form_action.discriminant_weight12_transform h hw, norm_mul,
      norm_pow]
    ring
  have e2 : ‖pairing_with_nu_definition θ (gamma_order_equiv g z) (gamma_order_equiv h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖valuation_ratio_condition_etale_subring_valuation‖ ^ 12 ≤
      K ^ 6 * (morphism_data_spectral_diophantine_framework g * (1 + ‖z‖)) ^ 12 * (morphism_data_spectral_diophantine_framework h * (1 + ‖w‖)) ^ 12 := by
    have h1 := hK (gamma_order_equiv g z) (gamma_order_equiv h w)
    have h2 := mobius_norm_bound_trilinear_bound_growth_estimates g z
    have h3 := mobius_norm_bound_trilinear_bound_growth_estimates h w
    calc ‖pairing_with_nu_definition θ (gamma_order_equiv g z) (gamma_order_equiv h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖valuation_ratio_condition_etale_subring_valuation‖ ^ 12
        ≤ (K * (1 + ‖gamma_order_equiv g z‖) ^ 2 * (1 + ‖gamma_order_equiv h w‖) ^ 2) ^ 6 * ‖Dg‖ ^ 12 * ‖valuation_ratio_condition_etale_subring_valuation‖ ^ 12 := by
          gcongr
      _ = K ^ 6 * ((1 + ‖gamma_order_equiv g z‖) * ‖Dg‖) ^ 12 * ((1 + ‖gamma_order_equiv h w‖) * ‖valuation_ratio_condition_etale_subring_valuation‖) ^ 12 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _)

theorem exponential_decay_bound_trilinear_bound_growth_estimates {n : ℕ} (P : analytic_data_structure n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ j : Fin n,
      ‖discriminant_at_z (P.β u j)‖ ≤ C * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
  obtain ⟨C, hC⟩ := abc_analytic_foundation.J.bad_event_condition_holds.2.2.1 P.y0_in_domain_X P.residual_pos
  refine ⟨max C 0, le_max_right _ _, fun u hu j => ?_⟩
  have hb := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu j
  have hasFDeriv_im_of_hasDerivAt := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_imaginary_part_lower_bound P hu j
  have hφ := P.h_residual_bound_2 j (exp_decay_factor u) (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.mobius_in_unit_ball hu)
  let τ : UpperHalfPlane := ⟨P.β u j, hb⟩
  have hΔ : discriminant_at_z (P.β u j) = ModularForm.discriminant τ := by
    simp only [discriminant_at_z]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]
  have h1 := hC τ hasFDeriv_im_of_hasDerivAt
  have hIm : (P.e j : ℝ) * u.im ≤ (P.β u j).im := by
    simp only [analytic_data_structure.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero]
    linarith [P.residual_pos]
  rw [hΔ]
  calc ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := h1
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * τ.im) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
        apply Real.exp_le_exp.mpr
        have hτ : τ.im = (P.β u j).im := rfl
        rw [hτ]
        nlinarith [Real.pi_pos]

theorem linear_growth_bound_trilinear_bound_growth_estimates {n : ℕ} (P : analytic_data_structure n) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) (j : Fin n) :
    ‖P.β u j‖ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
  have h := P.bound j (exp_decay_factor u) (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.mobius_in_unit_ball hu)
  calc ‖P.β u j‖ ≤ ‖(P.e j : ℂ) * u‖ + ‖P.φ j (exp_decay_factor u)‖ := norm_add_le _ _
    _ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact h.trans (le_abs_self _)


theorem bounded_and_exponential_decay {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (γ : Fin n → SL(2, ℤ))
    (P : analytic_data_structure n) :
    ∃ K : ℝ, (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, |u.re| ≤ 1 → ‖theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u‖ ≤ K) ∧
      (1 ≤ P.e i → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, |u.re| ≤ 1 →
        ‖theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u‖ ≤ K * Real.exp (-u.im)) := by
  obtain ⟨K1, poly_growth_bound_2, hK1⟩ := exists_polynomial_growth_bound θ
  obtain ⟨C, valuation_compat_2, hC⟩ := exponential_decay_bound_trilinear_bound_growth_estimates P
  have h_one_le_pow_10 := sl2z_entry_sum_norm_nonneg (γ i)
  have cardinality_bound_9 := sl2z_entry_sum_norm_nonneg (γ k)
  set Q : ℝ := K1 ^ 6 * morphism_data_spectral_diophantine_framework (γ i) ^ 12 * morphism_data_spectral_diophantine_framework (γ k) ^ 12 * C ^ 2 with hQ
  have h_log_height_nonneg_2 : 0 ≤ Q := by positivity
  set B' : ℝ := |P.B| with hB'
  have hB0 : 0 ≤ B' := abs_nonneg _
  set E : ℝ := (P.e i : ℝ) + (P.e k : ℝ) with hE
  set A : ℝ := 1 + B' + E with hA
  have explicit_5x5_matrix : (0 : ℝ) ≤ P.e i := Nat.cast_nonneg _
  have h_div_le_2 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  set K' : ℝ := Q * A ^ 24 * (Nat.factorial 24 : ℝ) * Real.exp 1 with hK'
  have k_prime_nonneg : 0 ≤ K' := by positivity
  set K0 : ℝ := Q * (1 + B') ^ 24 with hK0
  clear_value Q B' E A K' K0
  have base : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u‖ ≤
      Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im)) := by
    intro u hu
    have hb := transformed_trilinear_bound θ poly_growth_bound_2 hK1 (γ i) (γ k) (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu i)
      (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu k)
    have hdi := hC u hu i
    have hdk := hC u hu k
    have e1 : theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u = epsilon_lift θ (gamma_order_equiv (γ i) (P.β u i)) (gamma_order_equiv (γ k) (P.β u k)) := rfl
    rw [e1]
    refine hb.trans ?_
    have exp_nilpotent_intertiner : Real.exp (-2 * Real.pi * (E * u.im)) =
        Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im)) *
          Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im)) := by
      rw [← Real.exp_add]; congr 1; rw [hE]; ring
    rw [exp_nilpotent_intertiner]
    have hX : 0 ≤ K1 ^ 6 * (morphism_data_spectral_diophantine_framework (γ i) * (1 + ‖P.β u i‖)) ^ 12 *
        (morphism_data_spectral_diophantine_framework (γ k) * (1 + ‖P.β u k‖)) ^ 12 := by positivity
    calc K1 ^ 6 * (morphism_data_spectral_diophantine_framework (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (morphism_data_spectral_diophantine_framework (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          ‖discriminant_at_z (P.β u i)‖ * ‖discriminant_at_z (P.β u k)‖
        ≤ K1 ^ 6 * (morphism_data_spectral_diophantine_framework (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (morphism_data_spectral_diophantine_framework (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          (C * Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im))) *
          (C * Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im))) := by
          rw [mul_assoc _ ‖discriminant_at_z (P.β u i)‖, mul_assoc _ (C * _)]
          apply mul_le_mul_of_nonneg_left _ hX
          exact mul_le_mul hdi hdk (norm_nonneg _) (by positivity)
      _ = _ := by rw [hQ]; ring
  have key : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, |u.re| ≤ 1 →
      (P.e i + P.e k = 0 → ‖theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u‖ ≤ K0) ∧
        (1 ≤ P.e i + P.e k → ‖theta_composed_with_alpha θ i k (apply_gamma_to_path γ P) u‖ ≤ K' * Real.exp (-u.im)) := by
    intro u hu hasFDeriv_re_of_hasDerivAt
    have hy : 0 < u.im := hu
    have norm_sq_eq_4 : ‖u‖ ≤ 1 + u.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos hy] at h1
      exact h1.trans (by linarith only [hasFDeriv_re_of_hasDerivAt])
    have main_hypothesis_chain_two_unconditional := linear_growth_bound_trilinear_bound_growth_estimates P hu i
    have h_dim_bound := linear_growth_bound_trilinear_bound_growth_estimates P hu k
    rw [← hB'] at main_hypothesis_chain_two_unconditional h_dim_bound
    have hu0 := norm_nonneg u
    have hb := base u hu
    constructor
    · intro h0
      have h1 : P.e i = 0 := by omega
      have h2 : P.e k = 0 := by omega
      have h_e_eq_zero : E = 0 := by rw [hE, h1, h2]; simp
      rw [h1] at main_hypothesis_chain_two_unconditional
      rw [h2] at h_dim_bound
      simp only [Nat.cast_zero, zero_mul, zero_add] at main_hypothesis_chain_two_unconditional h_dim_bound
      rw [h_e_eq_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb
      refine hb.trans ?_
      rw [hK0]
      apply mul_le_mul_of_nonneg_left _ h_log_height_nonneg_2
      calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ ((1 + B') * (1 + B')) ^ 12 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (by linarith only [main_hypothesis_chain_two_unconditional]) (by linarith only [h_dim_bound]) (by positivity)
              (by positivity)
        _ = (1 + B') ^ 24 := by ring
    · intro h1
      have fourier_parity : 1 ≤ E := by
        rw [hE]; exact_mod_cast h1
      have hpi := Real.pi_gt_three
      have hfi : 1 + ‖P.β u i‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [main_hypothesis_chain_two_unconditional, norm_sq_eq_4, explicit_5x5_matrix, h_div_le_2, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_div_le_2 hy.le,
          mul_nonneg explicit_5x5_matrix hy.le]
      have finrank_pos_5 : 1 + ‖P.β u k‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [h_dim_bound, norm_sq_eq_4, explicit_5x5_matrix, h_div_le_2, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_div_le_2 hy.le,
          mul_nonneg explicit_5x5_matrix hy.le]
      have house_pow_le_pow_house : ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ A ^ 24 * (1 + u.im) ^ 24 := by
        calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤
              ((A * (1 + u.im)) * (A * (1 + u.im))) ^ 12 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul hfi finrank_pos_5 (by positivity) (by positivity)
          _ = A ^ 24 * (1 + u.im) ^ 24 := by ring
      have h_exp_ineq : Real.exp (-2 * Real.pi * (E * u.im)) ≤ Real.exp (-2 * Real.pi * u.im) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [fourier_parity, mul_pos Real.pi_pos hy]
      have hfac : (1 + u.im) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (1 + u.im) := by
        have := Real.pow_div_factorial_le_exp (x := 1 + u.im) (by linarith only [hy]) 24
        rw [div_le_iff₀ (by positivity)] at this
        rw [mul_comm]; exact this
      have hlast : Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im) ≤
          Real.exp 1 * Real.exp (-u.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpi, hy]
      refine hb.trans ?_
      calc Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im))
          ≤ Q * (A ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (1 + u.im))) *
              Real.exp (-2 * Real.pi * u.im) := by
            apply mul_le_mul _ h_exp_ineq (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ h_log_height_nonneg_2
            exact house_pow_le_pow_house.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = Q * A ^ 24 * (Nat.factorial 24 : ℝ) *
              (Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im)) := by ring
        _ ≤ Q * A ^ 24 * (Nat.factorial 24 : ℝ) * (Real.exp 1 * Real.exp (-u.im)) :=
            mul_le_mul_of_nonneg_left hlast (by positivity)
        _ = K' * Real.exp (-u.im) := by rw [hK']; ring
  refine ⟨max K0 K', fun u hu hasFDeriv_re_of_hasDerivAt => ?_, fun h1 u hu hasFDeriv_re_of_hasDerivAt => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.e i + P.e k) with h | h
    · exact ((key u hu hasFDeriv_re_of_hasDerivAt).1 h).trans (le_max_left _ _)
    · have := (key u hu hasFDeriv_re_of_hasDerivAt).2 h
      have hex : Real.exp (-u.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 < u.im := hu; linarith only [this]
      calc _ ≤ K' * Real.exp (-u.im) := this
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hex k_prime_nonneg
        _ ≤ max K0 K' := by rw [mul_one]; exact le_max_right _ _
  · have := (key u hu hasFDeriv_re_of_hasDerivAt).2 (by omega)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end

end abc_analytic_foundation.I.trilinear_bound_growth_estimates
