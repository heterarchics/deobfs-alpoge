module
public import Proofs.field_sieve_main_hypothesis
public import Proofs.projection_module_properties
public import Proofs.galois_field_major_prop
public import Proofs.kernel_integral_bound
public import Proofs.galois_field_sieve
public import Proofs.multiplicity_approximation_transfer
public import Proofs.galois_approximation_bounds_2
public import Proofs.field_galois_approximation_transfer
public import Proofs.clamped_ramp_bounds
public import Proofs.cost_bound_estimates
public import Proofs.weighted_average_threshold

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.CoefficientData

private theorem galois_field_sum_bound_private {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure)
    {S : ℝ} (hS : 0 ≤ S) (h : ℕ) (β : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] (ℓ h₀ l : ℝ) (j : ℤ) {B e : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun μ =>
      (orbit_set_def (2 ^ h) α (weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) β (fun _ => q) B e := by
  have h_sum_elim_eq : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun μ =>
      (orbit_set_def (2 ^ h) α (weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [weighted_average_threshold_bounds.diagonal_zero_2, orbit_set_def, zero_or_gamma_selector, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_sum_elim_eq]
  intro X _
  exact (w.trivial_field_galois_approximation ω hS 1 _).mono hB he

set_option maxHeartbeats 800000 in
theorem existence_of_kappa_lower_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_field_major_prop L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (g : Parameters) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd → sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.beta_times_exponential Lp / 2 * Real.exp (((j₂ : ℝ) + ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun μ =>
          (orbit_set_def (2 ^ h) α (weighted_average_with_threshold ((fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.beta_times_exponential Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, weighted_average_with_threshold ((fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.beta_times_exponential Lp / 2) j₁ j₂ μ) +
          g.beta_times_exponential Lp / 2 * Real.exp (((j₂ : ℝ) + ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := main_galois_result L hP
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd j₁ j₂ hr_applied h_growth_conditions_2 hj₁ hj₁₂ htop
  have hR := hr_applied.1
  have hreg : w.ultrafilter_growth_data ω S G := hr_applied.main_hypothesis_implies_ultrafilter_growth
  rcases hj₁₂.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hj0 : 0 ≤ g.beta_times_exponential Lp := by
      unfold Parameters.beta_times_exponential Parameters.exponential_eta
      have := g.beta_pos_x
      positivity
    have nonneg_l : (0 : ℝ) ≤ 200 * ℓ := by linarith [hR.ell_lower_bound_2]
    have zero_character_bounded_denominator : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    refine galois_field_sum_bound_private w ω (by linarith [hR.main_hypothesis_implies_ultrafilter_growth.1]) h β _ _ _ j₁ ?_ (by positivity)
    simp only [weighted_average_threshold_bounds.diagonal_zero_2, integral_zero, mul_zero, zero_add]
    positivity
  set h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹ with hh₀
  set ρ : ℕ := ceil_eta_over_h (1 / 20) h₀ with hρ
  set j₀ : ℝ := g.beta_times_exponential Lp with sieve_bound_2
  set T : ℝ := 4 * ((m : ℝ) ^ 2 * wd) with hT
  set t : ℝ := j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) with ht
  set φ : ℝ → ℝ := weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀
    (j₀ / 2) j₁ j₂ with hφ
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have m_pow40_pos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have h_pow_le_s_3 : (m : ℝ) ^ 400 ≤ S := (pow_le_pow_right₀ hm1 (by omega)).trans hR.s_lower_bound_2
  have hS : (100 : ℝ) ≤ S := hR.main_hypothesis_implies_ultrafilter_growth.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_mem_filter_5 : (m : ℝ) ≤ S := (le_self_pow₀ hm1 (by norm_num)).trans h_pow_le_s_3
  have hℓ : (200 : ℝ) ≤ ℓ := hR.ell_lower_bound_2
  have complexification_tensor_lift_2 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_support_finite_3 : (200 * ℓ) ^ c ≤ (m : ℝ) := (pow_le_pow_right₀ complexification_tensor_lift_2 (by omega)).trans hR.power_bound_3
  have h_p_adic_exp : ℓ ≤ (m : ℝ) := by
    have := (le_self_pow₀ complexification_tensor_lift_2 (by omega : c + 50 ≠ 0)).trans hR.power_bound_3
    linarith
  have h_log_le_4 := hR.log_s_le_l
  have h_log_decomposition : Real.log m ≤ ℓ := (Real.log_le_log hm0 h_mem_filter_5).trans h_log_le_4
  have h_log_bound_46 : (h : ℝ) ≤ 10 * ℓ := weighted_average_threshold_bounds.log_bound_linear hm0 (by linarith) hR.infl_bound_via_A h_log_decomposition
  have hpr : 1 ≤ g.exponential_eta Lp := by
    unfold Parameters.exponential_eta
    exact Real.one_le_exp (by have := g.h_eta_pos_3; positivity)
  have h_one_le_pow_16 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have h_pow_le_j_3 : S ^ (c + 50) ≤ j₀ := by
    have h1 : S ^ (c + 50) ≤ (S * g.exponential_eta Lp) ^ (c + 50) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _
    have h2 := hR.eta_power_le_beta
    have h3 : g.β ≤ j₀ := by
      rw [sieve_bound_2]; unfold Parameters.beta_times_exponential; exact le_mul_of_one_le_right g.beta_pos_x.le hpr
    linarith
  have one_le_val : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
  have h_pow_le_pow_31 : (100 : ℝ) ^ 50 ≤ S ^ 50 := pow_le_pow_left₀ (by norm_num) hS 50
  have j0_half_bound : 1 ≤ j₀ / 2 := by norm_num at h_pow_le_pow_31; linarith
  have h_j_half_pos : 0 < j₀ / 2 := by linarith
  have h_j2_nonneg : (0 : ℝ) ≤ j₂ := by exact_mod_cast hj₁.trans hj₁₂
  have h_poly_ineq_3 : 1 ≤ Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
    Real.one_le_exp (by positivity)
  have main_theorem_conjugation_vanishing : j₀ / 2 ≤ t := le_mul_of_one_le_right h_j_half_pos.le h_poly_ineq_3
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have htS : S ^ 50 / 2 ≤ t := by linarith
  have htT : t ≤ T := htop
  have iterated_tower_bounds_3 : 2 ≤ T := by norm_num at h_pow_le_pow_31; linarith
  have h_ideal_gen_prop : T ^ 4 ≤ G := hR.h_bound_5
  have h_log_abs_norm : Real.log T ≤ ℓ := by
    have h1 : Real.log (T ^ 4) ≤ Real.log G := Real.log_le_log (by positivity) h_ideal_gen_prop
    rw [Real.log_pow] at h1
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have := hR.log_g_le_l
    push_cast at h1
    linarith
  have h_ineq_4 : ((j₂ : ℝ) + ρ) * h₀ ≤ ℓ := by
    have h1 : Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ T :=
      calc Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
            le_mul_of_one_le_left (Real.exp_pos _).le j0_half_bound
        _ ≤ T := htT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hD0 : (0 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast sub_nonneg.mpr hj₁₂
  have h_obtain_mid : (((j₂ - j₁ : ℤ) : ℝ)) ≤ ℓ * (m : ℝ) ^ 40 := by
    have h1 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := by
      push_cast
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    calc (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := h1
      _ = ((j₂ : ℝ) + ρ) * h₀ * (m : ℝ) ^ 40 := by rw [hh₀, inv_mul_cancel_right₀ m_pow40_pos.ne']
      _ ≤ ℓ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_ineq_4 m_pow40_pos.le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra kernel_nonzero
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
    have := ω.gaussian_sum_one_dim_bound
    rw [kernel_nonzero, Finset.sum_empty] at this
    norm_num at this
  have volume_real_thin_eq := hR.thin
  have hTS : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le (by linarith) hS1
  have h_intro_17 : S ^ (c + 50) ≤ (T * S) ^ (c + 50) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) _
  have hpoly_bound : (T * S) ^ (c + 50) ≤ (Y : ℝ) := hR.h_sieve_bound
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by linarith
  have h_diag : ∀ P ∈ ω.S, (Y : ℝ) < P ∧ (P : ℝ) ≤ 2 * Y := by
    intro P hP
    obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
    refine ⟨by exact_mod_cast h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_one_le_pow_16
    calc (Y : ℝ) * (1 + (S ^ (c + 50))⁻¹) ≤ Y * (1 + 1) := by gcongr
      _ = 2 * Y := by ring
  have h_log_y_eq : Real.log Y ≤ ℓ :=
    (Real.log_le_log (by linarith) (h_diag P₀ hP₀).1.le).trans (hR.h_log_bound_17 P₀ hP₀)
  obtain ⟨h_b_ne_zero, h_log_inverse_eq⟩ := h_growth_conditions_2
  have h_root_exists : (Y : ℝ) * (T * S) ^ (c + 50) ≤ q := by
    have := h_b_ne_zero P₀ hP₀
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_right (h_diag P₀ hP₀).1.le (by positivity)).trans this
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := (one_le_mul_of_one_le_of_one_le h_r_bound_le_qy (one_le_pow₀ hTS)).trans h_root_exists
  have h_log_le_q : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have alg_dep_matroid_closure : 4 * S ^ 20 ≤ (T * S) ^ (c + 50) :=
    calc 4 * S ^ 20 ≤ S * S ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S ^ 21 := by ring
      _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
      _ ≤ (T * S) ^ (c + 50) := h_intro_17
  have h_pow_bound_3 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
    intro P hP
    have h1 := h_b_ne_zero P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one] at h1 ⊢
    calc 4 * (P : ℝ) * S ^ 20 = P * (4 * S ^ 20) := by ring
      _ ≤ P * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left alg_dep_matroid_closure hP0
      _ ≤ q := h1
  obtain ⟨ceiling_power_log_decomp, D₁, h_d1_nonneg, obtain_extra_2, h_witness_91⟩ := weighted_average_threshold_bounds.ceiling_power_log_decomposition (q := q) (h := h) integral_valued_implies_bounded_denominator hS1 (by linarith) h_log_le_4 h_log_bound_46
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  have : NeZero q₁ := ⟨by
    intro h0
    have : (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith⟩
  set z : ℝ := Real.log q₁ with hz
  have norm_nonneg_z : 0 ≤ z := by rw [h_witness_91]; linarith
  have h_nonneg_m_l : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_p_adic_exp 2
    calc (m : ℝ) * ℓ ^ 2 ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hm0.le
      _ = (m : ℝ) ^ 3 := by ring
  have hz2 : z ≤ 2 * (m : ℝ) ^ 3 := by
    rw [h_witness_91]
    have : 420 * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_p_adic_exp 2
      calc 420 * ℓ ^ 2 ≤ 420 * (m : ℝ) ^ 2 := by linarith
        _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    linarith
  have cubic_lower_bound_2 : 2 * (m : ℝ) ^ 3 ≤ S := by
    calc 2 * (m : ℝ) ^ 3 ≤ m * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_pow_le_s_3
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_D_le_bound).trans (hr_applied.2.2.trans h_p_adic_exp)
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have det_nonzero : (Fintype.card w.D : ℝ) * z ≤ S := by
    have h1 : (Fintype.card w.D : ℝ) * z ≤ m * (2 * (m : ℝ) ^ 3) :=
      mul_le_mul hd hz2 norm_nonneg_z hm0.le
    have h2 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 400 := by
      have h5 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 5 := by
        have : (2 : ℝ) * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [this]
      exact h5.trans (pow_le_pow_right₀ hm1 (by norm_num))
    linarith
  have h_q_in_omega_set : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul_of_nonneg_left h_log_inverse_eq moller_character_formula).trans hr_applied.product_bound_c_times_three_Q_pow_thirteen
  have h_param_constraints_6 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁) := fun _ =>
    ⟨det_nonzero, fun P hP => (h_pow_bound_3 P hP).trans ceiling_power_log_decomp⟩
  have h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Fin (2 ^ h) => q) := fun _ =>
    ⟨h_q_in_omega_set, h_pow_bound_3⟩
  obtain ⟨b, h_exponent_pos, b_bound_3, power_bound_7, h_logb_mul_log⟩ := weighted_average_threshold_bounds.exists_bounded_natural h_r_bound_le_qy hS hℓ h_log_y_eq h_log_le_4
  have : NeZero b := ⟨h_exponent_pos.ne'⟩
  have h_scaled_degree_bound : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b := by
    intro P hP
    have h1 := (h_diag P hP).2
    calc 8 * (P : ℝ) * S ^ 21 ≤ 8 * (2 * Y) * S ^ 21 := by gcongr
      _ = 16 * Y * S ^ 21 := by ring
      _ ≤ b := b_bound_3
  have b_le_q_one : b ≤ q₁ := by
    have h1 : (2 : ℝ) ^ 25 * S ^ 21 ≤ (T * S) ^ (c + 50) := by
      have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
      calc (2 : ℝ) ^ 25 * S ^ 21 ≤ S ^ 4 * S ^ 21 :=
            mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) (by positivity)
        _ = S ^ 25 := by ring
        _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
        _ ≤ (T * S) ^ (c + 50) := h_intro_17
    have h2 : (b : ℝ) ≤ q₁ :=
      calc (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := power_bound_7
        _ = Y * (2 ^ 25 * S ^ 21) := by ring
        _ ≤ Y * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ q := h_root_exists
        _ ≤ q₁ := ceiling_power_log_decomp
    exact_mod_cast h2
  have h_h0_pos : 0 < h₀ := by positivity
  have h_h0_bound : h₀ ≤ (1 / 20) ^ 2 / 100 := by
    calc h₀ ≤ ((10 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
      _ ≤ (1 / 20) ^ 2 / 100 := by norm_num
  have h_finrank_le_s : (200 * ℓ) ^ c ≤ S ^ ((1 : ℝ) / 4) := by
    apply weighted_average_threshold_bounds.fourth_root_bound_weighted_average_threshold_bounds (by positivity)
    calc ((200 * ℓ) ^ c) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h_support_finite_3 4
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_pow_le_s_3
  have h_last_hyp_4 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S := by
    rw [Real.le_sqrt hD0 (by linarith)]
    have : ℓ * (m : ℝ) ^ 40 ≤ (m : ℝ) ^ 41 :=
      calc ℓ * (m : ℝ) ^ 40 ≤ m * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_p_adic_exp m_pow40_pos.le
        _ = (m : ℝ) ^ 41 := by ring
    calc (((j₂ - j₁ : ℤ) : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 41) ^ 2 := pow_le_pow_left₀ hD0 (h_obtain_mid.trans this) 2
      _ = (m : ℝ) ^ 82 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_pow_le_s_3
  have hSc : S ^ c ≤ j₀ / 2 * Real.exp (j₁ * h₀) := by
    have h1 : 1 ≤ Real.exp (j₁ * h₀) := Real.one_le_exp (by
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      positivity)
    have h2 : S ^ c * 2 ≤ S ^ (c + 50) := by
      rw [pow_add]
      have : (2 : ℝ) ≤ S ^ 50 := by norm_num at h_pow_le_pow_31; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc S ^ c ≤ j₀ / 2 := by linarith
      _ ≤ j₀ / 2 * Real.exp (j₁ * h₀) := le_mul_of_one_le_right h_j_half_pos.le h1
  have htY : t ^ c ≤ (Y : ℝ) :=
    (pow_le_pow_left₀ height_of_finite_family_nonneg (htT.trans (le_mul_of_one_le_right (by linarith) hS1)) c).trans
      ((pow_le_pow_right₀ hTS (by omega)).trans hpoly_bound)
  have g_le_t : t ^ 4 ≤ G := (pow_le_pow_left₀ height_of_finite_family_nonneg htT 4).trans h_ideal_gen_prop
  have h_comp_diff : ω.bounded_support_step (t ^ c) (Real.exp (200 * ℓ)) := by
    intro P hP
    refine ⟨htY.trans (h_diag P hP).1.le, ?_⟩
    have hq_inv : (0 : ℝ) < P := by have := (h_diag P hP).1; linarith
    rw [← Real.log_le_iff_le_exp hq_inv]
    have := hR.h_log_bound_17 P hP
    linarith
  have h_field_approximation : w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ :=
    main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hr_applied.2.1
  have h_witness_4 : z ≤ S ^ ((1 : ℝ) / 4) := by
    apply weighted_average_threshold_bounds.fourth_root_bound_weighted_average_threshold_bounds norm_nonneg_z
    calc z ^ 4 ≤ (2 * (m : ℝ) ^ 3) ^ 4 := pow_le_pow_left₀ norm_nonneg_z hz2 4
      _ = 16 * (m : ℝ) ^ 12 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 16 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have pow_k_eq_16 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 16 :=
            calc (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 12 :=
                  mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)
              _ = (m : ℝ) ^ 16 := by ring
          linarith
      _ ≤ S := h_pow_le_s_3
  have supported_by_k_bound : w.supported_by_K_only ≤ 200 * ℓ := by linarith [hr_applied.2.2]
  have hc_result := hc w ω β S G (200 * ℓ) (1 / 20) h₀ (j₀ / 2) z Y b q₁ j₁ j₂ hreg supported_by_k_bound (by linarith)
    (h_log_le_4.trans (by linarith)) (hR.log_g_le_l.trans (by linarith)) h_finrank_le_s (by norm_num) (by norm_num)
    (by rw [one_div_one_div]; linarith) h_h0_pos h_h0_bound hlt h_last_hyp_4 h_j_half_pos hSc htY g_le_t h_comp_diff h_field_approximation h_scaled_degree_bound h_logb_mul_log h_param_constraints_6 b_le_q_one le_rfl h_witness_4
  have hmem := weighted_average_threshold_bounds.piecewise_on_A_equals_gamma (β := j₀ / 2) complexification_tensor_lift_2 h_h0_pos h_h0_bound j₁ j₂
  have hIS := weighted_average_threshold_bounds.integral_bounds_weighted_average_threshold_bounds complexification_tensor_lift_2 h_h0_pos h_h0_bound h_j_half_pos j₁ j₂
  obtain ⟨hst, iterate_stabilized⟩ := weighted_average_threshold_bounds.nnreal_bound (β := j₀ / 2) complexification_tensor_lift_2 h_h0_pos h_h0_bound j₁ j₂
  have h_gamma_bound_5 : ∀ P ∈ ω.S, decreasing_truncated_sequence_prop 1 ((fun (_ : Nat.Primes) => zero_or_gamma_selector fun μ => (φ μ).toNNReal) P) :=
    fun _ _ => hst
  have hΘ : ∀ P ∈ ω.S, ∀ n μ, (((fun (_ : Nat.Primes) => zero_or_gamma_selector fun μ => (φ μ).toNNReal) P n μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun _ _ => iterate_stabilized
  have hA : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply weighted_average_threshold_bounds.fourth_root_bound_weighted_average_threshold_bounds (by positivity)
    calc ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hR.infl_bound_via_A 4
      _ = 16 * (m : ℝ) ^ 24 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 28 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have pow_k_eq_16 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 28 :=
            calc (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 24 :=
                  mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)
              _ = (m : ℝ) ^ 28 := by ring
          linarith
      _ ≤ S := h_pow_le_s_3
  have h_norm_nonzero : (0 : ℝ) ≤ (200 * ℓ) ^ c := by positivity
  have h_sum_bound_4 := weighted_average_threshold_bounds.main_error_bound_weighted_average_threshold_bounds (h := h) hm h_pow_le_s_3 h_p_adic_exp h_norm_nonzero h_support_finite_3 hD0 h_obtain_mid hR.infl_bound_via_A h_log_bound_46
  have h_degree_bound_22 : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have h_inv_submult : 0 ≤ 1 / S := by positivity
  have h_dim_bound_6 := weighted_average_threshold_bounds.cost_bound_by_G (h := h) (Λ := (200 * ℓ) ^ c) hm h_mem_filter_5 hS hR.main_hypothesis_implies_ultrafilter_growth.2.1 iterated_tower_bounds_3 h_ideal_gen_prop hIS.1 hIS.2 htT norm_nonneg_z hz2 h_norm_nonzero h_support_finite_3
    h_p_adic_exp h_log_bound_46
  have amplification_result := amplification_step w hreg hA le_rfl hS1 rfl h_good_regime h_param_constraints_6 h_gamma_bound_5 hΘ h_dim_bound_6
    (by rw [div_one] at h_sum_bound_4; linarith) hc_result
  rw [← weighted_average_threshold_bounds.min_toNNReal_identity (φ := φ) (fun μ => (hmem μ).1)]
  refine amplification_result.monotone_bounds_field_galois_approximation_3 ?_ ?_
  · rw [div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact weighted_average_threshold_bounds.cost_refined_bound hm h_mem_filter_5 hS hℓ h_p_adic_exp htS hIS.1 hIS.2 h_witness_91 obtain_extra_2 hz2
      (one_le_pow₀ complexification_tensor_lift_2) (pow_le_pow_right₀ complexification_tensor_lift_2 (by norm_num)) h_log_bound_46
  · exact h_sum_bound_4

end additive_combinatorics_sieve.Field.field_galois_approximation
