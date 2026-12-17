module

public import Proofs.weighted_grid_sum_defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.house_bound_transfer

open MeasureTheory Complex

variable {G : Type*} [Group G] [Fintype G]

theorem target_function_explicit_formula (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) {u : ℝ} (hu : 0 ≤ u)
    (hu_basis : u ≤ T) :
    target γ ψ u0 T τ u = u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) := by
  unfold target
  rw [if_pos ⟨hu, hu_basis⟩]

theorem target_function_measurable (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) :
    Measurable (target γ ψ u0 T τ) := by
  unfold target
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem target_function_bounds {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0) (T : ℝ)
    (τ : G) (u : ℝ) :
    0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0)) ∧
      target γ ψ u0 T τ u ≤ 2 := by
  have hasFDeriv_re_of_hasDerivAt : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  unfold target
  split_ifs with h
  · obtain ⟨h0, hT⟩ := h
    have hb : 0 < u0 / (u0 + u) := div_pos hu0 (by linarith)
    have hb1 : u0 / (u0 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := abs_le.mp (hasFDeriv_re_of_hasDerivAt u)
    rw [max_eq_left h0]
    refine ⟨mul_nonneg hb.le (by linarith), by nlinarith, by nlinarith⟩
  · have h1 : 0 < u0 + max u 0 := by have := le_max_right u 0; linarith
    exact ⟨le_rfl, by positivity, by norm_num⟩

theorem target_function_interval_integrable {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ}
    (hu0 : 0 < u0) (T : ℝ) (τ : G) (a b : ℝ) :
    IntervalIntegrable (target γ ψ u0 T τ) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    (target_function_measurable γ ψ u0 T τ).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨h0, -, h2⟩ := target_function_bounds hψ hu0 T τ u
  show ‖target γ ψ u0 T τ u‖ ≤ 2
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h2

theorem target_function_lipschitz_bound {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T a u v : ℝ}
    (hu0 : 1 ≤ u0) (ha : 0 ≤ a) (hau : a ≤ u) (hu_basis : u ≤ T) (hav : a ≤ v) (h_intro_37 : v ≤ T)
    (τ : G) :
    |target γ ψ u0 T τ u - target γ ψ u0 T τ v| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |u - v| := by
  have hasFDeriv_re_of_hasDerivAt : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  have h_eval_ne_zero_2 : 0 < u0 := by linarith
  have hu : 0 ≤ u := ha.trans hau
  have boolean_component_weight : 0 ≤ v := ha.trans hav
  rw [target_function_explicit_formula γ ψ u0 T τ hu hu_basis, target_function_explicit_formula γ ψ u0 T τ boolean_component_weight h_intro_37]
  set bu := u0 / (u0 + u) with hbu
  set bv := u0 / (u0 + v) with hbv
  set mul_e2_eq_self := u0 / (u0 + a) with hba
  set unit_determinant_in_group := (ψ τ * cexp (γ * u * I)).re with hgu
  set weighted_support_sup := (ψ τ * cexp (γ * v * I)).re with coeff_eval_eq
  have abs_re_le := abs_le.mp (hasFDeriv_re_of_hasDerivAt u)
  have h_ne_zero_6 : 0 ≤ mul_e2_eq_self := div_nonneg h_eval_ne_zero_2.le (by linarith)
  have bv_nonneg : 0 ≤ bv := div_nonneg h_eval_ne_zero_2.le (by linarith)
  have h_lipschitz_2 : |bu - bv| ≤ mul_e2_eq_self * |u - v| := by
    have hp : 0 < (u0 + u) * (u0 + v) := mul_pos (by linarith) (by linarith)
    have e : bu - bv = u0 * (v - u) / ((u0 + u) * (u0 + v)) := by
      rw [hbu, hbv]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos h_eval_ne_zero_2, abs_of_pos hp, abs_sub_comm v u,
      div_le_iff₀ hp]
    have key : u0 ≤ mul_e2_eq_self * ((u0 + u) * (u0 + v)) := by
      rw [hba, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h1 : u0 + a ≤ u0 + u := by linarith
      have h2 : 1 ≤ u0 + v := by linarith
      have h3 : (u0 + a) * 1 ≤ (u0 + u) * (u0 + v) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)
      nlinarith
    have hab := abs_nonneg (u - v)
    nlinarith
  have hguv : |unit_determinant_in_group - weighted_support_sup| ≤ |γ| * |u - v| := by
    have e : unit_determinant_in_group - weighted_support_sup = (ψ τ * (cexp (γ * u * I) - cexp (γ * v * I))).re := by
      rw [hgu, coeff_eval_eq, mul_sub, Complex.sub_re]
    rw [e]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have exp_nilpotent_intertiner : ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ |γ| * |u - v| := by
      have e2 : cexp (γ * u * I) - cexp (γ * v * I) =
          cexp (γ * v * I) * (cexp (I * ((γ * (u - v) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      rw [e2, norm_mul, show (γ : ℂ) * v * I = ((γ * v : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
    calc ‖ψ τ‖ * ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ 1 * (|γ| * |u - v|) :=
          mul_le_mul (hψ τ) exp_nilpotent_intertiner (norm_nonneg _) zero_le_one
      _ = |γ| * |u - v| := one_mul _
  have h_bv_le : bv ≤ mul_e2_eq_self := div_le_div_of_nonneg_left h_eval_ne_zero_2.le (by linarith) (by linarith)
  have h1 : |1 + unit_determinant_in_group| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : bu * (1 + unit_determinant_in_group) - bv * (1 + weighted_support_sup) = (bu - bv) * (1 + unit_determinant_in_group) + bv * (unit_determinant_in_group - weighted_support_sup) := by ring
  rw [e]
  calc |(bu - bv) * (1 + unit_determinant_in_group) + bv * (unit_determinant_in_group - weighted_support_sup)| ≤ |bu - bv| * |1 + unit_determinant_in_group| + bv * |unit_determinant_in_group - weighted_support_sup| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg bv_nonneg]
    _ ≤ (mul_e2_eq_self * |u - v|) * 2 + mul_e2_eq_self * (|γ| * |u - v|) :=
        add_le_add (mul_le_mul h_lipschitz_2 h1 (abs_nonneg _) (by positivity))
          (mul_le_mul h_bv_le hguv (abs_nonneg _) h_ne_zero_6)
    _ = (2 + |γ|) * mul_e2_eq_self * |u - v| := by ring

theorem auxiliary_function_measurable (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) :
    Measurable (piecewise_integral_average γ ψ u0 T Δ R τ) := by
  unfold piecewise_integral_average
  exact Finset.measurable_sum _ fun r _ =>
    Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem piecewise_avg_equals_integral_over_delta (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) {Δ : ℝ} (h_ne_zero_right : 0 < Δ) {R r : ℕ}
    (hr : r < R) (τ : G) {u : ℝ} (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < ((r : ℝ) + 1) * Δ) :
    piecewise_integral_average γ ψ u0 T Δ R τ u =
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ := by
  unfold piecewise_integral_average
  rw [Finset.sum_eq_single r]
  · rw [if_pos ⟨hu1, hu2⟩]
  · intro r' _ kernel_nonzero_2
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply kernel_nonzero_2
    have a1 : (r' : ℝ) < r + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_ne_zero_right.le
      linarith
    have a2 : (r : ℝ) < r' + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_ne_zero_right.le
      linarith
    have choice_2_aI1_n1_le_k0_2T : r' < r + 1 := by exact_mod_cast a1
    have choice_a_n1_bound : r < r' + 1 := by exact_mod_cast a2
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h

theorem piecewise_zero_outside_range (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) {u : ℝ}
    (hu : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ)) :
    piecewise_integral_average γ ψ u0 T Δ R τ u = 0 := by
  unfold piecewise_integral_average
  exact Finset.sum_eq_zero fun r hr => if_neg (hu r (Finset.mem_range.mp hr))

theorem integral_avg_bounded_by_two {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_ne_zero_right : 0 < Δ) (r : ℕ) (τ : G) :
    0 ≤ (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ∧
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ≤ 2 := by
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hI := target_function_interval_integrable (γ := γ) hψ hu0 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have h0 : 0 ≤ ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v :=
    intervalIntegral.integral_nonneg hle fun v _ => (target_function_bounds hψ hu0 T τ v).1
  have h2 : (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) ≤
      ∫ _ in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hle hI intervalIntegrable_const
      fun v _ => (target_function_bounds hψ hu0 T τ v).2.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  refine ⟨div_nonneg h0 h_ne_zero_right.le, (div_le_iff₀ h_ne_zero_right).mpr ?_⟩
  nlinarith

theorem piecewise_bounded_by_two {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_ne_zero_right : 0 < Δ) (R : ℕ) (τ : G) (u : ℝ) :
    0 ≤ piecewise_integral_average γ ψ u0 T Δ R τ u ∧ piecewise_integral_average γ ψ u0 T Δ R τ u ≤ 2 := by
  by_cases h : ∃ r < R, (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ
  · obtain ⟨r, hr, h1, h2⟩ := h
    rw [piecewise_avg_equals_integral_over_delta γ ψ u0 T h_ne_zero_right hr τ h1 h2]
    exact integral_avg_bounded_by_two hψ hu0 T h_ne_zero_right r τ
  · have h' : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ) :=
      fun r hr hh => h ⟨r, hr, hh⟩
    rw [piecewise_zero_outside_range γ ψ u0 T Δ R τ h']
    norm_num

theorem integral_avg_approximates_target {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} (hu0 : 1 ≤ u0)
    (h_ne_zero_right : 0 < Δ) {r : ℕ} (two_r_t_eq_rho : ((r : ℝ) + 1) * Δ ≤ T) (τ : G) {u : ℝ}
    (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u ≤ ((r : ℝ) + 1) * Δ) :
    |(∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ - target γ ψ u0 T τ u| ≤
      (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
  have h_eval_ne_zero_2 : 0 < u0 := by linarith
  have hr0 : 0 ≤ (r : ℝ) * Δ := by positivity
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have corollary_Q : 0 ≤ u0 / (u0 + r * Δ) := div_nonneg h_eval_ne_zero_2.le (by linarith)
  set C := (2 + |γ|) * (u0 / (u0 + r * Δ)) * Δ with hC
  set matrix_inverse_pair := ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v with h_matrix_inverse
  have hI := target_function_interval_integrable (γ := γ) hψ h_eval_ne_zero_2 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have hbound : ∀ v ∈ Set.uIoc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ),
      ‖target γ ψ u0 T τ v - target γ ψ u0 T τ u‖ ≤ C := by
    intro v boolean_component_weight
    rw [Set.uIoc_of_le hle] at boolean_component_weight
    rw [Real.norm_eq_abs]
    refine (target_function_lipschitz_bound hψ hu0 hr0 boolean_component_weight.1.le (boolean_component_weight.2.trans two_r_t_eq_rho) hu1 (hu2.trans two_r_t_eq_rho) τ).trans ?_
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) corollary_Q)
    rw [abs_le]
    constructor <;> nlinarith [boolean_component_weight.1, boolean_component_weight.2]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => target γ ψ u0 T τ v - target γ ψ u0 T τ u) hbound
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hn
  have h_delta_bound : ((r : ℝ) + 1) * Δ - r * Δ = Δ := by ring
  rw [h_delta_bound, Real.norm_eq_abs, abs_of_pos h_ne_zero_right] at hn
  have e : matrix_inverse_pair / Δ - target γ ψ u0 T τ u = (matrix_inverse_pair - Δ * target γ ψ u0 T τ u) / Δ := by
    field_simp
  rw [e, abs_div, abs_of_pos h_ne_zero_right, div_le_iff₀ h_ne_zero_right]
  calc |matrix_inverse_pair - Δ * target γ ψ u0 T τ u| ≤ C * Δ := hn
    _ = (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) * Δ := by rw [hC]; ring

end spectral_character_approximation.bump_function_integral_bounds.house_bound_transfer
