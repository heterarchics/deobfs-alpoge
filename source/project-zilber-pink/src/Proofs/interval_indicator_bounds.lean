module

public import Proofs.probabilistic_independence_2

import Proofs.weight_function_validity

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (admissible_data_probabilistic_independence_bounds measurable_bdd_above_on_Ico positive_valuation_set small_primes_finset finsupp_zmod_p limit_delta_constant_weight)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (density_scaling formula_large_card e fibonacci_map_zmod_p one_point_linear_evaluation inverse_measure_on_Ico)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (jac_times_prod)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (B a orthogonal_set_is_nonempty m)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico (const identity_is_polynomial_growth)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function (B_F_congr_on_Ico parameter_constraints_modular_lift_approximations lipschitz_at_zero lift_to_extended_index special_set_card_three_modular_pair_constructions_3 Z_F_family)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function (field_additive_split half_deficit_coeq hom_coe_real quadratic_form_energy_lipschitz_homomorphism_fiber_function exists_valid_set_orthogonality field_holds_lipschitz_homomorphism_fiber_function)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function (predicate_holds_for_all_valid_gamma val_power_bound characterization_lipschitz_homomorphism_fiber_function weight_sum_and_vanishing operator_equals_alternative_formulation hom)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function (dual_basis_linear_independent_lipschitz_homomorphism_fiber_function linear_combination_of_evaluations half_deficit_satisfies_property satisfies_property_lipschitz_homomorphism_fiber_function weight_bound_outside_mid_range six_ne_two_zmod_onepoint)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function (weight_formula_mid_range)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations (field_decomposition_vanishing_sites quadratic_form_integrable_field_decomposition_admissible_set_3 field_annihilates_dual field_squared_norm_integral)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.lipschitz_at_zero
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.lipschitz_at_zero (hom_commutes_indicator vanishing_val_implies_zero hom_preserves_property_hom_lipschitz_continuity_properties_3)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.lipschitz_at_zero
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

def hi_expand (η l : ℝ) : ℝ := l * (1 + η / 2)

def log_ratio_expr (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def holds_for_small_eta (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (hi_expand η l)

def scaled_length (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

def eigendecomposition_data (η l : ℝ) : ℝ≥0 := (hi_expand η l).toNNReal

def min_gap_nnreal (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (hi_expand η l - μ) (2 * μ - 2 * lo η l)).toNNReal

def interval_indicator_probabilistic_independence_bounds_3 (η l : ℝ) : ℝ → ℝ≥0 := (holds_for_small_eta η l).indicator 1

structure valid_params_probabilistic_independence_bounds (p : ℕ) (η l : ℝ) : Prop where
  prime_bound_3 : 7 ≤ p
  eta_pos : 0 < η
  eta_lt_quarter : η < 1 / 4
  lo_bound : 1 ≤ lo η l
  hip : hi_expand η l ≤ p

theorem valid_params_probabilistic_independence_bounds.height_one_inv_le_two {p : ℕ} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) : 1 ≤ l := by
  have h1 := h.lo_bound
  have := h.eta_pos
  have := h.eta_lt_quarter
  unfold lo at h1
  by_contra hl
  push_neg at hl
  nlinarith [mul_pos (show (0 : ℝ) < 1 - η / 4 by linarith) (show (0 : ℝ) < 1 - l by linarith)]

theorem valid_params_probabilistic_independence_bounds.valid_params_intro {p : ℕ} {η l : ℝ} (prime_bound_3 : 7 ≤ p) (eta_pos : 0 < η) (eta_lt_quarter : η < 1 / 4) (choice_q_H_pi_bound : 2 ≤ l)
    (lp : 2 * l ≤ p) : valid_params_probabilistic_independence_bounds p η l where
  prime_bound_3 := prime_bound_3
  eta_pos := eta_pos
  eta_lt_quarter := eta_lt_quarter
  lo_bound := by unfold lo; nlinarith
  hip := by unfold hi_expand; nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem valid_params_probabilistic_independence_bounds.interval_subset_Ico {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) : holds_for_small_eta η l ⊆ Set.Ico 1 (p : ℝ) := by
  intro μ hμ
  exact ⟨h.lo_bound.trans hμ.1.le, hμ.2.trans_le h.hip⟩

private theorem valid_params_probabilistic_independence_bounds.lo_pos_and_le_upper {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) : 0 < lo η l ∧ lo η l ≤ hi_expand η l := by
  have := h.eta_pos; have := h.eta_lt_quarter; have := h.height_one_inv_le_two; simp only [lo, hi_expand]; constructor <;> nlinarith

theorem indicator_measure_property (η l : ℝ) : measurable_bdd_above_on_Ico p (interval_indicator_probabilistic_independence_bounds_3 η l) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ⟨1, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]

theorem min_gap_measure_property (η l : ℝ) : measurable_bdd_above_on_Ico p (min_gap_nnreal η l) := by
  have hc : Continuous (min_gap_nnreal η l) := by unfold min_gap_nnreal; fun_prop
  refine ⟨hc.measurable, ?_⟩
  exact (isCompact_Icc.bddAbove_image hc.continuousOn).mono
    (Set.image_mono Set.Ico_subset_Icc_self)

private theorem indicator_nnreal_coe {η l : ℝ} (μ : ℝ) :
    ((interval_indicator_probabilistic_independence_bounds_3 η l μ : NNReal) : ℝ) = (holds_for_small_eta η l).indicator (fun _ => (1 : ℝ)) μ := by
  by_cases hμ : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]

private theorem integral_indicator_equals_interval_integral {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) (f : ℝ → ℝ) :
    ∫ μ, (holds_for_small_eta η l).indicator f μ ∂inverse_measure_on_Ico p = ∫ μ in lo η l..hi_expand η l, μ⁻¹ * f μ := by
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le_upper
  rw [holds_for_small_eta, integral_indicator measurableSet_Ioo, inverse_measure_on_Ico,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo (lo η l) (hi_expand η l) ⊆ Set.Ico 1 (p : ℝ) from h.interval_subset_Ico),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
  have : 0 ≤ μ⁻¹ := inv_nonneg.mpr (hlo.trans hμ.1).le
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem valid_params_probabilistic_independence_bounds.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) : ∫ μ, (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) ∂inverse_measure_on_Ico p = log_ratio_expr η ∧
    ∫ μ, μ * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) ∂inverse_measure_on_Ico p = hi_expand η l - lo η l ∧
    ∫ μ, μ ^ 2 * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) ∂inverse_measure_on_Ico p = (hi_expand η l ^ 2 - lo η l ^ 2) / 2 := by
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le_upper
  have h_w_eq : ∀ n : ℕ, (fun μ => μ ^ n * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ)) = (holds_for_small_eta η l).indicator (· ^ n) := by
    intro n; funext μ; rw [indicator_nnreal_coe]; by_cases hμ : μ ∈ holds_for_small_eta η l <;> simp [hμ]
  have hpos : ∀ μ ∈ Set.uIcc (lo η l) (hi_expand η l), μ ≠ 0 := fun μ hμ => by
    rw [Set.uIcc_of_le hle] at hμ
    exact (hlo.trans_le hμ.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h0 := h_w_eq 0; simp only [pow_zero, one_mul] at h0
    rw [h0, integral_indicator_equals_interval_integral h]
    simp only [mul_one]
    rw [integral_inv_of_pos hlo (hlo.trans_le hle), log_ratio_expr, lo, hi_expand,
      mul_div_mul_left _ _ (by linarith [h.height_one_inv_le_two] : l ≠ 0)]
  · have h1 := h_w_eq 1; simp only [pow_one] at h1
    rw [h1, integral_indicator_equals_interval_integral h,
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun μ hμ =>
          inv_mul_cancel₀ (hpos μ hμ)]
    simp
  · rw [h_w_eq 2, integral_indicator_equals_interval_integral h,
      intervalIntegral.integral_congr (g := fun μ => μ) fun μ hμ => by
        simp only; field_simp [hpos μ hμ]]
    simp [integral_id]

theorem valid_params_probabilistic_independence_bounds.le_smul_product_mmf_pairing {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) (μ : ℝ) :
    (min_gap_nnreal η l μ : ℝ) ≤ η * l / 2 ∧ (0 < min_gap_nnreal η l μ ↔ μ ∈ holds_for_small_eta η l) := by
  have := h.eta_pos; have := h.height_one_inv_le_two
  refine ⟨?_, ?_⟩
  · rw [min_gap_nnreal, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 := min_le_left (hi_expand η l - μ) (2 * μ - 2 * lo η l)
    have h2 := min_le_right (hi_expand η l - μ) (2 * μ - 2 * lo η l)
    simp only [lo, hi_expand] at h1 h2 ⊢
    linarith
  · simp only [min_gap_nnreal, Real.toNNReal_pos, lt_min_iff, holds_for_small_eta, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem valid_params_probabilistic_independence_bounds.le_good_regime_parameter_bounds {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) : η / 2 ≤ log_ratio_expr η ∧ log_ratio_expr η ≤ η ∧ Real.exp
    (log_ratio_expr η) ≤ 1 + η := by
  have := h.eta_pos; have := h.eta_lt_quarter
  have hd : 0 < 1 - η / 4 := by linarith
  set x := (1 + η / 2) / (1 - η / 4) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x - 1 ≤ η := by
    rw [hx, div_sub_one hd.ne', div_le_iff₀ hd]; nlinarith
  have hx2 : η / 2 ≤ 1 - x⁻¹ := by
    rw [hx, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hx2.trans (Real.one_sub_inv_le_log_of_pos hx0),
    (Real.log_le_sub_one_of_pos hx0).trans hx1, ?_⟩
  rw [log_ratio_expr, Real.exp_log hx0]; linarith

private theorem exp_negative_integral_bound {a b c : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - a))) ≤ 1 / c ∧
      ∫ x in a..b, Real.exp (-(c * (b - x))) ≤ 1 / c := by
  have h1 := intervalIntegral.integral_comp_mul_sub (fun x => Real.exp (-x)) (a := a) (b := b)
    hc.ne' (c * a)
  have h2 := intervalIntegral.integral_comp_mul_sub Real.exp (a := a) (b := b) hc.ne' (c * b)
  have := mul_pos (inv_pos.2 hc) (Real.exp_pos (c * a - c * b))
  simp only [mul_sub, neg_sub] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_comp_neg, integral_exp, integral_exp]
  simp only [neg_sub, sub_self, neg_zero, Real.exp_zero, smul_eq_mul, one_div]
  constructor <;> nlinarith

theorem valid_params_probabilistic_independence_bounds.max_truncated_integral_bound {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in holds_for_small_eta η l, (max (l - ρ * min_gap_nnreal η l μ) 0) ^ 2 ∂inverse_measure_on_Ico p ≤ l ^ 2 / ρ := by
  have := h.eta_pos; have := h.eta_lt_quarter; have := h.height_one_inv_le_two
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le_upper
  have h_delta_bound_3 : 0 < ρ := by linarith
  have h_last_bound_4 : 0 < l := by linarith
  have exp_nilpotent_intertiner : ∀ a : ℝ, 0 ≤ a → (max (l - ρ * a) 0) ^ 2 ≤ l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
    intro a ha
    have h1 : max (l - ρ * a) 0 ≤ l * Real.exp (-(ρ / l * a)) := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-(ρ / l * a))
      have e : l * (-(ρ / l * a) + 1) = l - ρ * a := by field_simp; ring
      nlinarith
    calc (max (l - ρ * a) 0) ^ 2 ≤ (l * Real.exp (-(ρ / l * a))) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set c := 2 * ρ / l with hc
  have hc0 : 0 < c := by positivity
  have existence_special_eigenvector : ∀ μ ∈ Set.Icc (lo η l) (hi_expand η l), μ⁻¹ * (max (l - ρ * min_gap_nnreal η l μ) 0) ^ 2 ≤
      (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) + l ^ 2 * Real.exp
          (-(c * (hi_expand η l - μ)))) := by
    rintro μ ⟨h1, h2⟩
    have hψ : (min_gap_nnreal η l μ : ℝ) = min (hi_expand η l - μ) (2 * μ - 2 * lo η l) := by
      rw [min_gap_nnreal, Real.coe_toNNReal _ (le_min (by linarith) (by linarith))]
    have hq : (max (l - ρ * min_gap_nnreal η l μ) 0) ^ 2 ≤
        (max (l - ρ * (2 * (μ - lo η l))) 0) ^ 2 + (max (l - ρ * (hi_expand η l - μ)) 0) ^ 2 := by
      rw [hψ]
      rcases min_choice (hi_expand η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
      · nlinarith [sq_nonneg (max (l - ρ * (2 * (μ - lo η l))) 0)]
      · rw [show 2 * μ - 2 * lo η l = 2 * (μ - lo η l) by ring]
        nlinarith [sq_nonneg (max (l - ρ * (hi_expand η l - μ)) 0)]
    have e1 := exp_nilpotent_intertiner (2 * (μ - lo η l)) (by linarith)
    have e2 := exp_nilpotent_intertiner (hi_expand η l - μ) (by linarith)
    rw [show 2 * c * (μ - lo η l) = c * (2 * (μ - lo η l)) by ring]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hlo h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlo.le))
  have hcont : Continuous fun μ => (max (l - ρ * (min_gap_nnreal η l μ : ℝ)) 0) ^ 2 := by
    have : Continuous (min_gap_nnreal η l) := by unfold min_gap_nnreal; fun_prop
    fun_prop
  rw [← integral_indicator (show MeasurableSet (holds_for_small_eta η l) from measurableSet_Ioo),
    integral_indicator_equals_interval_integral h]
  calc ∫ μ in lo η l..hi_expand η l, μ⁻¹ * (max (l - ρ * min_gap_nnreal η l μ) 0) ^ 2
      ≤ ∫ μ in lo η l..hi_expand η l, (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) +
          l ^ 2 * Real.exp (-(c * (hi_expand η l - μ)))) := by
        apply intervalIntegral.integral_mono_on hle
        · apply ContinuousOn.intervalIntegrable
          exact ((continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hle] at hx; exact (hlo.trans_le hx.1).ne').mul hcont.continuousOn)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact existence_special_eigenvector
    _ = (lo η l)⁻¹ * l ^ 2 * ((∫ μ in lo η l..hi_expand η l, Real.exp (-(2 * c * (μ - lo η l)))) +
          ∫ μ in lo η l..hi_expand η l, Real.exp (-(c * (hi_expand η l - μ)))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ ≤ (lo η l)⁻¹ * l ^ 2 * (1 / (2 * c) + 1 / c) := by
        gcongr
        · exact (exp_negative_integral_bound (by positivity)).1
        · exact (exp_negative_integral_bound hc0).2
    _ ≤ l ^ 2 / ρ := by
        rw [hc]; simp only [lo]
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hd : 0 < 1 - η / 4 := by linarith
        have e : l ^ 2 / (l * (1 - η / 4)) * (1 / (2 * (2 * ρ / l)) + 1 / (2 * ρ / l)) =
            l ^ 2 / ρ * (3 / (4 * (1 - η / 4))) := by field_simp; ring
        rw [e]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by linarith)]; linarith

open lipschitz_homomorphism_fiber_function

private theorem sum_g_of_equals_g_of (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    (ω : NNReal) (g : NNReal → ℝ) (hg : g 0 = 0) : ∑ t, g (val_power_bound N s t ω) = g (limit_delta_constant_weight N ω) := by
  obtain ⟨h1, h2⟩ := lipschitz_homomorphism_fiber_function.characterization_lipschitz_homomorphism_fiber_function N s (jac_times_prod N ω s) (ω := ω) fun _ => rfl
  rw [Finset.sum_eq_single (jac_times_prod N ω s) (fun u _ hu => by rw [h2 u hu, hg]) (by simp), h1]

private theorem independent_of_basepoint (N : Finset (OnePoint (ZMod p))) (s s' : OnePoint (ZMod p))
    (γ : ℝ → NNReal) (μ : ℝ) :
    quadratic_form_energy_lipschitz_homomorphism_fiber_function (hom (lift_to_extended_index N) γ μ) (fun t => hom (val_power_bound N s t) γ μ) =
      quadratic_form_energy_lipschitz_homomorphism_fiber_function (hom (lift_to_extended_index N) γ μ) (fun t => hom (val_power_bound N s' t) γ μ) := by
  simp only [quadratic_form_energy_lipschitz_homomorphism_fiber_function]
  congr 1
  have key := fun s₀ => sum_g_of_equals_g_of N s₀ (γ μ / μ.toNNReal)
    (fun x => 2 * (((μ.toNNReal * x : NNReal) : ℝ) * hom (lift_to_extended_index N) γ μ) +
      ((μ.toNNReal * x : NNReal) : ℝ) * (μ.toNNReal * x : NNReal)) (by simp)
  exact (key s).trans (key s').symm

private theorem valid_params_probabilistic_independence_bounds.mu_times_upper_bound {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {ω : ℝ≥0}
    (hω : μ * ω = l) (holds_for_small_eta : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    μ * limit_delta_constant_weight (small_primes_finset p) ω ≤ 4 * lo η l - 3 * l := by
  have prime_bound_3 := h.prime_bound_3
  have eta_pos := h.eta_pos
  have eta_lt_quarter := h.eta_lt_quarter
  have lo_bound := h.lo_bound
  have hip := h.hip
  have complement_identity_step_function_integral_and_exponential_bounds : lo η l = l * (1 - η / 4) := rfl
  have integral_equals_lower_bound_times_exp : hi_expand η l = l * (1 + η / 2) := rfl
  have p_ge_seven : (7 : ℝ) ≤ p := by exact_mod_cast prime_bound_3
  have μ1 := hμ.1
  have h_mu_snd := hμ.2
  have l1 : 1 ≤ l := by
    rw [complement_identity_step_function_integral_and_exponential_bounds] at lo_bound
    by_contra c
    push_neg at c
    nlinarith
  have omega_ne_zero_x : (0 : ℝ) < ω := by
    by_contra c
    push_neg at c
    nlinarith [ω.coe_nonneg]
  have lp : l ≤ p := by rw [integral_equals_lower_bound_times_exp] at hip; nlinarith
  have d0 := (limit_delta_constant_weight (small_primes_finset p) ω).coe_nonneg
  have h_weight_bound_4 : 5 * (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) ≤ 3 * ω → μ * limit_delta_constant_weight (small_primes_finset p) ω ≤ 4 * lo η l - 3 * l := by
    intro h5
    have : 5 * (μ * limit_delta_constant_weight (small_primes_finset p) ω) ≤ 3 * l := by nlinarith
    rw [complement_identity_step_function_integral_and_exponential_bounds]
    nlinarith
  have mul : ∀ ν : ℝ≥0, (limit_delta_constant_weight (small_primes_finset p) ((p : ℝ≥0) * ν) : ℝ) = p * limit_delta_constant_weight (small_primes_finset p) ν := by
    intro ν
    have e : limit_delta_constant_weight (small_primes_finset p) ((p : ℝ≥0) * ν) = (p : ℝ≥0) * limit_delta_constant_weight (small_primes_finset p) ν := (density_scaling (small_primes_finset p) fun _ => ν).1
    rw [e, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases a : 2 < p * (ω : ℝ) ∧ 2 * (ω : ℝ) ≤ p
  · exact h_weight_bound_4 (lipschitz_homomorphism_fiber_function.weight_bound_outside_mid_range prime_bound_3 a.1 a.2 holds_for_small_eta)
  rcases not_and_or.1 a with b | c
  ·
    push_neg at b
    have e := mul ω
    have hν : (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) = p * ω := by rw [NNReal.coe_mul, NNReal.coe_natCast]
    by_cases h_p_omega_range : 2 < 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) ∧ 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) < 4
    · have w := (lipschitz_homomorphism_fiber_function.weight_formula_mid_range prime_bound_3 h_p_omega_range.1 h_p_omega_range.2 (6 : ZMod p)).1
      have h_weight_bound_6 : (p : ℝ) * limit_delta_constant_weight (small_primes_finset p) ω ≤ 4 - 3 * (p * ω) := by
        rw [← e, w, hν]
        exact min_le_right _ _
      have h1 : (p : ℝ) * (μ * limit_delta_constant_weight (small_primes_finset p) ω) ≤ 4 * μ - 3 * p * l := by
        have := mul_le_mul_of_nonneg_left h_weight_bound_6 (by linarith : (0 : ℝ) ≤ μ)
        have e2 : μ * (4 - 3 * (p * ω)) = 4 * μ - 3 * p * (μ * ω) := by ring
        rw [e2, hω] at this
        linarith
      have h2 : (p : ℝ) * (μ * limit_delta_constant_weight (small_primes_finset p) ω) < p * (4 - 3 * l) := by nlinarith
      have h3 : μ * limit_delta_constant_weight (small_primes_finset p) ω < 4 - 3 * l := lt_of_mul_lt_mul_left h2 (by linarith)
      linarith
    · have h5 := lipschitz_homomorphism_fiber_function.weight_bound_outside_mid_range prime_bound_3 (ω := (p : ℝ≥0) * ω) (by rw [hν]; nlinarith)
        (by rw [hν]; nlinarith) h_p_omega_range
      rw [e, hν] at h5
      apply h_weight_bound_4
      nlinarith
  ·
    push_neg at c
    have hp0 : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast (by omega : 0 < p)
    set ν : ℝ≥0 := ω / (p : ℝ≥0) with delta_ratio_def
    have p_mul_nu_eq_omega : (p : ℝ≥0) * ν = ω := by rw [delta_ratio_def]; exact mul_div_cancel₀ ω hp0.ne'
    have h_nu_prop : (p : ℝ) * ν = ω := by rw [← p_mul_nu_eq_omega, NNReal.coe_mul, NNReal.coe_natCast]
    have e := mul ν
    rw [p_mul_nu_eq_omega] at e
    by_cases h_p_omega_range : 2 < 3 * (ν : ℝ) ∧ 3 * (ν : ℝ) < 4
    · have w := (lipschitz_homomorphism_fiber_function.weight_formula_mid_range prime_bound_3 h_p_omega_range.1 h_p_omega_range.2 (6 : ZMod p)).1
      have phi_le_psi_of_neg_shift : (limit_delta_constant_weight (small_primes_finset p) ν : ℝ) ≤ 3 * ν - 2 := by rw [w]; exact min_le_left _ _
      have : μ * limit_delta_constant_weight (small_primes_finset p) ω ≤ 3 * l - 2 * μ * p := by
        rw [e]
        calc μ * (p * (limit_delta_constant_weight (small_primes_finset p) ν : ℝ)) = (μ * p) * limit_delta_constant_weight (small_primes_finset p) ν := by ring
          _ ≤ (μ * p) * (3 * ν - 2) := mul_le_mul_of_nonneg_left phi_le_psi_of_neg_shift (by nlinarith)
          _ = 3 * (μ * (p * ν)) - 2 * μ * p := by ring
          _ = 3 * l - 2 * μ * p := by rw [h_nu_prop, hω]
      rw [complement_identity_step_function_integral_and_exponential_bounds]
      rw [integral_equals_lower_bound_times_exp] at hip
      nlinarith
    · have h5 := lipschitz_homomorphism_fiber_function.weight_bound_outside_mid_range prime_bound_3 (ω := ν) (by nlinarith) (by nlinarith) h_p_omega_range
      apply h_weight_bound_4
      rw [e]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
      nlinarith

private theorem hom_decomposition_identity {η l : ℝ} (hP : valid_params_probabilistic_independence_bounds p η l) {μ : ℝ}
    (hμ : μ ∈ Set.Ico 1 (p : ℝ)) :
    hom (lift_to_extended_index (small_primes_finset p)) (fun _ => l.toNNReal) μ +
        hom (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ ≤ scaled_length η l ∧
      hom (lift_to_extended_index (small_primes_finset p)) (fun _ => l.toNNReal) μ +
          hom (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal)
              μ - scaled_length η l =
        min_gap_nnreal η l μ ∧
      ((hom (lift_to_extended_index (small_primes_finset p)) (fun _ => l.toNNReal) μ +
          hom (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) +
        ((hom (lift_to_extended_index (small_primes_finset p)) (fun _ => l.toNNReal) μ +
          hom (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) =
        3 * l := by
  have h_nonneg_3 := hP.prime_bound_3
  have h_cc_nonzero := hP.eta_pos
  have h_extra_58 := hP.eta_lt_quarter
  have l_ne_one := hP.height_one_inv_le_two
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  set ω : NNReal := l.toNNReal / μ.toNNReal with h_omega_def
  have hw : μ * (ω : ℝ) = l := by
    rw [h_omega_def, NNReal.coe_div, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hμ0.le]
    field_simp
  have hx : (hom (lift_to_extended_index (small_primes_finset p)) (fun _ => l.toNNReal) μ : ℝ) =
      μ * ((3 * ω - limit_delta_constant_weight (small_primes_finset p) ω) / 2) := by
    rw [lipschitz_homomorphism_fiber_function.hom_coe_real hμ0.le, lipschitz_homomorphism_fiber_function.half_deficit_coeq, lipschitz_homomorphism_fiber_function.special_set_card_three_modular_pair_constructions_3 h_nonneg_3]
    push_cast
    rfl
  have hg : ∀ u, (hom (val_power_bound (small_primes_finset p) (OnePoint.some 6) u) (fun _ => l.toNNReal) μ : ℝ) =
      μ * val_power_bound (small_primes_finset p) (OnePoint.some 6) u ω := fun _ => lipschitz_homomorphism_fiber_function.hom_coe_real hμ0.le
  have hab : (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) +
      val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 2) ω = limit_delta_constant_weight (small_primes_finset p) ω := by
    exact_mod_cast (lipschitz_homomorphism_fiber_function.weight_sum_and_vanishing h_nonneg_3 ω).1
  have hθ : ((scaled_length η l : NNReal) : ℝ) = l * (2 - η / 2) :=
    Real.coe_toNNReal _ (by nlinarith)
  have witt_vector_log_bound : l * η ≤ l / 4 := by nlinarith
  have hD0 := (limit_delta_constant_weight (small_primes_finset p) ω).2
  have ha0 := (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 6) ω).2
  have corollary_Q := (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 2) ω).2
  have h_d_zero_one : 0 ≤ μ * (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) := mul_nonneg hμ0.le hD0
  have mu_factor : μ * (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 2) ω : ℝ) ≤ μ * limit_delta_constant_weight (small_primes_finset p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have h_valuation_eq_2 : μ * (val_power_bound (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) ≤ μ * limit_delta_constant_weight (small_primes_finset p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, NNReal.coe_sub_def, min_gap_nnreal, Real.coe_toNNReal']
  simp only [NNReal.coe_add, hx, hg, hθ, hi_expand, lo]
  refine (and_assoc.mp ⟨?_, by linear_combination 3 * hw + μ * hab⟩)
  by_cases h_ball_bound_2 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · obtain ⟨hD, h_z_eval⟩ := lipschitz_homomorphism_fiber_function.weight_formula_mid_range h_nonneg_3 h_ball_bound_2.1 h_ball_bound_2.2 (OnePoint.some 6)
    obtain ⟨h_iterate_bound_6, h_lambda_shrink⟩ := lipschitz_homomorphism_fiber_function.characterization_lipschitz_homomorphism_fiber_function (small_primes_finset p) (OnePoint.some 6) (OnePoint.some 6)
      (ω := ω) fun _ => h_z_eval
    have hE : μ * (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [hD, mul_min_of_nonneg _ _ hμ0.le, show μ * (3 * (ω : ℝ) - 2) = 3 * l - 2 * μ by
        linear_combination 3 * hw, show μ * (4 - 3 * (ω : ℝ)) = 4 * μ - 3 * l by
        linear_combination -3 * hw]
    rw [h_iterate_bound_6, h_lambda_shrink _ (lipschitz_homomorphism_fiber_function.six_ne_two_zmod_onepoint h_nonneg_3).symm, NNReal.coe_zero, mul_zero, add_zero]
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total l μ with h | h
    · rw [min_eq_left (by linarith)] at hE
      rw [min_eq_left (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
    · rw [min_eq_right (by linarith)] at hE
      rw [min_eq_right (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
  · have h5 : μ * (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) ≤ 4 * (l * (1 - η / 4)) - 3 * l := by
      simpa only [lo] using valid_params_probabilistic_independence_bounds.mu_times_upper_bound hP hμ hw h_ball_bound_2
    refine ⟨by linarith, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right]
    rcases not_and_or.mp h_ball_bound_2 with h | h
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_left _ _).trans (by linarith)
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_right _ _).trans (by linarith)

private theorem hom_and_evaluation {γ : ℝ → NNReal}
    {μ : ℝ} (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) (hμ : 1 ≤ μ)
    (h_j_bound_2 : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (lift_to_extended_index N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (val_power_bound N s u) γ μ = 0) ∧
      hom (lift_to_extended_index N) γ μ + hom (val_power_bound N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  by_cases h0 : γ μ = 0
  · have hb := lipschitz_homomorphism_fiber_function.lipschitz_at_zero.vanishing_val_implies_zero (lipschitz_homomorphism_fiber_function.half_deficit_satisfies_property N) h0
    refine ⟨by simp [hb, h0], fun u _ =>
      lipschitz_homomorphism_fiber_function.lipschitz_at_zero.vanishing_val_implies_zero (lipschitz_homomorphism_fiber_function.satisfies_property_lipschitz_homomorphism_fiber_function N s u) h0, ?_⟩
    simp [hb, h0, lipschitz_homomorphism_fiber_function.lipschitz_at_zero.vanishing_val_implies_zero (lipschitz_homomorphism_fiber_function.satisfies_property_lipschitz_homomorphism_fiber_function N s s) h0]
  obtain ⟨diag_conjugator_low_eigenvalue, h_pow_bound_14⟩ := h_j_bound_2.resolve_left h0
  have hm : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal _ (by linarith)
  have hω : ((γ μ / μ.toNNReal : NNReal) : ℝ) * μ = γ μ := by
    rw [NNReal.coe_div, hm, div_mul_cancel₀ _ (by linarith)]
  have h1 : 2 ≤ (N.card : ℝ) * ((γ μ / μ.toNNReal : NNReal) : ℝ) := by
    rw [NNReal.coe_div, hm, mul_div_assoc', le_div_iff₀ (by linarith)]
    exact diag_conjugator_low_eigenvalue
  have h2 : γ μ / μ.toNNReal ≤ 1 :=
    div_le_one_of_le₀ (by rw [← NNReal.coe_le_coe, hm]; exact h_pow_bound_14) (by positivity)
  obtain ⟨hd, h_z_eval⟩ := formula_large_card N _ h1 h2
  obtain ⟨hgs, hgu⟩ := lipschitz_homomorphism_fiber_function.characterization_lipschitz_homomorphism_fiber_function N s s fun h => by rw [h_z_eval h]; rfl
  have hle : limit_delta_constant_weight N (γ μ / μ.toNNReal) ≤ N.card * (γ μ / μ.toNNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]; linarith
  have hbase : lift_to_extended_index N (γ μ / μ.toNNReal) = 1 := by
    apply NNReal.eq
    rw [lift_to_extended_index, NNReal.coe_div, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_natCast, hd,
      NNReal.coe_one, NNReal.coe_two]
    ring
  refine ⟨by simp [hom, hbase, h0], fun u hu => by simp [hom, hgu u hu], ?_⟩
  have mem_support_sum : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hm]; linarith
  apply NNReal.eq
  rw [hom, hom, hbase, hgs, NNReal.coe_sub mem_support_sum, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, hd, hm]
  linear_combination (N.card : ℝ) * hω



namespace admissible_data_probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds

variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) {d d' : finsupp_zmod_p p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)

include hd hγ

theorem convolution_split_over_finset (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.is_orthogonal_to_span (y v)) (s) :
    fibonacci_map_zmod_p p N (fun v => B.F γ (one_point_linear_evaluation p d d' v) ⊞₂ y v) s = fibonacci_map_zmod_p p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s
        ⊞₂ fibonacci_map_zmod_p p N y s ∧
    fin_sum_inclusion (fibonacci_map_zmod_p p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s) (fibonacci_map_zmod_p p N y s) = 0 := by
  obtain ⟨B', -, h_frame_cond, h_linear_map⟩ := lipschitz_homomorphism_fiber_function.exists_valid_set_orthogonality B hd
  have hy' : ∀ v ∈ N, B'.is_orthogonal_to_span (y v) := fun v boolean_component_weight => h_frame_cond _ (hy v boolean_component_weight)
  simp only [h_linear_map γ hγ]
  refine ⟨lipschitz_homomorphism_fiber_function.predicate_holds_for_all_valid_gamma B' N s hy' hγ |>.trans ?_, ?_⟩
  · rw [lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' N s hγ]
  · rw [lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' N s hγ, normed_smul_metric_space.hermitian_trace_form_symmetric]
    exact lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations.field_annihilates_dual B' (lipschitz_homomorphism_fiber_function.field_holds_lipschitz_homomorphism_fiber_function N s hγ)
      ((admissible_data_probabilistic_independence_bounds.orthogonal_set_is_nonempty B').fib N y s hy')

theorem additive_in_gamma_fourier_mellin_transform {γ' : ℝ → ℝ≥0} (hγ' : measurable_bdd_above_on_Ico p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    fibonacci_map_zmod_p p N (fun v => B.F (γ + γ') (one_point_linear_evaluation p d d' v)) s =
      fibonacci_map_zmod_p p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s ⊞₂ fibonacci_map_zmod_p p N
          (fun v => B.F γ' (one_point_linear_evaluation p d d' v)) s := by
  obtain ⟨B', -, -, h_linear_map⟩ := lipschitz_homomorphism_fiber_function.exists_valid_set_orthogonality B hd
  simp only [h_linear_map _ hγ, h_linear_map _ hγ', h_linear_map _ (hγ.add hγ')]
  rw [lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' N s hγ, lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' N s hγ',
    lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' N s (hγ.add hγ')]
  exact lipschitz_homomorphism_fiber_function.field_additive_split B' N s hγ hγ' h0

theorem split_into_two_components (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    fibonacci_map_zmod_p p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (one_point_linear_evaluation p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (one_point_linear_evaluation p d d' t) := by
  obtain ⟨B', -, -, hB'⟩ := lipschitz_homomorphism_fiber_function.exists_valid_set_orthogonality B hd
  have hw := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) =>
    hom_and_evaluation N s hμ.1 (h μ hμ)
  have discrete_gaussian_lattice := lipschitz_homomorphism_fiber_function.dual_basis_linear_independent_lipschitz_homomorphism_fiber_function (p := p) hst
  have hbase := lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 (lipschitz_homomorphism_fiber_function.half_deficit_satisfies_property N) hγ
  have sieve_nonzero_cond := fun u =>
    lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 (lipschitz_homomorphism_fiber_function.satisfies_property_lipschitz_homomorphism_fiber_function N s u) hγ
  have hk : measurable_bdd_above_on_Ico p fun μ => (N.card : ℝ≥0) * γ μ - μ.toNNReal :=
    (hγ.smul _).sub_2 measurable_real_toNNReal
  have hi1 : measurable_bdd_above_on_Ico p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    measurable_bdd_above_on_Ico.identity_is_polynomial_growth.pred_dom_indicator ((measurableSet_singleton 0).preimage hγ.1).compl
  rw [show (fun v => B.F γ (one_point_linear_evaluation p d d' v)) = lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B' γ from funext (hB' γ hγ),
    lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' N s hγ, lipschitz_homomorphism_fiber_function.Z_F_family,
    lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations.field_decomposition_vanishing_sites B' (lipschitz_homomorphism_fiber_function.field_holds_lipschitz_homomorphism_fiber_function N s hγ) hst
      fun u hus _ μ hμ => (hw μ hμ).2.1 u hus,
    hB' _ (hk) s, hB' _ (hi1) t]
  congr 1
  · refine lipschitz_homomorphism_fiber_function.B_F_congr_on_Ico B' (hbase.add (sieve_nonzero_cond s)) (hk)
      (discrete_gaussian_lattice.ne_zero 0) ?_
    exact fun μ hμ => (hw μ hμ).2.2
  · refine lipschitz_homomorphism_fiber_function.B_F_congr_on_Ico B' (hbase.add (sieve_nonzero_cond t)) (hi1)
      (discrete_gaussian_lattice.ne_zero 1) ?_
    intro μ hμ
    simp [(hw μ hμ).1, (hw μ hμ).2.1 t hst.symm]

end admissible_data_probabilistic_independence_bounds

theorem existence_of_quadratic_form_Q (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, measurable_bdd_above_on_Ico p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : finite_strict_complete_distance.{0} (positive_valuation_set p)) (B : admissible_data_probabilistic_independence_bounds p M) (d d' : finsupp_zmod_p p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, measurable_bdd_above_on_Ico p γ → ∀ s, p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ => lipschitz_homomorphism_fiber_function.quadratic_form_energy_lipschitz_homomorphism_fiber_function (lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.lift_to_extended_index N) (fun _ => τ) μ)
    (fun t => lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.val_power_bound N OnePoint.infty t) (fun _ => τ) μ), fun
        μ => ?_, ?_, ?_⟩
  · simp [quadratic_form_energy_lipschitz_homomorphism_fiber_function, (half_deficit_satisfies_property N).vanishing_val_implies_zero (γ := fun _ => 0) (μ := μ) rfl,
      fun t => (satisfies_property_lipschitz_homomorphism_fiber_function N OnePoint.infty t).vanishing_val_implies_zero (γ := fun _ => 0) (μ := μ) rfl]
  · intro γ hγ m hm hm0
    exact lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations.quadratic_form_integrable_field_decomposition_admissible_set_3 (lipschitz_homomorphism_fiber_function.field_holds_lipschitz_homomorphism_fiber_function N OnePoint.infty hγ) hm0
  · intro M B d d' hd γ hγ s
    obtain ⟨B', hm, -, h_linear_map⟩ := lipschitz_homomorphism_fiber_function.exists_valid_set_orthogonality B hd
    simp only [h_linear_map γ hγ]
    rw [lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' N s hγ, lipschitz_homomorphism_fiber_function.Z_F_family,
      lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations.field_squared_norm_integral B' (lipschitz_homomorphism_fiber_function.field_holds_lipschitz_homomorphism_fiber_function N s hγ), hm]
    exact integral_congr_ae (ae_of_all _ fun μ => independent_of_basepoint N s OnePoint.infty γ μ)

theorem existence_of_gamma_split_for {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) : ∃ modular_pair_construction h_pair_function : ℝ → ℝ≥0, measurable_bdd_above_on_Ico p modular_pair_construction
    ∧ measurable_bdd_above_on_Ico p h_pair_function ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_pair_function μ ≤ scaled_length η l ∧ modular_pair_construction μ - scaled_length η l = min_gap_nnreal η l μ ∧
        (modular_pair_construction μ + h_pair_function μ : ℝ) = 3 * l) ∧
    ∀ (M : finite_strict_complete_distance.{0} (positive_valuation_set p)) (B : admissible_data_probabilistic_independence_bounds p M) (d d' : finsupp_zmod_p p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        fibonacci_map_zmod_p p (small_primes_finset p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (one_point_linear_evaluation p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator modular_pair_construction) (one_point_linear_evaluation p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_pair_function)
              (one_point_linear_evaluation p d d' (2 : ZMod p)) := by
  have h_nonneg_3 := h.prime_bound_3
  have hb := lipschitz_homomorphism_fiber_function.half_deficit_satisfies_property (small_primes_finset p)
  have hg := lipschitz_homomorphism_fiber_function.satisfies_property_lipschitz_homomorphism_fiber_function (small_primes_finset p) (OnePoint.some 6)
  have hc := measurable_bdd_above_on_Ico.const (p := p) l.toNNReal
  have w_nonneg_product := (lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 hb hc).add
    (lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 (hg (OnePoint.some 6)) hc)
  have hp2 := (lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 hb hc).add
    (lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_preserves_property_hom_lipschitz_continuity_properties_3 (hg (OnePoint.some 2)) hc)
  refine ⟨_, _, w_nonneg_product, hp2, fun μ hμ => hom_decomposition_identity h hμ, ?_⟩
  intro M B d d' hd S hS
  obtain ⟨B', -, -, h_linear_map⟩ := lipschitz_homomorphism_fiber_function.exists_valid_set_orthogonality B hd
  have imag_lower_bound := hc.pred_dom_indicator hS
  simp only [h_linear_map _ imag_lower_bound, h_linear_map _ (w_nonneg_product.pred_dom_indicator hS), h_linear_map _ (hp2.pred_dom_indicator hS)]
  rw [lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation B' _ _ imag_lower_bound, lipschitz_homomorphism_fiber_function.Z_F_family, lipschitz_homomorphism_fiber_function.parameter_constraints_modular_lift_approximations.field_decomposition_vanishing_sites B'
    (lipschitz_homomorphism_fiber_function.field_holds_lipschitz_homomorphism_fiber_function _ _ imag_lower_bound) (lipschitz_homomorphism_fiber_function.six_ne_two_zmod_onepoint h_nonneg_3) fun u reduction_coordinate_height_dichotomy h2 μ _ => by
      simp only [lipschitz_homomorphism_fiber_function.hom, ((lipschitz_homomorphism_fiber_function.weight_sum_and_vanishing h_nonneg_3 _).2 u reduction_coordinate_height_dichotomy h2), mul_zero]]
  simp only [lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_commutes_indicator hb, lipschitz_homomorphism_fiber_function.lipschitz_at_zero.hom_commutes_indicator (hg _),
    Set.indicator_add']

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
