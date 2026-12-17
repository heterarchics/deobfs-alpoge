module

public import Proofs.entropy_fiber_height
public import Proofs.convolution_scaling_limits_2
public import Proofs.gaussian_call_price_limits

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

section iterate_next
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : weighted_family A} (n : ℕ) {h : ℝ}

theorem shifted_function_lower_bound (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (iterated_perturbation_config (1 + h) c n).flat_energy F - (1 + h + 7 * c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) * Real.log (n + 1) -
      n * (computable_pair_computable_function_closure_5_2 (1 + h) (weighted_family.delta_family A) c).flat_energy F ≤
    (computable_pair_computable_function_closure_5_2 1 ((tree_product_construction c n 1 h).up (-(tree_product_construction c n 1 h).modified_energy_functional F)) (weighted_family.delta_family A)).flat_energy F := by
  have h2 := height_bound_of_construction F c n zero_le_one hh hc
  have h3 := height_comparison_inequality_indexed_norm_entropy_fiber F c n zero_le_one hh hc le_rfl
  rw [convolution_up_shift_additive, iterated_perturbation_config]
  linarith

theorem shifted_function_upper_bound (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (computable_pair_computable_function_closure_5_2 1 ((tree_product_construction c n 1 h).up (-(tree_product_construction c n 1 h).modified_energy_functional F)) (c.loc_scale (h / (1 + h)))).flat_energy F ≤
      (n + h / (1 + h)) * (computable_pair_computable_function_closure_5_2 (1 + h) (weighted_family.delta_family A) c).flat_energy F +
      (computable_pair_computable_function_closure_5_2 (1 + h) (weighted_family.delta_family A) (c.loc_scale 0)).flat_energy F / (1 + h) - (iterated_perturbation_config (1 + h) c n).flat_energy F +
      (1 + 7 * (1 + h / (1 + h)) * c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) * Real.log (n + 1) := by
  have h1 := convolution_subadditivity F 1 (nonvanishing_of_t_component c n hc unit_T_nonzero 1 (δ := 1) (h := h)) unit_T_nonzero
    (nonvanishing_of_t_component c n hc unit_T_nonzero 0)
  have h3 := height_comparison_inequality_indexed_norm_entropy_fiber F c n zero_le_one hh hc le_rfl
  have h4 := convex_combination_height_bound F c n one_pos hh hc le_rfl
  rw [convolution_canonical_zero F zero_le_one] at h1
  rw [convolution_up_shift_additive, iterated_perturbation_config]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (computable_pair_computable_function_closure_5_2 (1 + h) (weighted_family.delta_family A) c).flat_energy F
  set P₀ := (computable_pair_computable_function_closure_5_2 (1 + h) (weighted_family.delta_family A) (c.loc_scale 0)).flat_energy F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz * ν := by
    field_simp
    ring
  linarith
end iterate_next

def quadratic_exponent_expr (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def le_of_le_default (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (quadratic_exponent_expr σ b Ξ) / Ξ⌋₊

theorem quadratic_exponent_tendsto_atTop {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (quadratic_exponent_expr σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [quadratic_exponent_expr]
  ring

theorem tendsto_ratio_exp_at_top_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((le_of_le_default σ b Ξ : ℝ) + 1) / Real.exp (quadratic_exponent_expr σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (quadratic_exponent_tendsto_atTop hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (le_of_le_default σ b Ξ : ℝ) ≤ Real.exp (quadratic_exponent_expr σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem log_bound_inequality_convolution_scaling_limits (σ b : ℝ) {Ξ : ℕ} (h_stabilizer_3 : 0 < Ξ) : quadratic_exponent_expr σ b Ξ - Real.log Ξ ≤ Real.log (le_of_le_default σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (quadratic_exponent_expr σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset Nat_index_type} {x : path_2 Nat_index_type} {b ε : ℝ}

abbrev scaled_eval_point_definition (I : Finset Nat_index_type) (x : path_2 Nat_index_type) (ε : ℝ) (Ξ j : ℕ) : weighted_family (evaluation_continuity_factorization I j) :=
  (canonical_energy_state I j x).loc_scale ((1 + ε) * Ξ)

theorem decomposition_convolution_scaling_limits_2 (Ξ j : ℕ) : T_inequality_via_sum_indices F I x b ε Ξ j = (tree_product_construction (scaled_eval_point_definition I x ε Ξ j) (le_of_le_default (indexed_norm I x) b Ξ) 1 ε).up
    (-(tree_product_construction (scaled_eval_point_definition I x ε Ξ j) (le_of_le_default (indexed_norm I x) b Ξ) 1 ε).modified_energy_functional F) := by
  rw [scaled_eval_point_definition, mul_comm]
  rfl

theorem tendsto_zero_convolution_scaling_limits (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (scaled_eval_point_definition I x ε Ξ j).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) preserved_under_map_commutation_under_algebra_map (𝓝 0) :=
  (tendsto_to_zero_convolution_scaling_limits I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.diophantine_approximation_main_2) (hx : x.exact_normal_structure) (hσ : 0 < indexed_norm I x) (ratio_le_sum_cross : asymptotic_moment_conditions F I x) (hε : 0 < ε)
include hF hx hσ ratio_le_sum_cross hε

theorem lower_bound_log_expression {ϑ : ℝ} (h0 : 0 < ϑ) (h_threshold_pos : ϑ < 1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ),
      (1 + ε) * (Real.log (le_of_le_default (indexed_norm I x) b Ξ + 1) + le_of_le_default (indexed_norm I x) b Ξ * (Ξ ^ 2 * indexed_norm I x ^ 2 / 2) + Real.log ϑ) ≤
        (iterated_perturbation_config (1 + ε) (scaled_eval_point_definition I x ε Ξ j) (le_of_le_default (indexed_norm I x) b Ξ)).flat_energy F := by
  have hl : 0 < 1 + ε := by positivity
  have log_height_division_bound := tendsto_ratio_exp_at_top_zero hσ b
  have hlim := (scaled_call_price_limit (indexed_norm I x) b).sub log_height_division_bound
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt h_threshold_pos, log_height_division_bound.eventually_le_const one_pos] with Ξ h1 h2
  have hT := general_limit hF hx ratio_le_sum_cross hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, exp_nilpotent_intertiner⟩ := iterated_config_limit_bound F preserved_under_map_commutation_under_algebra_map (nonempty_eventually I) hl (tendsto_zero_convolution_scaling_limits hε.le Ξ)
    (exponential_limit hF hx ratio_le_sum_cross hl Ξ.cast_nonneg) hT (le_of_le_default (indexed_norm I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * indexed_norm I x ^ 2 / 2) = Real.exp (quadratic_exponent_expr (indexed_norm I x) b Ξ) := by
    rw [← Real.exp_add, quadratic_exponent_expr, neg_add_eq_sub]
  have ideal_restriction_norm_bound := algebraic_lower_bound_for_N (ge_of_tendsto' hT fun _ => flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) exp_nilpotent_intertiner
  rw [hQ] at ideal_restriction_norm_bound
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le ideal_restriction_norm_bound
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have kernel_nonzero : (iterated_perturbation_config (1 + ε) (scaled_eval_point_definition I x ε Ξ j) (le_of_le_default (indexed_norm I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [flat_instance_indexed_norm_entropy_fiber.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [ex_equals_exp_ratio F kernel_nonzero] at hj
  have nonvanishing_log_representation := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at nonvanishing_log_representation

theorem eventual_lower_bound_m {ϑ m : ℝ} (h0 : 0 < ϑ) (h_threshold_pos : ϑ < 1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ), m ≤ (computable_pair_computable_function_closure_5_2 1 (T_inequality_via_sum_indices F I x b ε Ξ j) (weighted_family.delta_family _)).flat_energy F := by
  filter_upwards [lower_bound_log_expression hF hx hσ ratio_le_sum_cross hε h0 h_threshold_pos] with Ξ h_stabilizer_3
  set n := le_of_le_default (indexed_norm I x) b Ξ
  have hP := scaled_limit hF hx ratio_le_sum_cross (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * indexed_norm I x ^ 2 / 2
  have hlim := (((((tendsto_zero_convolution_scaling_limits (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [h_stabilizer_3, nonempty_eventually I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := shifted_function_lower_bound F n hε.le (c := scaled_eval_point_definition I x ε Ξ j) (exists_nonzero_component_convolution_scaling_limits x)
  rw [decomposition_convolution_scaling_limits_2]
  linarith

theorem eventual_upper_bound_linear_log : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ),
    (computable_pair_computable_function_closure_5_2 1 (T_inequality_via_sum_indices F I x b ε Ξ j) ((canonical_energy_state I j x).loc_scale (ε * Ξ))).flat_energy F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, h_threshold_pos⟩ := exists_between (sub_pos.2 (lt_one_convolution_scaling_limits_2 hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [lower_bound_log_expression hF hx hσ ratio_le_sum_cross hε h0 h_threshold_pos, eventually_gt_atTop 0] with Ξ h_stabilizer_3 hpos
  have hν := mul_le_mul_of_nonneg_left (log_bound_inequality_convolution_scaling_limits (indexed_norm I x) b hpos) hε.le
  rw [quadratic_exponent_expr] at hν
  set n := le_of_le_default (indexed_norm I x) b Ξ
  have hP := scaled_limit hF hx ratio_le_sum_cross hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * indexed_norm I x ^ 2 / 2
  have hP₀ := scaled_limit hF hx ratio_le_sum_cross hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((tendsto_zero_convolution_scaling_limits (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [h_stabilizer_3, nonempty_eventually I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := shifted_function_upper_bound F n hε.le (c := scaled_eval_point_definition I x ε Ξ j) (exists_nonzero_component_convolution_scaling_limits x)
  have h_frac_simplify : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [scale_scale_mul, scale_scale_mul, h_frac_simplify, zero_mul] at h4
  rw [mul_zero] at h3
  rw [decomposition_convolution_scaling_limits_2]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
