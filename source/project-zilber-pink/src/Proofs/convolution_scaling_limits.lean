module

public import Proofs.complexity_approx_bound
public import Proofs.balanced_partition_energy_limits
public import Proofs.gaussian_call_price_limits

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

section iterate_next
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : weighted_family A} (n : ℕ) {h : ℝ}

theorem entropy_bound_lower_convolution_scaling_limits (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (iterated_perturbation_config (1 + h) c n).int_to_real_add_hom F - (1 + h + 7 * c.max_distance) * Real.log (n + 1) -
      n * (pair_height_add (1 + h) (weighted_family.pair_bounded A) c).int_to_real_add_hom F ≤
    (pair_height_add 1 ((tree_product_construction c n 1 h).up (-(tree_product_construction c n 1 h).power_param F)) (weighted_family.pair_bounded A)).int_to_real_add_hom F := by
  have h1 := recursive_complexity_inequality F c n zero_le_one hh hc le_rfl
  have h2 := complexity_bound_indexed_norm_entropy_fiber F c n zero_le_one hh hc
  rw [flow_shift_additive, iterated_perturbation_config]
  linarith

theorem entropy_bound_upper_convolution_scaling_limits (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (pair_height_add 1 ((tree_product_construction c n 1 h).up (-(tree_product_construction c n 1 h).power_param F)) (c.scaling (h / (1 + h)))).int_to_real_add_hom F ≤
      (n + h / (1 + h)) * (pair_height_add (1 + h) (weighted_family.pair_bounded A) c).int_to_real_add_hom F +
      (pair_height_add (1 + h) (weighted_family.pair_bounded A) (c.scaling 0)).int_to_real_add_hom F / (1 + h) - (iterated_perturbation_config (1 + h) c n).int_to_real_add_hom F +
      (1 + 7 * (1 + h / (1 + h)) * c.max_distance) * Real.log (n + 1) := by
  have hp : ∃ ω, (weighted_family.pair_bounded A).T ω ≠ 0 :=
    ⟨Classical.arbitrary A, fun e => by
      have := congrFun e fun _ => Classical.arbitrary A
      simp [weighted_family.pair_bounded] at this
      exact one_ne_zero this⟩
  have h1 := recursive_complexity_inequality F c n zero_le_one hh hc le_rfl
  have h2 := flow_F_subadditivity F 1 (approx_nonzero_transform c n (δ := 1) (h := h) hc hp 1) hp
    (approx_nonzero_transform c n hc hp 0)
  have h3 := convex_combination_complexity_bound F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((pair_height_add (1 + h) (weighted_family.pair_bounded A) (c.scaling 0)).int_to_real_add_hom F) (1 + h)
  rw [e] at h3 e2
  rw [flow_zero_F_component F zero_le_one] at h2
  rw [flow_shift_additive, iterated_perturbation_config]
  linarith
end iterate_next

def quadratic_exponent_expr (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def rational_num_bound (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (quadratic_exponent_expr σ b Ξ) / Ξ⌋₊

theorem tendsto_atTop_convolution_scaling_limits {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (quadratic_exponent_expr σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [quadratic_exponent_expr]; ring

theorem ratio_exp_tendsto_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((rational_num_bound σ b Ξ : ℝ) + 1) / Real.exp (quadratic_exponent_expr σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (quadratic_exponent_expr σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (tendsto_atTop_convolution_scaling_limits hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (quadratic_exponent_expr σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ Real.exp (quadratic_exponent_expr σ b Ξ) / Ξ)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem minus_log_le_log (σ b : ℝ) {Ξ : ℕ} (h_stabilizer_15 : 0 < Ξ) :
    quadratic_exponent_expr σ b Ξ - Real.log Ξ ≤ Real.log (rational_num_bound σ b Ξ + 1) := by
  have dominates_image_bound : (0 : ℝ) < Ξ := Nat.cast_pos.2 h_stabilizer_15
  rw [← Real.log_exp (quadratic_exponent_expr σ b Ξ), ← Real.log_div (Real.exp_pos _).ne' dominates_image_bound.ne']
  exact Real.log_le_log (div_pos (Real.exp_pos _) dominates_image_bound) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type} {b ε : ℝ}

abbrev scaled_eval_point_definition (I : Finset Nat_index_type) (x : path_x Nat_index_type) (ε : ℝ) (Ξ j : ℕ) : weighted_family (evaluation_continuity_factorization I j) :=
  (canonical_energy_state I j x).scaling ((1 + ε) * Ξ)

theorem decomposition_convolution_scaling_limits_3 (Ξ j : ℕ) :
    flat_threshold_construction F I x b ε Ξ j = (tree_product_construction (scaled_eval_point_definition I x ε Ξ j) (rational_num_bound (indexed_norm I x) b Ξ) 1 ε).up
      (-(tree_product_construction (scaled_eval_point_definition I x ε Ξ j) (rational_num_bound (indexed_norm I x) b Ξ) 1 ε).power_param F) := by
  rw [flat_threshold_construction, scaled_eval_point_definition, mul_comm (1 + ε)]; rfl

theorem tendsto_error_term_to_zero (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (scaled_eval_point_definition I x ε Ξ j).max_distance) big_theorem (𝓝 0) :=
  (scaling_quantity_tends_to_zero I x (mul_nonneg (by linarith) (Nat.cast_nonneg Ξ))).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.diophantine_approximation_main_3) (hx : x.exact_normal_structure) (hσ : 0 < indexed_norm I x) (boolean_component_weight : flat_moment_conditions F I x) (hε : 0 < ε)
include hF hx hσ boolean_component_weight hε

theorem lower_bound_log_inequality {ϑ : ℝ} (h0 : 0 < ϑ) (h_threshold_pos : ϑ < 1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (big_theorem : Filter ℕ),
      (1 + ε) * (Real.log (rational_num_bound (indexed_norm I x) b Ξ + 1) +
        rational_num_bound (indexed_norm I x) b Ξ * (Ξ ^ 2 * indexed_norm I x ^ 2 / 2) + Real.log ϑ) ≤
        (iterated_perturbation_config (1 + ε) (scaled_eval_point_definition I x ε Ξ j) (rational_num_bound (indexed_norm I x) b Ξ)).int_to_real_add_hom F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := ratio_exp_tendsto_zero hσ b
  filter_upwards [((scaled_call_price_limit _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [quadratic_exponent_expr] at h1 h2
  set ν := rational_num_bound (indexed_norm I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * indexed_norm I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * indexed_norm I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have h_log_height_nonneg_2 := Real.exp_pos (Ξ ^ 2 * indexed_norm I x ^ 2 / 2 - Ξ * b)
  have h_nonneg_5 : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * indexed_norm I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := existence_of_limit_with_upper_bound F big_theorem (eventually_nonempty_fiber I) hl (tendsto_error_term_to_zero hε.le Ξ)
    (exponential_limit_formula hF hx boolean_component_weight hl (Nat.cast_nonneg Ξ))
    (mixed_exponential_limit hF hx boolean_component_weight hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := lower_bound_from_polynomial_inequality (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one h_log_height_nonneg_2] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have h_d0_property := (mul_pos hpos h0).trans hj
  have hT : (iterated_perturbation_config (1 + ε) (scaled_eval_point_definition I x ε Ξ j) ν).T ≠ 0 := by
    intro e
    simp [flat_instance_indexed_norm_entropy_fiber.ex, e] at h_d0_property
  rw [ex_eq_ad_exp F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (Nat.cast_add_one_ne_zero ν)
    (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

theorem eventually_exceeds_log_threshold {ϑ m : ℝ} (h0 : 0 < ϑ) (h_threshold_pos : ϑ < 1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (big_theorem : Filter ℕ),
      m ≤ (pair_height_add 1 (flat_threshold_construction F I x b ε Ξ j) (weighted_family.pair_bounded _)).int_to_real_add_hom F := by
  filter_upwards [lower_bound_log_inequality hF hx hσ boolean_component_weight hε h0 h_threshold_pos] with Ξ h_stabilizer_15
  set ν := rational_num_bound (indexed_norm I x) b Ξ
  have hr := log_exponential_limit hF hx boolean_component_weight (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((tendsto_error_term_to_zero (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * indexed_norm I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, h_stabilizer_15, eventually_nonempty_fiber I] with j h1 h2 h3
  have := entropy_bound_lower_convolution_scaling_limits F ν (c := scaled_eval_point_definition I x ε Ξ j) hε.le (nonzero_component_of_canonical_energy_state_exists x)
  rw [← decomposition_convolution_scaling_limits_3 Ξ j] at this
  linarith

theorem existence_upper_bound_constant : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (big_theorem : Filter ℕ),
    (pair_height_add 1 (flat_threshold_construction F I x b ε Ξ j) ((canonical_energy_state I j x).scaling (ε * Ξ))).int_to_real_add_hom F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  have ht := lt_one_convolution_scaling_limits_2 hσ b
  obtain ⟨ϑ, h0, h_threshold_pos⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ < 1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b :=
    ⟨(1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) / 2, by linarith, by linarith⟩
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [lower_bound_log_inequality hF hx hσ boolean_component_weight hε h0 h_threshold_pos, eventually_gt_atTop 0] with Ξ h_stabilizer_15 h_last_hyp_5
  have nonvanishing_log_representation := minus_log_le_log (indexed_norm I x) b h_last_hyp_5
  rw [quadratic_exponent_expr] at nonvanishing_log_representation
  have hε' := mul_le_mul_of_nonneg_left nonvanishing_log_representation hε.le
  set ν := rational_num_bound (indexed_norm I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((log_exponential_limit hF hx boolean_component_weight hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((log_exponential_limit hF hx boolean_component_weight hl le_rfl).div_const (1 + ε))).add
    (((tendsto_error_term_to_zero (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * indexed_norm I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * indexed_norm I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * indexed_norm I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), h_stabilizer_15, eventually_nonempty_fiber I] with j h1 h2 h3
  have hk := entropy_bound_upper_convolution_scaling_limits F ν (c := scaled_eval_point_definition I x ε Ξ j) hε.le (nonzero_component_of_canonical_energy_state_exists x)
  have e : (scaled_eval_point_definition I x ε Ξ j).scaling (ε / (1 + ε)) = (canonical_energy_state I j x).scaling (ε * Ξ) := by
    rw [scale_mul]; congr 1; field_simp
  rw [← decomposition_convolution_scaling_limits_3 Ξ j, e, scale_mul, zero_mul] at hk
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
