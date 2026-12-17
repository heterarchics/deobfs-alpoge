module

public import Proofs.entropy_fiber_height
public import Proofs.canonical_energy_state
import Proofs.quadratic_exponent_asymptotics

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open convolution_scaling_limits

variable {F : Flat} {I : Finset Nat_index_type} {x : path_2 Nat_index_type} {b ε δ : ℝ}

private theorem truncated_function_vanishes (hF : F.diophantine_approximation_main_2) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ).modified_energy_functional F = 0 := by
  rw [shift_scaling_convolution_scaling_limits F hF hδ, decomposition_convolution_scaling_limits_2, up_shift_additive, add_neg_cancel, mul_zero]

private theorem truncation_nonzero_T_component {Ξ j : ℕ} [Nonempty (evaluation_continuity_factorization I j)] {u : weighted_family (evaluation_continuity_factorization I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (computable_pair_computable_function_closure_5_2 s ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) u).T ≠ 0 := by
  have h := nonvanishing_of_t_component (scaled_eval_point_definition I x ε Ξ j) (le_of_le_default (indexed_norm I x) b Ξ) (δ := 1) (h := ε) (exists_nonzero_component_convolution_scaling_limits x) hu s
  rw [decomposition_convolution_scaling_limits_2]
  exact h

private theorem truncation_norm_bound (hF : F.diophantine_approximation_main_2) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (evaluation_continuity_factorization I j)] (s a : ℝ) :
    (computable_pair_computable_function_closure_5_2 s ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) ((canonical_energy_state I j x).loc_scale a)).flat_energy F ≤
      (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family _) ((canonical_energy_state I j x).loc_scale a)).flat_energy F := by
  have h := convolution_subadditivity F s (τ := (T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) (u := (canonical_energy_state I j x).loc_scale a)
    (truncation_nonzero_T_component (exists_nonzero_component_convolution_scaling_limits x) s) (exists_nonzero_component_convolution_scaling_limits x) (truncation_nonzero_T_component unit_T_nonzero 0)
  rwa [truncated_function_vanishes hF hδ, add_zero] at h

theorem truncation_vanishes_large_index (hF : F.diophantine_approximation_main_2) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ).modified_energy_functional F = 0 := truncated_function_vanishes hF hδ Ξ j

theorem eventual_bound_two_plus_epsilon (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (T_inequality_via_sum_indices F I x b ε Ξ j).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ 2 + ε := by
  filter_upwards [(tendsto_to_zero_convolution_scaling_limits I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := evaluation_continuity_factorization.tower_morphism_exists h2
  have h3 := degree_upper_bound_indexed_norm_entropy_fiber (scaled_eval_point_definition I x ε Ξ j) (le_of_le_default (indexed_norm I x) b Ξ) zero_le_one hε
  rw [decomposition_convolution_scaling_limits_2]
  exact h3.trans (by linarith)

private theorem truncation_norm_monotonicity (hF : F.diophantine_approximation_main_2) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (evaluation_continuity_factorization I j)] :
    (computable_pair_computable_function_closure_5_2 1 (T_inequality_via_sum_indices F I x b ε Ξ j) (weighted_family.delta_family _)).flat_energy F ≤
      (computable_pair_computable_function_closure_5_2 1 ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) (weighted_family.delta_family _)).flat_energy F := by
  have conv := convolution_convexity_bound F (truncation_nonzero_T_component (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (unit_T_nonzero (A := evaluation_continuity_factorization I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := convolution_scaling_convolution_scaling_limits F hF 1 hδ.1.le (T_inequality_via_sum_indices F I x b ε Ξ j) (weighted_family.delta_family _)
  have h0 : (computable_pair_computable_function_closure_5_2 0 ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) (weighted_family.delta_family _)).flat_energy F = 0 := truncated_function_vanishes hF hδ.1.le Ξ j
  simp only [shift_zero_is_identity_convolution_scaling_limits, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem eventual_exponent_lower_bound (hF : F.diophantine_approximation_main_2) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) (ratio_le_sum_cross : asymptotic_moment_conditions F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ), p ≤ (computable_pair_computable_function_closure_5_2 1 ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) (weighted_family.delta_family _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (lt_one_convolution_scaling_limits_2 hσ b)
  have nonvanishing_log_representation : Real.log p / (1 + ε) < Real.log (1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, flat_subproperty_from_valuation_separation, height_of_pair_u_one⟩ := exists_between nonvanishing_log_representation
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [eventual_lower_bound_m hF hx.1.1 hσ ratio_le_sum_cross hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 height_of_pair_u_one) hm] with Ξ h_stabilizer_3
  filter_upwards [h_stabilizer_3, nonempty_eventually I] with j h1 h2
  rw [ex_equals_exp_ratio F (truncation_nonzero_T_component unit_T_nonzero 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (truncation_norm_monotonicity hF hδ)

private theorem eventual_norm_upper_bound (hF : F.diophantine_approximation_main_2) (hx : x.exact_normal_structure) (hσ : 0 < indexed_norm I x) (ratio_le_sum_cross : asymptotic_moment_conditions F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ),
      (computable_pair_computable_function_closure_5_2 δ ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) ((canonical_energy_state I j x).loc_scale y)).flat_energy F ≤ m := by
  obtain ⟨C, hC⟩ := eventual_upper_bound_linear_log (b := b) hF hx hσ ratio_le_sum_cross hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have nonvanishing_log_representation := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have eventually_near_zero_2 := (((nonvanishing_log_representation.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have h_det_norm_lower_bound := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, eventually_near_zero_2, h_det_norm_lower_bound, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have h_theta_le_bound : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((scaled_limit hF hx ratio_le_sum_cross hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have complex_sign_to_zmod2 : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, nonempty_eventually I, hlim.eventually_lt_const (u := m) (by simpa [complex_sign_to_zmod2] using h2)]
    with j h5 reduction_coordinate_height_dichotomy h7
  have conv := convolution_convexity_bound F (truncation_nonzero_T_component (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_nonzero_component_convolution_scaling_limits (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) h_theta_le_bound
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := convolution_scaling_convolution_scaling_limits F hF 1 hδ.le (T_inequality_via_sum_indices F I x b ε Ξ j) ((canonical_energy_state I j x).loc_scale (ε * Ξ))
  rw [mul_one, scale_scale_mul] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (truncation_norm_bound (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 h_theta_le_bound.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) h_theta_le_bound.1
  linarith

theorem eventual_exponent_upper_bound (hF : F.diophantine_approximation_main_2) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) (ratio_le_sum_cross : asymptotic_moment_conditions F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ),
      (computable_pair_computable_function_closure_5_2 1 ((T_inequality_via_sum_indices F I x b ε Ξ j).loc_scale δ) (canonical_energy_state I j (truncated_shift x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * indexed_norm I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, theta_eventually_lt, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using exponential_inverse_for_level_two)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have h_delta_le_s : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le h_delta_le_s
  have h_integrable_10 := scaled_limit hF hx.1.1 ratio_le_sum_cross hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at h_integrable_10
  have hlt : S * ((y / S) ^ 2 * indexed_norm I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * indexed_norm I x ^ 2 / 2) = y ^ 2 * indexed_norm I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * indexed_norm I x ^ 2 / 2) (by positivity) hδ.1 h_delta_le_s
    linarith
  filter_upwards [eventual_norm_upper_bound hF hx.1.1 hσ ratio_le_sum_cross hε hδ.1 hy0 hm1] with Ξ h_stabilizer_3
  filter_upwards [h_stabilizer_3, nonempty_eventually I, h_integrable_10.eventually_lt_const hlt] with j h1 h2 h3
  have conv := convolution_convexity_bound F (truncation_nonzero_T_component (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_nonzero_component_convolution_scaling_limits (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have of_target := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have tail_span := mul_le_mul_of_nonneg_left ((truncation_norm_bound (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_2 (weighted_family.structure_dominance_transitive_closure.Le_refl _) (opaque_theorem_14 hx.1.1 hy0).1) one_pos).trans ?_
  rw [ex_equals_exp_ratio F (truncation_nonzero_T_component (by exact exists_nonzero_component_convolution_scaling_limits x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
