module

public import Proofs.complexity_approx_bound
public import Proofs.energy_set_equivalence
import Proofs.convolution_scaling_limits

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open convolution_scaling_limits

variable {F : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type} {b ε δ : ℝ}

private theorem sieve_function_zero_at_zero (hF : F.diophantine_approximation_main_4) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((flat_threshold_construction F I x b ε Ξ j).scaling δ).defect_term F = 0 := by
  rw [flow_time_linear_F F hF hδ, decomposition_convolution_scaling_limits_3, shift_additive_F]; ring

private theorem smoothed_function_nonzero_at_u (F : Flat) (I : Finset Nat_index_type) (x : path_x Nat_index_type) (b ε δ : ℝ)
    (Ξ j : ℕ) [Nonempty (evaluation_continuity_factorization I j)] {u : weighted_family (evaluation_continuity_factorization I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (shifted_pair s ((flat_threshold_construction F I x b ε Ξ j).scaling δ) u).T ≠ 0 :=
  approx_nonzero_transform ((canonical_energy_state I j x).scaling (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (nonzero_component_of_canonical_energy_state_exists x) hu s

private theorem smoothed_norm_le_unsmoothed_norm (hF : F.diophantine_approximation_main_4) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (evaluation_continuity_factorization I j)] (s a : ℝ) :
    (shifted_pair s ((flat_threshold_construction F I x b ε Ξ j).scaling δ) ((canonical_energy_state I j x).scaling a)).flat_energy F ≤
      (shifted_pair s (weighted_family.pair_bounded _) ((canonical_energy_state I j x).scaling a)).flat_energy F := by
  have hu : ∃ ω, ((canonical_energy_state I j x).scaling a).T ω ≠ 0 := nonzero_component_of_canonical_energy_state_exists x
  have h := flow_F_subadditivity F s (smoothed_function_nonzero_at_u F I x b ε δ Ξ j hu s) hu
    (smoothed_function_nonzero_at_u F I x b ε δ Ξ j unit_T_nonzero_exists 0)
  rwa [sieve_function_zero_at_zero hF hδ, add_zero] at h

theorem truncation_vanishes_large_index (hF : F.diophantine_approximation_main_4) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((flat_threshold_construction F I x b ε Ξ j).scaling δ).defect_term F = 0 := sieve_function_zero_at_zero hF hδ Ξ j

theorem smoothed_approximation_ratio_bounded (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (flat_threshold_construction F I x b ε Ξ j).max_distance ≤ 2 + ε := by
  filter_upwards [(scaling_quantity_tends_to_zero I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := evaluation_continuity_factorization.omega_S_nonempty hI
  exact (approx_error_bound_indexed_norm_entropy_fiber _ _ zero_le_one hε).trans (by linarith)

private theorem smoothing_increases_F_norm (hF : F.diophantine_approximation_main_4) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (evaluation_continuity_factorization I j)] :
    (shifted_pair 1 (flat_threshold_construction F I x b ε Ξ j) (weighted_family.pair_bounded _)).flat_energy F ≤
      (shifted_pair 1 ((flat_threshold_construction F I x b ε Ξ j).scaling δ) (weighted_family.pair_bounded _)).flat_energy F := by
  have hc := flow_convexity_bound F (smoothed_function_nonzero_at_u F I x b ε δ Ξ j unit_T_nonzero_exists 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := convolution_scaling_convolution_scaling_limits F hF 1 hδ.1.le (flat_threshold_construction F I x b ε Ξ j) (weighted_family.pair_bounded _)
  have h0 := sieve_function_zero_at_zero (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [weighted_family.defect_term, shift_zero_is_identity_convolution_scaling_limits, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

theorem smoothed_lower_bound_eventually (hF : F.diophantine_approximation_main_4) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) (boolean_component_weight : flat_moment_conditions F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (ultrafilter_on_naturals : Filter ℕ),
      p ≤ (shifted_pair 1 ((flat_threshold_construction F I x b ε Ξ j).scaling δ) (weighted_family.pair_bounded _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _)
  have hq : 0 < 1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b := sub_pos.2 (lt_one_convolution_scaling_limits_3 hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - gaussian_tail_probability_indexed_norm_entropy_fiber (indexed_norm I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, height_eq_one_when_in_ring, height_of_pair_u_one⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at height_eq_one_when_in_ring
  filter_upwards [eventually_exceeds_log_threshold hF hx.1.1 hσ boolean_component_weight hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 height_of_pair_u_one) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ h_stabilizer_36
  filter_upwards [h_stabilizer_36, eventually_nonempty_fiber I] with j hj kernel_nonzero_2
  rw [exponential_formula_convolution_scaling_limits F (smoothed_function_nonzero_at_u F I x b ε δ Ξ j unit_T_nonzero_exists 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (smoothing_increases_F_norm hF hδ))

private theorem smoothed_norm_upper_bound_eventually (hF : F.diophantine_approximation_main_4) (hx : x.is_admissible_path_admissible_path_inner_product) (hσ : 0 < indexed_norm I x) (boolean_component_weight : flat_moment_conditions F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (ultrafilter_on_naturals : Filter ℕ),
      (shifted_pair δ ((flat_threshold_construction F I x b ε Ξ j).scaling δ) ((canonical_energy_state I j x).scaling y)).flat_energy F ≤ m := by
  obtain ⟨C, hC⟩ := existence_upper_bound_constant (b := b) hF hx hσ boolean_component_weight hε
  set η := (m - y * b) / 2 with hη
  have h_cc_nonzero : 0 < η := by linarith
  have hg :
      Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) :=
    by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  have ideal_restriction_norm_bound := (log_exponential_limit (I := I) hF hx boolean_component_weight hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * indexed_norm I x ^ 2 / 2) < η by simpa using h_cc_nonzero))
  filter_upwards [hC, hg.eventually_lt_const h_cc_nonzero, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ h_stabilizer_36 h_eventually_gt h_div_le_bound h_last_hyp_3
  filter_upwards [h_stabilizer_36, ideal_restriction_norm_bound, eventually_nonempty_fiber I] with j hj hl kernel_nonzero_2
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have h_theta_le_bound_2 : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 h_div_le_bound)
  have h_siegel_exists : 0 ≤ θ := by positivity
  have hc := flow_convexity_bound F (smoothed_function_nonzero_at_u F I x b ε δ Ξ j (nonzero_component_of_canonical_energy_state_exists x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨h_siegel_exists, h_theta_le_bound_2⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := convolution_scaling_convolution_scaling_limits F hF 1 hδ.le (flat_threshold_construction F I x b ε Ξ j) ((canonical_energy_state I j x).scaling (ε * Ξ))
  rw [mul_one, scale_mul] at hs
  have h0 : _ ≤ η := (smoothed_norm_le_unsmoothed_norm hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg h_siegel_exists h_cc_nonzero.le
  calc _ ≤ _ := hc
    _ ≤ (1 - θ) * η + θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 h_theta_le_bound_2))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) h_siegel_exists)
    _ ≤ m := by rw [hk]; linarith

theorem smoothed_exponent_upper_bound_eventually (hF : F.diophantine_approximation_main_4) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) (boolean_component_weight : flat_moment_conditions F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (ultrafilter_on_naturals : Filter ℕ),
      (shifted_pair 1 ((flat_threshold_construction F I x b ε Ξ j).scaling δ) (canonical_energy_state I j (supported_smul x y))).ex F 1 ≤ p := by
  have hp0 : 0 < p := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * indexed_norm I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using exponential_inverse_for_level_two
  have hf : Continuous fun θ : ℝ => (1 - θ) * m + θ * K := by fun_prop
  obtain ⟨θ, h_bounded_alg_dep, hθ⟩ := (hf.tendsto 0 |>.eventually (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 : 0 < S := hδ.1.trans_le hS
  have hSK : S * ((y / S) ^ 2 * indexed_norm I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * indexed_norm I x ^ 2 / 2) = y ^ 2 * indexed_norm I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [smoothed_norm_upper_bound_eventually hF hx.1.1 hσ boolean_component_weight hε hδ.1 hy0 hm1] with Ξ h_stabilizer_36
  filter_upwards [h_stabilizer_36, (log_exponential_limit hF hx.1.1 boolean_component_weight hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), eventually_nonempty_fiber I] with j hj hK kernel_nonzero_2
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := flow_convexity_bound F (smoothed_function_nonzero_at_u F I x b ε δ Ξ j (nonzero_component_of_canonical_energy_state_exists x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  have h_theta_maps_to_s : θ * ((1 - δ) / θ) = 1 - δ := mul_div_cancel₀ _ hθ.1.ne'
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination h_theta_maps_to_s,
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (smoothed_norm_le_unsmoothed_norm hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F (bilinear_form_congr (weighted_family.structure_dominance_transitive_closure.norm_self_le _) (equiv_shift_commutes hx.1.1 hy0).1) one_pos).trans ?_
  rw [exponential_formula_convolution_scaling_limits F (smoothed_function_nonzero_at_u F I x b ε δ Ξ j (u := (canonical_energy_state I j x).scaling y) (nonzero_component_of_canonical_energy_state_exists x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans h_bounded_alg_dep.le))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
