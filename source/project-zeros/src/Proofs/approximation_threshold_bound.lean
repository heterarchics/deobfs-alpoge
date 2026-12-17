module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_equidist_bound
public import Proofs.free_lattice_independence
public import Proofs.valuation_ordering_property

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.threshold_monotonicity_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem monotone_in_threshold_threshold_monotonicity_and_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R o o' : ℝ}
    (h : approximable_by_ball y R o) (ho : o ≤ o') : approximable_by_ball y R o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

private theorem lower_bound_T_pow {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
  have h_ramsey_bound : (2 : ℝ) ^ (2000 : ℕ) ≤ sc.T := by
    have h1 : (2 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (10 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hT.1)
  have h3 := Real.rpow_le_rpow (by positivity) h_ramsey_bound (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have h4 : ((2 : ℝ) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem sum_le_T_pow {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ sc.T ^ (1 / 2000 : ℝ)) : a + b ≤ sc.T ^ (1 / 100 : ℝ) := by
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_nonneg_10 : sc.T ^ (1 / 100 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
  have hx2 := lower_bound_T_pow hT
  have hx0 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
  have u_pow_pos : (2 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) :=
    le_trans hx2 (le_self_pow₀ (by linarith) (by norm_num))
  have h_pow_le_pow_48 : 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right u_pow_pos hx0
    calc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) * sc.T ^ (1 / 2000 : ℝ) := this
      _ = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by ring
  rw [h_nonneg_10]; linarith

theorem replace_constant_smaller {c C ρ X r₁ S₁ : ℝ} (hc : 0 < c) (h_witness_62 : c ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r₁)
    (hS : 0 ≤ S₁) (h : C * ρ * X * r₁ ≤ S₁) : c * ρ * X * r₁ ≤ S₁ := by
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ ρ * X * r₁ := by positivity
    have h2 : c * (ρ * X * r₁) ≤ C * (ρ * X * r₁) := mul_le_mul_of_nonneg_right h_witness_62 h1
    have h3 : c * ρ * X * r₁ = c * (ρ * X * r₁) := by ring
    have h4 : C * ρ * X * r₁ = C * (ρ * X * r₁) := by ring
    linarith
  · have h1 : 0 ≤ c * ρ * r₁ := by positivity
    have h2 : c * ρ * X * r₁ = X * (c * ρ * r₁) := by ring
    have h3 : X * (c * ρ * r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem bound_cXr1_by_R0_over_a {c C a X r₁ y R₀ : ℝ} (hc : 0 < c) (h_witness_62 : c ≤ C) (ha : 0 < a) (hr : 0 ≤ r₁)
    (hy : 0 ≤ y) (hR₀ : 0 ≤ R₀) (h : a * (C * X * r₁ + y) + 2 ≤ R₀) : c * X * r₁ ≤ R₀ / a := by
  rw [le_div_iff₀ ha]
  have h0 : a * (C * X * r₁ + y) = a * (C * X * r₁) + a * y := by ring
  have hay : 0 ≤ a * y := mul_nonneg ha.le hy
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ X * r₁ := mul_nonneg hX hr
    have h2 : c * (X * r₁) ≤ C * (X * r₁) := mul_le_mul_of_nonneg_right h_witness_62 h1
    have h3 : a * (c * (X * r₁)) ≤ a * (C * (X * r₁)) := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : c * X * r₁ * a = a * (c * (X * r₁)) := by ring
    have h5 : a * (C * X * r₁) = a * (C * (X * r₁)) := by ring
    linarith
  · have h1 : 0 ≤ c * r₁ * a := by positivity
    have h2 : c * X * r₁ * a = X * (c * r₁ * a) := by ring
    have h3 : X * (c * r₁ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem main_inequality_estimation {ε e Λ κ valuation_integrality_spectral E6 E8 t r₁ sq o radius_val m c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ) (h5 : valuation_integrality_spectral ≤ E8) (reduction_coordinate_height_dichotomy : E6 ≤ E8) (ht : 1 / t ≤ E8) (eight_le_e : 0 ≤ E8) (hr : 0 ≤ r₁)
    (hsq : 0 ≤ sq) (ho : 0 ≤ o) (hδ : 0 ≤ radius_val) (hm : 1 ≤ m) (h_degree_3 : sq ≤ m) :
    ε + r₁ * e + r₁ * Λ * κ + valuation_integrality_spectral + 20 * (c * (sq * (o + radius_val)) + E6) + 100 / t ≤
      ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * radius_val +
        (20 * c + 200) * r₁ * (e + Λ * κ)) * m := by
  have hf : 0 ≤ e + Λ * κ := add_nonneg he (mul_nonneg hΛ hκ)
  have hm0 : 0 ≤ m := by linarith
  have lam_ge_hundred : 100 / t = 100 * (1 / t) := by ring
  have ceiling_quotient_formula : (20 * c) * (sq * o) ≤ (20 * c + 200) * (sq * o * m) :=
    mul_le_mul (by linarith) (le_mul_of_one_le_right (mul_nonneg hsq ho) hm) (mul_nonneg hsq ho)
      (by linarith)
  have degree_formula_local_embedding_approximation : (20 * c) * (sq * radius_val) ≤ (20 * c + 200) * (radius_val * m) :=
    mul_le_mul (by linarith) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_degree_3 hδ)
      (mul_nonneg hsq hδ) (by linarith)
  have unit_shift_lemma : r₁ * (e + Λ * κ) ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by
    have h1 : r₁ * (e + Λ * κ) ≤ r₁ * (e + Λ * κ) * m := le_mul_of_one_le_right (mul_nonneg hr hf) hm
    have h2 : 0 ≤ r₁ * (e + Λ * κ) * m := by positivity
    have h3 : r₁ * (e + Λ * κ) * m ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) :=
      le_mul_of_one_le_left h2 (by linarith)
    linarith
  have pair_four_eq_neg_2 : 121 * E8 ≤ (20 * c + 200) * (E8 * m) := by
    have h1 : E8 ≤ E8 * m := le_mul_of_one_le_right eight_le_e hm
    have h2 : 121 * (E8 * m) ≤ (20 * c + 200) * (E8 * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have aeval_valuation_one_preserved : ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * radius_val +
      (20 * c + 200) * r₁ * (e + Λ * κ)) * m = ε + (20 * c + 200) * (E8 * m) +
      (20 * c + 200) * (sq * o * m) + (20 * c + 200) * (radius_val * m) +
      (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by ring
  have truncated_expansion : ε + r₁ * e + r₁ * Λ * κ + valuation_integrality_spectral + 20 * (c * (sq * (o + radius_val)) + E6) + 100 / t =
      ε + r₁ * (e + Λ * κ) + valuation_integrality_spectral + (20 * c) * (sq * o) + (20 * c) * (sq * radius_val) + 20 * E6 +
      100 * (1 / t) := by rw [lam_ge_hundred]; ring
  rw [aeval_valuation_one_preserved, truncated_expansion]
  linarith

theorem main_approximation_bound_threshold_monotonicity_and_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r) {q q' select_dimension q₁' : ℕ} [NeZero q] [NeZero q'] [NeZero select_dimension]
    [NeZero q₁'] (h_nonneg_product_11 : (ceiling_step_count β r : ℝ) + 2 * r ≤ sc.T)
    (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q)) (Y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q₁'))
    {ε S Λ e : ℝ} (h : Le zmod_shift_add y Y ε) (hy : valuation_ordering_property y S Λ e)
    (hS : Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ S)
    (hQ' : (select_dimension : ℝ) * sc.T ^ 4 ≤ q')
    (hq : 3 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (select_dimension : ℝ) * sc.T ^ 4 ≤ q₁')
    (nonvanishing_log_representation : Real.log (∏ _x : integral_section_main Φ β r, (q' : ℝ)) + Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : option_int_type)
    (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le zmod_shift_add (half_sum_def v q' y) (half_sum_def v select_dimension Y) (ε + e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S + zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have h_delta_bound_3 : (0 : ℝ) < (total_step_count β r : ℝ) := by
    have : 0 < total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast this
  have rho_cont_diff : (1 : ℝ) ≤ (total_step_count β r : ℝ) := by
    have : 1 ≤ total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast this
  have h1 := matrix_word_data.smul_le_mono h (total_step_count β r : ℝ≥0)
  have h2 := matrix_word_data.smul_preserves_property_predicate_height_bounds (total_step_count β r : ℝ≥0) hy
  have h3 := sieve_equidistribution.approximation_error_bound_sieve_equidistribution (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (Q := fun _ => q)
    (q := fun _ => q₁') (Q' := fun _ => q') (q' := fun _ => select_dimension) eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight (2 * r : ℝ≥0)
    (by push_cast; linarith) _ _ h1 h2 hS (fun _ => hQ') (fun _ _ => hq) nonvanishing_log_representation hnm
  have h4 := matrix_word_data.smul_le_mono h3 ((total_step_count β r : ℝ≥0)⁻¹)
  unfold half_sum_def
  refine matrix_word_data.le_monotone_in_delta h4 ?_
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg (by linarith [eval2_homogeneous_scaling_compatible_embedding_lifting.1, (by positivity : (0:ℝ) < 10 ^ 5000)]) _
  push_cast
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ h_delta_bound_3.ne', one_mul, one_mul, one_mul]
  have : ((total_step_count β r : ℝ))⁻¹ * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    calc ((total_step_count β r : ℝ))⁻¹ * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 * zmod_equidistribution_main.sieve_decay_power sc 5 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ rho_cont_diff) h_e_sq_le_iterate
      _ = zmod_equidistribution_main.sieve_decay_power sc 5 := one_mul _
  linarith

end spectral_character_approximation.threshold_monotonicity_and_approximation_bounds
