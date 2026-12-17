module
public import Proofs.step_count_height_bounds
public import Proofs.locality_smoothed_measure
public import Proofs.rational_approximation_action
public import Proofs.scaled_inequality_bounds
import Proofs.rat_approximation_projection
import Proofs.projection_renaming_subgroup

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.pairwise_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem predicate_implies_scaled_inequality_component_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (h : shift_invariance_bounds y R D o) :
    approximable_by_ball y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

theorem exists_S_S2_satisfying_bound {def_growth_condition S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds def_growth_condition S₁ δ) (B P E : ℝ) (hP : 0 ≤ P) :
    ∃ S S₂ : ℝ, parameter_constraints_predicate_height_bounds S S₂ δ ∧ S₁ ≤ S₂ ∧ B ≤ S₂ ∧
      P * E + P * (S₂ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
  set S₂ : ℝ := max S₁ B with hS₂
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.h_height_lower_bound_2
  have h1 : S₁ ≤ S₂ := le_max_left _ _
  have h_s2_ge_one : 1 ≤ S₂ := by linarith
  set A : ℝ := 10 ^ 10 * P * max E 0 + 2 * 10 ^ 10 * P * S₂ ^ 6 + S₂ ^ 4 + 10 ^ 6 with hA
  have h_e_eq_zero : 0 ≤ max E 0 := le_max_right _ _
  have h_pow_nonneg_8 : 0 ≤ S₂ ^ 6 := by positivity
  have h_one_le_prod_2 : 0 ≤ P * max E 0 := mul_nonneg hP h_e_eq_zero
  have h_weighted_homog_sum : 0 ≤ P * S₂ ^ 6 := mul_nonneg hP h_pow_nonneg_8
  have h_a_pow_bound : (10 : ℝ) ^ 6 ≤ A := by rw [hA]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S₂) 4]
  have hA1 : 1 ≤ A := by linarith
  have homogeneous_ideal_mem : S₂ ^ 4 ≤ A := by rw [hA]; nlinarith
  have h_s2_le_s2_pow4 : S₂ ≤ S₂ ^ 4 := by
    calc S₂ = S₂ ^ 1 := (pow_one _).symm
      _ ≤ S₂ ^ 4 := pow_le_pow_right₀ h_s2_ge_one (by norm_num)
  refine ⟨A ^ 2, S₂, ⟨?_, ?_, ?_, ?_, ?_, hr.delta_le_one_3, ?_⟩, h1, le_max_right _ _, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have : S₂ ^ 8 = (S₂ ^ 4) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) homogeneous_ideal_mem 2
  · calc 1 / S₂ ≤ 1 / S₁ := one_div_le_one_div_of_le (by linarith) h1
      _ ≤ δ := hr.delta_lower_bound
  · obtain ⟨ω, -, -, hω, -⟩ := additive_combinatorics_sieve.prime_weight_structure_exists_for_large_x (x := max (10 ^ 6) ((A ^ 2) ^ 140)) (le_max_left _ _)
    exact ⟨ω, le_trans (le_max_right _ _) hω⟩
  · have height_log_bound : Real.log A ≤ A := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
      linarith
    have nonvanishing_log_representation : Real.log (A ^ 2) ≤ 2 * A := by
      rw [Real.log_pow]; push_cast; linarith
    have h_log_nonneg_59 : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (by nlinarith)
    have e1 : P * E ≤ P * max E 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hP
    have e2 : P * (S₂ ^ 6 * Real.log (A ^ 2)) ≤ (P * S₂ ^ 6) * (2 * A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left nonvanishing_log_representation h_weighted_homog_sum
    have eval_rename_sum_inr_eq_aeval_map : 10 ^ 10 * (P * max E 0) ≤ A := by rw [hA]; nlinarith
    have bounded_rational_projection_from_linear_map : 2 * 10 ^ 10 * (P * S₂ ^ 6) ≤ A := by rw [hA]; nlinarith
    have bounded_height_and_index_main_implication : 10 ^ 10 * (P * max E 0) ≤ A ^ 2 := by nlinarith
    have nonzero_weight_existence_main_implication_chains_2 : 10 ^ 10 * ((P * S₂ ^ 6) * (2 * A)) ≤ A ^ 2 := by nlinarith
    nlinarith

theorem sum_bounded_by_card (β : ℝ) (r : ℕ) : ∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) ≤ 1 := by
    intro l
    have hρ : (0 : ℝ) < (total_step_count β r : ℝ) ∨ (total_step_count β r : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (total_step_count β r) with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    unfold normalized_level_factor
    push_cast
    rcases hρ with hρ | hρ
    · rw [div_le_one hρ]
      have : (ceiling_step_count β r - (l : ℕ) + r : ℕ) ≤ total_step_count β r := by unfold total_step_count; omega
      exact_mod_cast this
    · rw [hρ, div_zero]; norm_num
  calc ∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) ≤ ∑ _l : Fin (ceiling_step_count β r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (ceiling_step_count β r : ℝ) + 1 := by simp

theorem constant_function_zero_implies_p_zero {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} (c : Γ) {p : w.A.M.F} (hm : p.step_mean = 0)
    (hf : stabilizer_of_coloring (fun _ : product_finite_type => c) p) : p = 0 := by
  have h1 : preserves_truncation (fun _ : product_finite_type => c) p = p :=
    renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 hf (fun v _ => le_rfl) (norm_sq_eq_sq_norm _).ge
  rw [barycenter_constant_eq_projection] at h1
  rw [← h1]
  exact (zero_iff_projection_zero _).1 (zero_implies_vanishing_under_hypothesis w.A.prod hm)

theorem transformed_point_satisfies {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [IsEmpty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)}
    {R D o def_growth_condition S₁ radius_val z C_valuation_submodule_constructions_2 : ℝ} (hy : shift_invariance_bounds y R D o) (ho : 0 ≤ o) (h_matrix_eq : matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val)
    (h_size_bound_5 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ C_valuation_submodule_constructions_2)
    (v : option_int_type) : approximable_by_ball (half_sum_def (β := β) v q' (lift_scaled_box (β := β) y)) C_valuation_submodule_constructions_2 (200 * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val))) := by
  obtain ⟨X₀, -, -, h_x_nonneg, -⟩ := exists_power_r_divisors (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have r_nonneg : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_x_nonneg
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hu
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_matrix_eq.h_height_lower_bound_2
  have hδ : 0 ≤ radius_val := le_trans (by positivity) h_matrix_eq.delta_lower_bound
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) := Real.sqrt_nonneg _
  have hW : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have bound_applied : R ≤ C_valuation_submodule_constructions_2 := by
    have e1 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := mul_nonneg hs hL
    have e2 : R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ ≤
        200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (ceiling_step_count β r + 1) := by
      have eval_rename_sum_inr_eq_aeval_map : 0 ≤ R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := by linarith
      have bounded_rational_projection_from_linear_map : (1 : ℝ) ≤ 200 * ((ceiling_step_count β r : ℝ) + 1) := by linarith
      nlinarith
    linarith
  have h_map_injective : o ≤ 200 * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val)) := by
    have hn : 1 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have e1 : o + radius_val ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + radius_val) := le_mul_of_one_le_left (by linarith) hn
    linarith
  have hy' := matrix_word_data.predicate_monotone_upper_predicate_height_bounds hy bound_applied le_rfl h_map_injective
  have hy0 : y.Y X₀ = 0 := by
    have hX : X₀ = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := y.mean X₀ h_x_nonneg
    have hf := y.fix X₀ h_x_nonneg
    rw [hX] at hm hf ⊢
    exact constant_function_zero_implies_p_zero _ hm hf
  intro X hX
  have h_last_bound_3 : (half_sum_def (β := β) v q' (lift_scaled_box (β := β) y)).Y X = 0 := by
    have h_analytic_at_2 : X = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := (half_sum_def (β := β) v q' (lift_scaled_box (β := β) y)).mean X hX
    have hf := (half_sum_def (β := β) v q' (lift_scaled_box (β := β) y)).fix X hX
    rw [h_analytic_at_2] at hm hf ⊢
    exact constant_function_zero_implies_p_zero _ hm hf
  obtain ⟨u, hu, hd⟩ := hy' X₀ h_x_nonneg
  refine ⟨u, hu.range, ?_⟩
  rw [h_last_bound_3, ← hy0]
  exact hd

theorem for_three_indices {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] [Nonempty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)} {R D o def_growth_condition S₁ radius_val z C_valuation_submodule_constructions_2 : ℝ}
    (hN : large_params_struct h η β r k₀) (hy : shift_invariance_bounds y R D o) (ho : 0 ≤ o) (h_matrix_eq : matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val)
    (hz : Real.log q ≤ z) (coordinate_satisfies_H : 1 ≤ z)
    (hS : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁)
    (h_size_bound_5 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ C_valuation_submodule_constructions_2)
    (i : Fin 3) : approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) y)) C_valuation_submodule_constructions_2
      (200 * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have h_w_nonneg_2 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hρ : ((total_step_count β r : ℕ) : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by rw [hρ]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_matrix_eq.h_height_lower_bound_2
  have h_s1_nonneg : 0 < S₁ := by linarith
  have hδ : 0 < radius_val := lt_of_lt_of_le (by positivity) h_matrix_eq.delta_lower_bound
  have hδ1 : radius_val ≤ 1 := h_matrix_eq.delta_le_one_3
  have h_delta_le_s : 1 ≤ radius_val * S₁ := by
    have := h_matrix_eq.delta_lower_bound
    rw [div_le_iff₀ h_s1_nonneg] at this
    linarith
  have complexification_tensor_lift : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_s1_nonneg]
    have := Real.exp_one_lt_d9
    linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by
    have : 0 < Fintype.card (Φ × Fin (r + 1)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨X₀, -, -, h_x_nonneg, -⟩ := exists_power_r_divisors (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have r_nonneg : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_x_nonneg
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hu
  have h_card_roots_eq_deg : (Fintype.card (integral_section_main Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (ceiling_step_count β r + 1)), Fintype.card_fin]; push_cast; ring
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℝ, M = (Fintype.card (Φ × Fin (r + 1)) : ℝ) := ⟨_, rfl⟩
  rw [← matrix_def_proof] at hS h_size_bound_5 hM1 h_card_roots_eq_deg
  obtain ⟨s, h_sigma_over_sqrt_m⟩ : ∃ s : ℝ, s = Real.sqrt (M * z) := ⟨_, rfl⟩
  rw [← h_sigma_over_sqrt_m] at hS h_size_bound_5
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = M * z := by rw [h_sigma_over_sqrt_m]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [h_sigma_over_sqrt_m]; exact Real.sqrt_nonneg _
  obtain ⟨σ, sigma_def⟩ : ∃ σ : ℝ, σ = Real.sqrt (M * ((ceiling_step_count β r : ℝ) + 1) * z) := ⟨_, rfl⟩
  have h_one_le_mul_7 : 1 ≤ M * ((ceiling_step_count β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM1 (by linarith)
  have hσ2 : σ ^ 2 = M * ((ceiling_step_count β r : ℝ) + 1) * z := by rw [sigma_def]; exact Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by rw [sigma_def, Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le h_one_le_mul_7 coordinate_satisfies_H
  have bounded_dependence_3 : σ ≤ s * ((ceiling_step_count β r : ℝ) + 1) := by
    have h_m_le_z : 0 ≤ M * z := by positivity
    have e1 : σ ^ 2 ≤ (s * ((ceiling_step_count β r : ℝ) + 1)) ^ 2 := by
      rw [hσ2, mul_pow, pfaffian_as_determinant_of_submatrix]
      have e2 : ((ceiling_step_count β r : ℝ) + 1) ≤ ((ceiling_step_count β r : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left e2 h_m_le_z
      linarith
    have h_sigma_exists : 0 ≤ σ := by linarith
    have height_of_finite_family_nonneg : 0 ≤ s * ((ceiling_step_count β r : ℝ) + 1) := by positivity
    nlinarith
  have h_sum_le_max : s * ((ceiling_step_count β r : ℝ) + 1) ≤ S₁ := by
    have e0 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0 complexification_tensor_lift
    have e : s * ((ceiling_step_count β r : ℝ) + 1) ≤ 200 * (R + 1 + s * Real.log S₁) * ((ceiling_step_count β r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_sigma_in_s : σ ≤ S₁ := le_trans bounded_dependence_3 h_sum_le_max
  have nonneg_l : 0 ≤ Real.log (σ / radius_val) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hℓ : Real.log (σ / radius_val) ≤ 2 * Real.log S₁ := by
    have h1 : σ / radius_val ≤ S₁ ^ 2 := by
      rw [div_le_iff₀ hδ]
      have e : S₁ ≤ S₁ * (radius_val * S₁) := le_mul_of_one_le_right h_s1_nonneg.le h_delta_le_s
      have e' : S₁ * (radius_val * S₁) = S₁ ^ 2 * radius_val := by ring
      linarith
    calc Real.log (σ / radius_val) ≤ Real.log (S₁ ^ 2) := Real.log_le_log (div_pos (by linarith) hδ) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨S, S₂, valuation_compat, -, h_s_bound_2, h_approx_bound_24⟩ := exists_S_S2_satisfying_bound h_matrix_eq
    ((total_step_count β r : ℝ) * (((ceiling_step_count β r : ℝ) + 1) * (R + 1)) + 1 +
      20 * ((total_step_count β r : ℝ) + 1) * σ * (1 + Real.log (σ / radius_val)) + ceiling_step_count β r + 2 + total_step_count β r + σ)
    (((total_step_count β r : ℝ) + 1) * ((ceiling_step_count β r : ℝ) + 1 + 1) * ((ceiling_step_count β r : ℝ) + 4)) (max D 0) (by positivity)
  obtain ⟨f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6, G_property_7⟩ := component_bounds_from_combined hρ hr1 h_w_nonneg_2 r_nonneg hδ1 hσ1 nonneg_l h_s_bound_2
  have hS0 : 0 ≤ S := by have := valuation_compat.s_lower_bound_2; linarith
  have h_s2_pow6_nonneg : 0 ≤ S₂ ^ 6 := by have := valuation_compat.h_height_lower_bound_2; positivity
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by have := valuation_compat.s_lower_bound_2; linarith)
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := bound_from_scaled_inequality (a := S₂ ^ 6) (b := Real.log S) rho_cont_diff h_w_nonneg_2 (le_max_left D 0)
    (le_max_right D 0) h_s2_pow6_nonneg h_log_le_7 hS0 h_approx_bound_24
  have h1 := group_action_rational_approximation.box_rational_point_bound (β := β) valuation_compat f1 g1 hy
  have hsum := sum_bounded_by_card β r
  have sum_abs_nonneg : 0 ≤ ∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) :=
    Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  have h_witness_54 : (∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ)) * D + ((ceiling_step_count β r : ℝ) + 1) * S₂ ^ 6 * Real.log S ≤
      ((ceiling_step_count β r : ℝ) + 1) * max D 0 + ((ceiling_step_count β r : ℝ) + 1) * S₂ ^ 6 * Real.log S := by
    have : (∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ)) * D ≤ ((ceiling_step_count β r : ℝ) + 1) * max D 0 :=
      calc (∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ)) * D
          ≤ (∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ)) * max D 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) sum_abs_nonneg
        _ ≤ ((ceiling_step_count β r : ℝ) + 1) * max D 0 := mul_le_mul_of_nonneg_right hsum (le_max_right _ _)
    linarith
  have h_coeff_eq_5 := matrix_word_data.predicate_monotone_upper_predicate_height_bounds h1 le_rfl h_witness_54 le_rfl
  have h2 := matrix_word_data.predicate_smul_bound valuation_compat (total_step_count β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact swap_first_second_components) f2 g2 h_coeff_eq_5
  simp only [NNReal.coe_natCast] at h2
  have hH : Real.log (∏ _α : integral_section_main Φ β r, (q : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2, h_card_roots_eq_deg]
    have zero_character_bounded_denominator : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M * ((ceiling_step_count β r : ℝ) + 1))
    linarith
  have h3 := sieve_equidistribution.transformed_Y_entropy_bound (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (q := fun _ => q) (q' := fun _ => q')
    valuation_compat (some (three_point_finset i)) (2 * r : ℝ≥0) (by push_cast; exact pair_four_eq_and) hσ1 pair_five_eq_ex hH
    (by push_cast; linarith [G_property_6]) (by linarith [eta2_over_eta3_cubed]) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h3
  have h4 := matrix_word_data.predicate_smul_bound valuation_compat ((total_step_count β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact G_property_7)
    (by linarith [G_property_6]) (by linarith [eta2_over_eta3_cubed]) h3
  have h5 := matrix_word_data.predicate_monotone_upper_predicate_height_bounds h4 (R' := C_valuation_submodule_constructions_2) (D' := _) (o' := 200 * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val)))
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact inverse_rho_bound h_w_nonneg_2 hr1 r_nonneg hδ1 hσ1 bounded_dependence_3 nonneg_l hℓ complexification_tensor_lift hs0 h_size_bound_5)
    le_rfl
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact sqrt_bound_inequality_scaled_inequality_component_bounds h_w_nonneg_2 hr1 ho hδ.le)
  exact predicate_implies_scaled_inequality_component_bounds h5

theorem uniform_constant_C_for : ∃ C : ℝ, 0 < C ∧ ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)} {R D o def_growth_condition S₁ radius_val z C_valuation_submodule_constructions_2 : ℝ},
    large_params_struct h η β r k₀ → shift_invariance_bounds y R D o → 0 ≤ o → matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → Real.log q ≤ z → 1 ≤ z →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ →
    total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 →
    C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ C_valuation_submodule_constructions_2 →
    ∀ i : Fin 3, approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) y)) C_valuation_submodule_constructions_2
      (C * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val))) := by
  refine ⟨200, by norm_num, ?_⟩
  intro w h η β r Φ _ _ q q' _ _ k₀ y R D o def_growth_condition S₁ radius_val z C_valuation_submodule_constructions_2 hN hy ho h_matrix_eq hz coordinate_satisfies_H hS _ h_size_bound_5 i
  obtain ⟨X₀, -, -, h_x_nonneg, -⟩ := exists_power_r_divisors (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have r_nonneg : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_x_nonneg
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hu
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have h_w_nonneg_2 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hρ : ((total_step_count β r : ℕ) : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by rw [hρ]; linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [h_matrix_eq.h_height_lower_bound_2])
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) ≤
      Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) := Real.sqrt_le_sqrt (by linarith)
  have hS0 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (ceiling_step_count β r + 1) ≤ S₁ :=
    monotone_bound_substitution_scaled_inequality_component_bounds rho_cont_diff hsq (Real.sqrt_nonneg _) hL r_nonneg h_w_nonneg_2 hS
  have h_nonneg_product_14 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (ceiling_step_count β r + 1) ≤ C_valuation_submodule_constructions_2 :=
    monotone_bound_substitution_scaled_inequality_component_bounds (ρ := 1) le_rfl hsq (Real.sqrt_nonneg _) hL r_nonneg h_w_nonneg_2 (by linarith [h_size_bound_5])
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · exact transformed_point_satisfies hy ho h_matrix_eq h_nonneg_product_14 _
  · exact for_three_indices hN hy ho h_matrix_eq hz coordinate_satisfies_H hS0 h_nonneg_product_14 i

end spectral_character_approximation.main_sieve_estimate.pairwise_approximation
