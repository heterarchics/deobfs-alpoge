module
public import Proofs.rational_approximation_tow
import Proofs.independent_rename_partition
import Proofs.independent_family_props
import Proofs.entropy_dependence_restriction
import Proofs.rational_approximation_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.height_increment_crt

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}
variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem chinese_remainder_crt (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmod_shift_add a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zmod_shift_add a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zmod_shift_add]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zmod_shift_add] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem chinese_remainder_crt_swap (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmod_shift_add a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmod_shift_add a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zmod_shift_add]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmod_shift_add] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem card_pi_zmod_eq_prod (q : σ' → ℕ) [∀ α, NeZero (q α)] :
    (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp [ZMod.card]

omit [DecidableEq σ'] in
theorem prod_zmod_moduli_at_least_one (q : σ' → ℕ) [∀ α, NeZero (q α)] : (1 : ℝ) ≤ ∏ α, (q α : ℝ) := by
  have h : 0 < ∏ α, q α := Finset.prod_pos fun α _ => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have : (1 : ℝ) ≤ ((∏ α, q α : ℕ) : ℝ) := by exact_mod_cast h
  simpa using this

namespace main_hypothesis_bundle_main_sieve_estimate

variable {S S₁ δ : ℝ}

theorem log_bound_polynomial_dominates (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) : 2 * 10 ^ 9 * (2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, l_ne_one, -⟩ := hr.basic_open_set
  have hS₁ := hr.h_height_lower_bound_2
  have h2 : 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 6 := by
    have : (2 * 10 ^ 9 * (2 * 10 ^ 6) : ℝ) ≤ S₁ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
      _ = S₁ ^ 6 := by ring
  have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.log S by linarith)
  linarith

theorem log_bound_two_times_ten_pow_eight (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) : 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, l_ne_one, -⟩ := hr.basic_open_set
  have hS₁ := hr.h_height_lower_bound_2
  have h2 : 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ S₁ by linarith)
      (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
    calc 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
      _ = S₁ ^ 6 := by ring
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end main_hypothesis_bundle_main_sieve_estimate

theorem preservation_rho {S S₁ δ : ℝ} (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) (hδ : 1 / S₁ ≤ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁)
    (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (injective_reindex ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_independent_rename (∀ α, ZMod (q α)) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hind.symm⟩
  rw [show injective_reindex ρ q' y = push (product_structure_qprime_q ρ q' y) from rfl, push_y_evaluates_component _ X U h_x_le_u]
  obtain ⟨h1, h_eight_mul, hS, h_delta_nonneg_3, hinv, l_ne_one, -⟩ := hr.basic_open_set
  have hδ1 := hr.delta_le_one_3
  have nonvanishing_log_representation := hr.log_le_sqrt_bound
  have h4 := hr.log_bound_polynomial_dominates
  have h5 := hr.log_bound_two_times_ten_pow_eight
  have hS₁ := hr.h_height_lower_bound_2
  have h_approx_cond_14 := composition_preserves_property_predicate_height_bounds (chinese_remainder_crt_swap (q := q) q') (shifted_pair X U) h_x_le_u
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc fun o => (shifted_pair X U o).2 := h_x_le_u.1.comp Prod.snd
  have h_sub_map_le_sub : H (fun o => (shifted_pair X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [uniform_random_variable.H hU, card_pi_zmod_eq_prod]
    exact hH
  have hη : 1 / (8 * S₁) ≤ δ := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hδ
  have hA := height_increment_step hr (h _ h_approx_cond_14) hR (by linarith) ρ hρ one_point_weighted_sum_probabilistic_independence_bounds hσ h_growth_2 h_sub_map_le_sub hinv hδ1
  have h_main_agr_result : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have sigma_left_inverse : 0 ≤ (ρ : ℝ) * σ := mul_nonneg h_delta_bound_3 (by linarith)
  have rho_sigma_log_nonneg : 0 ≤ (ρ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg sigma_left_inverse h_main_agr_result
  have h_delta_le_rho_delta : 0 ≤ (ρ : ℝ) * δ := mul_nonneg h_delta_bound_3 h_delta_nonneg_3.le
  have reduction_coordinate_height_dichotomy : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hP := height_increment_variant hr hA (by linarith) (by linarith) hX.1 hη hδ1
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hP (by linarith) (by linarith) (by linarith)

theorem preservation_theta {S S₁ δ : ℝ} (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) (hδ : 1 / S₁ ≤ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (push_product_fst_snd θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_independent_rename (∀ α, ZMod (q' α)) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hind.symm⟩
  rw [show push_product_fst_snd θ q' y = push (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y)) from rfl, push_y_evaluates_component _ X U h_x_le_u]
  obtain ⟨h1, h_eight_mul, hS, h_delta_nonneg_3, hinv, l_ne_one, -⟩ := hr.basic_open_set
  have hδ1 := hr.delta_le_one_3
  have nonvanishing_log_representation := hr.log_le_sqrt_bound
  have h4 := hr.log_bound_polynomial_dominates
  have h5 := hr.log_bound_two_times_ten_pow_eight
  have hS₁ := hr.h_height_lower_bound_2
  have h_approx_cond_14 := composition_preserves_property_predicate_height_bounds (chinese_remainder_crt (q := q) q') (shifted_pair X U) h_x_le_u
  have integral_valued_implies_bounded_denominator := prod_zmod_moduli_at_least_one q
  have h_deriv_ne_zero := prod_zmod_moduli_at_least_one q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_l_ne_one : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg integral_valued_implies_bounded_denominator
  have h_log_two_2 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_deriv_ne_zero
  have jac_det_field : Loc fun o => (shifted_pair X U o).1 := h_x_le_u.1.comp Prod.fst
  have hZ2 : Loc fun o => (shifted_pair X U o).2 := h_x_le_u.1.comp Prod.snd
  have h_continuous_on_3 : H (fun o => (shifted_pair X U o).1) ≤ σ ^ 2 := by
    show H X ≤ σ ^ 2
    rw [uniform_random_variable.H hX, card_pi_zmod_eq_prod]
    linarith
  have h_sub_map_le_sub : H (fun o => (shifted_pair X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [uniform_random_variable.H hU, card_pi_zmod_eq_prod]
    linarith
  have special_repr_impl : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ σ ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, card_pi_zmod_eq_prod, card_pi_zmod_eq_prod]
    exact hH
  have h_main_agr_result : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  have h_siegel_exists : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_theta_bound_14 : 0 ≤ (θ : ℝ) * σ := mul_nonneg h_siegel_exists (by linarith)
  have h_theta_sigma_nonneg : 0 ≤ (θ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg h_theta_bound_14 h_main_agr_result
  have h_sigma_fix : 0 ≤ σ * Real.log (σ / δ) := mul_nonneg (by linarith) h_main_agr_result
  have h_delta_in_prime : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_siegel_exists h_delta_nonneg_3.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have eta_le_one : δ / 8 ≤ 1 := by linarith
  have h_eta_in_set : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_eight_mul) hη
  have reduction_coordinate_height_dichotomy : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_iter_le : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := height_increment_step hr (h _ h_approx_cond_14) hR (by linarith) θ hθ hZ2 hσ h_growth_2 h_sub_map_le_sub h_eta_in_set eta_le_one
  have hA2 := height_increment_step hr hA1 (by linarith) (by linarith) 2 h_iter_le jac_det_field hσ h_growth_2 h_continuous_on_3 h_eta_in_set eta_le_one
  rw [h2] at hA2
  have coeff_map_2 := height_increment_step hr hA2 (by linarith) (by linarith) 2 h_iter_le hZ2 hσ h_growth_2 h_sub_map_le_sub h_eta_in_set eta_le_one
  rw [h2] at coeff_map_2
  have hfix := (perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst (product_structure_q_qprime θ q' y))).fix (shifted_pair X U) h_x_le_u
  have homogeneous_ideal_mem := tow_bound hr hη eta_le_one h_x_le_u hfix 2 h_iter_le hσ h_growth_2 special_repr_impl coeff_map_2 (by rw [h2]; linarith) (by linarith)
  rw [h2] at homogeneous_ideal_mem
  have ideal_to_etale := height_increment_variant hr homogeneous_ideal_mem (by linarith) (by linarith) hX.1 hη eta_le_one
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ ideal_to_etale (by linarith) (by linarith) (by linarith)

end spectral_character_approximation.matrix_word_data.height_increment_crt
