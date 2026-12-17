module

public import Proofs.diophantine_approximation_stability
public import Proofs.elliptic_curve_distance_bound
public import Proofs.density_ratio_approximation
public import Proofs.outer_measure_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem approximation_monotone_in_delta {E : main_structure_spectral_character_approximation L} {m r : ℕ} {δ δ' : ℝ} {a : bounded_measurable_function L} (hδ : δ ≤ δ')
    (h : E.approximation_property_diophantine_approximation_main_10 m r δ a) : E.approximation_property_diophantine_approximation_main_10 m r δ' a :=
  fun hs X H x_times_h_ne_zero => (h hs X H x_times_h_ne_zero).trans hδ

private theorem monotone_top {E : main_structure_spectral_character_approximation L} {m r q : ℕ} (h : E.good_norm_condition m r q) : E.good_norm_condition m r E.top := by
  have hq : q ≤ E.top := by
    rcases h.2.2 with h3 | h3
    · have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      exact le_trans (Nat.le_mul_of_pos_right q lo_sq_bound) h3
    · exact h3.le
  exact ⟨h.1.trans (by exact_mod_cast hq), h.2.1.trans hq, Or.inr rfl⟩

private theorem inverse_power_antitone {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) {k k' : ℕ} (h : k ≤ k') : (Z ^ k')⁻¹ ≤ (Z ^ k)⁻¹ :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds) _) (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds h)

theorem approximation_error_transfer_diophantine_approximation_main_10 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.approximation_property_diophantine_approximation_main_10 m r (E.Z ^ k')⁻¹ a → E.closeness_condition m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨c₁, h₁⟩ := approximation_existence_and_transfer.elliptic_curve_distance_bound (L := L) (k + 3)
  obtain ⟨k₂, c₂, h₂⟩ := approximation_existence_and_transfer.approximation_existence_with_closeness (L := L) (k + 3)
  refine ⟨max k₂ (k + 3), max c₁ c₂, ?_⟩
  intro E hE m r a hm witt_map_eq hmn ha hr hT q q' _ _ X X' hq hq' hX hX' hres
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hτ : 0 < E.sc.τ := E.sc.tau_positive_2
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT₂ : E.approximation_property_diophantine_approximation_main_10 m r (E.Z ^ k₂)⁻¹ a :=
    approximation_monotone_in_delta (inverse_power_antitone jac_det_field (le_max_left _ _)) hT
  have hT₃ : E.approximation_property_diophantine_approximation_main_10 m r ε a := approximation_monotone_in_delta (inverse_power_antitone jac_det_field (le_max_right _ _)) hT
  have lift : ∀ (q₀ : ℕ) [NeZero q₀] (X₀ : product_finite_type → vec_mod_q E.w.D q₀), E.good_norm_condition m r q₀ → uniform_random_variable X₀ →
      ∃ Y : product_finite_type → vec_mod_q E.w.D E.top, uniform_random_variable Y ∧ probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r X₀ o) ≤ E.sc.τ / 16 ∧
        dist (E.eval_S a q₀ X₀) (E.eval_S a E.top Y) ≤ ε := by
    intro q₀ _ X₀ hq₀ h_x_nonneg
    rcases hq₀.2.2 with hqt | hqt
    · exact h₂ E (hE.mono (le_max_right _ _)) m r a hm witt_map_eq hmn ha hr hT₂ q₀ X₀ hq₀ hqt h_x_nonneg
    · subst hqt
      refine ⟨X₀, h_x_nonneg, ?_, ?_⟩
      · rw [sieve_projection_bounds.prob_of_false (fun o h => h rfl)]
        positivity
      · exact le_of_eq_of_le (dist_eq_zero.mpr rfl) hε0
  obtain ⟨Y, hY, h_exp_neg_small, h_diff_at_4⟩ := lift q X hq hX
  obtain ⟨Y', hY', lift_property, h_deriv_diff⟩ := lift q' X' hq' hX'
  have h_residue_eq : probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r Y' o) ≤ E.sc.τ / 4 := by
    have h12 : probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r X' o) ≤ E.sc.τ / 16 + E.sc.τ / 8 :=
      sieve_projection_bounds.measure_subadditivity_union h_exp_neg_small hres (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2)))
    have h_integral_add_log : probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r Y' o) ≤ (E.sc.τ / 16 + E.sc.τ / 8) + E.sc.τ / 16 :=
      sieve_projection_bounds.measure_subadditivity_union h12 lift_property (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2).symm))
    linarith
  have hmid := h₁ E (hE.mono (le_max_left _ _)) m r a hm witt_map_eq hmn ha hr (monotone_top hq) ε hT₃ Y Y' hY hY' h_residue_eq
  have h_set_eq_2 : 5 * ε ≤ (E.Z ^ k)⁻¹ := by
    have h_last_result : (5 : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by norm_num) (le_trans E.lower_bound_z (le_self_pow₀ jac_det_field (by norm_num)))
    have hpos : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos jac_det_field) _
    rw [hε, pow_add, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    calc (E.Z ^ k)⁻¹ * (5 * (E.Z ^ 3)⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  calc dist (E.eval_S a q X) (E.eval_S a q' X')
      ≤ dist (E.eval_S a q X) (E.eval_S a E.top Y) + dist (E.eval_S a E.top Y) (E.eval_S a E.top Y') +
          dist (E.eval_S a E.top Y') (E.eval_S a q' X') := dist_triangle4 _ _ _ _
    _ ≤ ε + (2 * ε + ε) + ε := by
          rw [dist_comm (E.eval_S a E.top Y')]
          gcongr
    _ = 5 * ε := by ring
    _ ≤ (E.Z ^ k)⁻¹ := h_set_eq_2

end spectral_character_approximation.main_structure_spectral_character_approximation

end
