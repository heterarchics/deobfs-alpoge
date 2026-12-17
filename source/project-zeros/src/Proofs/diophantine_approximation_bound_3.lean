module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.approximation_transfer_2
public import Proofs.approximate_character_closeness
public import Proofs.sieve_constant_bounds
public import Proofs.min_truncated_subtraction
public import Proofs.sieve_error_lower_bound
public import Proofs.sieve_error_bound_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem diophantine_approximation_bound_zmod_equidistribution_main {T g v s p : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hg : g ≤ T ^ (1 / 1000 : ℝ))
    (hs : |s ^ 2 - g| ≤ 1 / T) (cons_le_sum_pairs : 0 ≤ v)
    (boolean_component_weight : v ≤ √g + √(2 / T + (T ^ (-((1 / 3 : ℝ) ^ 2))) ^ 2 / 50) + T ^ (-(1 / 20 : ℝ)))
    (hp : g - T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ p) :
    v ^ 2 + s ^ 2 - 2 * p ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
  have h_pow_le_t_3 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have u_pow_pos : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_pow_le_t_3 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_pow_le_t_3
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 2000 : ℝ) with hP
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow analytic_approx (by norm_num)
  have he0 : 0 ≤ e := by positivity
  have het : e ≤ t := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have height_eq_one_when_in_ring : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have hinv : 1 / T ≤ t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_norm_sq_nonneg : t ^ 2 ≤ t := by nlinarith
  have bounded_integral_power_and_root : √(2 / T + e ^ 2 / 50) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 / T = 2 * (1 / T) := by ring
    have e2_intertwining : e ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ he0 het 2
    nlinarith
  have hsg : √g ≤ P := by
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [hP, Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have habs := abs_le.mp hs
  have t_inv_span_singleton : 0 < 1 / T := one_div_pos.mpr valuation_subring_integral
  have hgg : √g ^ 2 ≤ g + 1 / T := by
    by_cases g_at_base : 0 ≤ g
    · rw [Real.sq_sqrt g_at_base]
      linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      nlinarith [sq_nonneg s]
  have hv' : v ≤ √g + 3 * t := by linarith
  have h1 : v ^ 2 ≤ √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by
    calc v ^ 2 ≤ (√g + 3 * t) ^ 2 := pow_le_pow_left₀ cons_le_sum_pairs hv' 2
      _ = √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by ring
  have h2 : √g * t ≤ P * t := mul_le_mul_of_nonneg_right hsg height_of_finite_family_nonneg
  have h3 : t ≤ P * t := le_mul_of_one_le_left height_of_finite_family_nonneg hP1
  have hsum : v ^ 2 + s ^ 2 - 2 * p ≤ 19 * (P * t) := by linarith
  have h_bound_65 : 0 ≤ P * t := by positivity
  have hfin : T ^ (1 / 100 : ℝ) * (P * t) ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
    rw [hP, ht, ← Real.rpow_add valuation_subring_integral, ← Real.rpow_add valuation_subring_integral, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  nlinarith

theorem existence_of_constant_c : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, sieve_condition sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.field_sieve_data sc Q a) → Nonempty (w.field_sieve_data sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.field_sieve_data sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : structure_with_cell_distance_bound w sc q' (fun m μ => min (a m μ) θ), approximation_structure_zmod_equidistribution_main ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.field_sieve_data sc Q₂ a) → Nonempty (w.field_sieve_data sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_cell_distance_bound : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), approximation_structure_zmod_equidistribution_main h_cell_distance_bound) →
    ∀ {ζ : structure_with_cell_distance_bound w sc q a} {h_cell_bound_b : structure_with_cell_distance_bound w sc q fun m μ => min (a m μ) θ}
      {h_shifted_approx_struct : structure_with_cell_distance_bound w sc q fun m μ => a m μ - θ}, approximation_structure_zmod_equidistribution_main ζ → approximation_structure_zmod_equidistribution_main h_cell_bound_b → approximation_structure_zmod_equidistribution_main h_shifted_approx_struct →
    corner_distance_structure (scale_tower θ ζ.toapproximation_data_field_sieve_construction) h_shifted_approx_struct.toapproximation_data_field_sieve_construction (sieve_decay_power sc 4) := by
  obtain ⟨c, hc⟩ := sieve_error_lower_bound.main_sieve_error_bound_sieve_error_lower_bound
  refine ⟨c, ?_⟩
  rintro w sc q q' Q _ _ _ a θ hT hθ hdvd hq' hQ pair_second_component ⟨torsion_character_quotient_representation⟩ ⟨six_condition_conjunction_structure⟩ ⟨h_approx_cond_6⟩ hζ' Q₂ _ hQ₂ h_q2_ne_q ⟨hypothesis_destructured⟩ ⟨h_extra_46⟩ ⟨multiplicative_map_structure⟩
    ⟨h_cell_distance_bound, hbound_2⟩ ζ h_cell_bound_b h_shifted_approx_struct hζ h_transitive h_range_base
  intro X hX
  have h_j_bound_2 := hc (b := fun m μ => min (a m μ) θ) hT hθ (fun m μ => min_le_right _ _) hdvd hq' hQ pair_second_component hQ₂
    h_q2_ne_q ⟨six_condition_conjunction_structure⟩ ⟨h_extra_46⟩ hζ' h_transitive X hX
  have ideal_restriction_norm_bound := sieve_error_lower_bound.main_lower_bound_sieve_error_lower_bound hT hθ hQ pair_second_component hQ₂ h_q2_ne_q torsion_character_quotient_representation h_approx_cond_6 hypothesis_destructured hζ h_range_base hX
  have box_extension_bound : corner_distance_structure ζ.toapproximation_data_field_sieve_construction h_cell_bound_b.toapproximation_data_field_sieve_construction
      (√(energy_difference sc.n a fun m μ => min (a m μ) θ) + √(2 / sc.T + sieve_decay_power sc 2 ^ 2 / 50)) :=
    fun Y hY => closeness_of_characters_with_smoothness hQ pair_second_component hT torsion_character_quotient_representation six_condition_conjunction_structure multiplicative_map_structure hbound_2 hζ h_transitive hY
  rw [sieve_error_lower_bound.min_truncated_equals_subtracted torsion_character_quotient_representation θ] at box_extension_bound
  have h_k_g_snd := corner_distance_structure.scale_tower θ box_extension_bound X hX
  have boolean_component_weight : norm_from_origin ((scale_tower θ ζ.toapproximation_data_field_sieve_construction).Y X) ≤ √(weighted_integral_sum_additive_combinatorics_sieve sc.n (fun m μ => a m μ - θ) fun m μ => a m μ - θ) +
      √(2 / sc.T + sieve_decay_power sc 2 ^ 2 / 50) + sc.T ^ (-(1 / 20 : ℝ)) := by
    have distance_triangle_ineq : norm_from_origin ((scale_tower θ ζ.toapproximation_data_field_sieve_construction).Y X) ≤ dist ((scale_tower θ ζ.toapproximation_data_field_sieve_construction).Y X) ((scale_tower θ h_cell_bound_b.toapproximation_data_field_sieve_construction).Y X) +
        norm_from_origin ((scale_tower θ h_cell_bound_b.toapproximation_data_field_sieve_construction).Y X) := dist_triangle _ _ _
    linarith
  have hg : weighted_integral_sum_additive_combinatorics_sieve sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
    have hs : ∀ m μ, (fun m μ => a m μ - θ) m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(h_approx_cond_6.supp m μ h).1, lt_of_lt_of_le (h_approx_cond_6.supp m μ h).2 sc.lo_bounded_by_Y⟩
    exact (self_bound_by_log h_approx_cond_6.iterative_join.1 h_approx_cond_6.le_one h_r_bound_le_qy hs).trans hT.2.1
  have hsq := diophantine_approximation_bound_zmod_equidistribution_main hT.1 hg (h_range_base.sq_norm_eq_integral_sq X hX) (norm_nonneg_normed_cone_structure_3 _) boolean_component_weight ideal_restriction_norm_bound
  have hd : dist ((scale_tower θ ζ.toapproximation_data_field_sieve_construction).Y X) (h_shifted_approx_struct.Y X) ^ 2 ≤ sieve_decay_power sc 4 ^ 2 := by
    rw [dist_sq_expansion_normed_cone_structure]
    exact hsq
  have moller_character_formula := dist_nonneg (x := (scale_tower θ ζ.toapproximation_data_field_sieve_construction).Y X) (y := h_shifted_approx_struct.Y X)
  have he0 : 0 ≤ sieve_decay_power sc 4 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  nlinarith

end spectral_character_approximation.zmod_equidistribution_main
