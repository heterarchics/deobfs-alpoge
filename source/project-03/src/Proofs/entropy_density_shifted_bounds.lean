module
public import Proofs.uniform_approximation_chain
public import Proofs.entropy_mutual_information_2
public import Proofs.entropy_partition_identities
public import Proofs.entropy_fiber_cardinality
public import Proofs.valuation_ball_good_sigma
public import Proofs.fiber_product_set

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real NumberField IsDedekindDomain Module diophantine_approximation_height_bounds
open scoped Pointwise Classical

private theorem positive_log_implies_gt_one {y : WithZero (Multiplicative ℤ)} (hy : 0 < WithZero.log y) : 1 < y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← WithZero.exp_log hy0]
  exact WithZero.one_lt_exp_iff.mpr hy

private theorem finite_nonzero_height_one_primes {K : Type} [Field K] [NumberField K] (x : K) :
    {q : HeightOneSpectrum (𝓞 K) | valuation_log_val q x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, valuation_log_val] at hq
  rcases lt_or_gt_of_ne hq with h | h
  · left
    exact positive_log_implies_gt_one (by omega)
  · right
    show 1 < q.valuation K x⁻¹
    apply positive_log_implies_gt_one
    rw [map_inv₀, WithZero.log_inv]
    omega

private theorem monotone_in_parameters_entropy_density_shifted_bounds {K : Type} [Field K] [NumberField K] {κ κ' K₁ K₁' : ℝ} {R₀ : ℕ} (hκ : κ' ≤ κ)
    (hK : K₁ ≤ K₁') (hT : lattice_reduction_core K κ K₁ R₀) : lattice_reduction_core K κ' K₁' R₀ := by
  obtain ⟨T, wt, S, Δ, m, kernel_nonzero, hwt, hsum, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_det_norm_lower_bound, hS⟩ := hT
  refine ⟨T, wt, S, Δ, m, kernel_nonzero, hwt, hsum, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_det_norm_lower_bound, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), hκ.trans h3⟩

private theorem pow_two_bound {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * b ≤ 2 ^ c :=
  (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)

theorem is_entropy_density_shifted_bounds : main_chain_implication_entropy_density_shifted_bounds := by
  intro intro_param lift_to_QD lam_and_J_eventual_bounds h_lift_5 h_coeff_bound_21 n u R₀ hu hR₀ K _ _ total_coeff_degree A B C N hA hB hC h_poly_coeff_nonneg valuation_compat_3 hAN hBN h_c0_le_n hN
    hAB hAC
  obtain ⟨s, hs⟩ : ∃ s, s = 70 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (16000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, h_ratio_quantity_eq⟩ : ∃ X, X = 3 * 10 ^ 8 * (n + 1) ^ 2 := ⟨_, rfl⟩
  rw [← h_ratio_quantity_eq] at hu
  have hX : X = 300000000 * m := by rw [h_ratio_quantity_eq, hm]; norm_num
  have hnm : n + 1 ≤ m := hm ▸ Nat.le_self_pow (by norm_num) _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = 4900 * m := by rw [hs, hm]; ring
  have morphism_evaluation_at_points : 2 ^ 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hu
  have hY : 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans morphism_evaluation_at_points
  have spectrum_map_composition_2 : 2000000000000 * m ≤ u :=
    (Nat.mul_le_mul_right m (by norm_num : 2000000000000 ≤ 2 ^ 41)).trans ((pow_two_bound (by omega)).trans hY)
  have zmod_two_2 : 2 ^ (50 * s) * (120 * (n + 1)) ≤ u := (pow_two_bound (by omega)).trans hY
  have coord_projection_conv : t ≤ u := by
    rw [ht]; exact (Nat.pow_le_pow_right (by norm_num) (by rw [pfaffian_as_determinant_of_submatrix]; omega)).trans hY
  have ext_2 : 2 ^ 2 ^ (200 * t ^ 3) ≤ u := by
    have h1 : 200 * t ^ 3 ≤ 2 ^ X := by
      rw [ht, ← pow_mul]
      calc 200 * 2 ^ (16000 * s ^ 2 * 3) ≤ 2 ^ 8 * 2 ^ (16000 * s ^ 2 * 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (8 + 16000 * s ^ 2 * 3) := by rw [pow_add]
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by rw [pfaffian_as_determinant_of_submatrix]; omega)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)).trans hu
  have hst : s ≤ t := Nat.lt_two_pow_self.le.trans (ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [pfaffian_as_determinant_of_submatrix]; omega))
  have h_pow_le_t_2 : 2 ^ (50 * s) ≤ t := ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [pfaffian_as_determinant_of_submatrix]; omega)
  set η : ℝ := 1 / ((n : ℝ) + 1) with hη
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_cc_nonzero : 0 < η := by positivity
  have eta_le_one_2 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have h_rs_bound : (s : ℝ) = 70 * ((n : ℝ) + 1) := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [h_rs_bound]; positivity
  have log_bound_4 : (t : ℝ) = 2 ^ (16000 * s ^ 2) := by rw [ht]; push_cast; ring
  have hε0 : 0 < η / 70 := by positivity
  have epsilon_minus_one_mem : η / 70 ≤ 1 := by linarith
  have w_nhds_subset : 1 ≤ η / 70 * s := le_of_eq (by rw [h_rs_bound, hη]; field_simp)
  have h_theta_bound_9 : 1 ≤ η * s := by
    have : η * s = 70 := by rw [h_rs_bound, hη]; field_simp
    linarith
  have h_nonneg_expression : (0 : ℝ) < 1 / 2 ^ (50 * s) := by positivity
  have h_softplus_cont_diff : (1 : ℝ) / 2 ^ (50 * s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by rw [log_bound_4]; positivity
  have epsilon_tendsto_zero : 1 ≤ η / 70 * t := by
    have : η / 70 * t = t / s := by rw [h_rs_bound, hη]; field_simp
    rw [this, le_div_iff₀ hs0, one_mul]; exact_mod_cast hst
  have aeval_comp_eq : 1 ≤ 1 / 2 ^ (50 * s) * (t : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h_pow_le_t_2
  have h_weierstrass_bound : product_entropy_bound_with_collision (η / 70) (1 / 2 ^ (50 * s)) := intro_param s (η / 70) epsilon_minus_one_mem w_nhds_subset
  have h_measure_condition : sumset_product_measure_condition (η / 70) (1 / (t : ℝ)) t := by rw [log_bound_4]; exact lift_to_QD s (η / 70) epsilon_minus_one_mem w_nhds_subset
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast (Nat.one_le_two_pow.trans hY)
  have norm_eq_a : 2 ^ (u + 2) ^ 3 ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hN
  have h_sc_reaches : (10 * R₀) ^ (10 * (n + 1)) ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
  have height_log_bound_3 : ((u : ℝ) + 2) ^ 3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((u + 2) ^ 3) ≤ N by exact_mod_cast norm_eq_a)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have log_b_nonneg : 10 * ((n : ℝ) + 1) * Real.log (10 * R₀) ≤ Real.log N := by
    have h := Real.log_le_log (by positivity)
      (show (10 * (R₀ : ℝ)) ^ (10 * (n + 1)) ≤ N by exact_mod_cast h_sc_reaches)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have h_log_two_nonneg := Real.log_two_gt_d9
  have h_cube_nonneg : (0 : ℝ) ≤ ((u : ℝ) + 2) ^ 3 := by positivity
  have half_r_s_eq : ((u : ℝ) + 2) ^ 3 / 2 ≤ Real.log N := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ Real.log 2) h_cube_nonneg
    linarith
  have h_log_height_eq_4 : (u : ℝ) / 2 ≤ Real.log N := by
    have h1 : (u : ℝ) + 2 ≤ ((u : ℝ) + 2) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hd : (finrank ℚ K : ℝ) ≤ u := by exact_mod_cast total_coeff_degree
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_log_nonneg_22 : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have log_le_id_2 : Real.log (2 * (finrank ℚ K : ℝ) + 2) ≤ 2 * u + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (finrank ℚ K : ℝ) + 2); linarith
  have u_lower_bound : 2000000000000 * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have : ((2000000000000 * m : ℕ) : ℝ) ≤ u := by exact_mod_cast spectrum_map_composition_2
    rw [hm] at this; push_cast at this; exact this
  have h_deriv_degree_le : 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N := by
    have hq : ((u : ℝ) + 1) * (2 * u + 1) ≤ 2 * ((u : ℝ) + 2) ^ 2 := by nlinarith
    have hM : 490000000000 * ((n : ℝ) + 1) ^ 2 ≤ ((u : ℝ) + 2) / 4 := by linarith
    calc 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2)
        ≤ 10 ^ 8 * (s : ℝ) ^ 2 * ((u : ℝ) + 1) * (2 * u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) log_le_id_2 h_log_nonneg_22 (by positivity)
      _ = 490000000000 * ((n : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * (2 * u + 1)) := by rw [h_rs_bound]; ring
      _ ≤ ((u : ℝ) + 2) / 4 * (2 * ((u : ℝ) + 2) ^ 2) := mul_le_mul hM hq (by positivity) (by positivity)
      _ = ((u : ℝ) + 2) ^ 3 / 2 := by ring
      _ ≤ Real.log N := half_r_s_eq
  have hstart := lam_and_J_eventual_bounds s η eta_le_one_2 h_theta_bound_9 K A B C N hA hB hC h_poly_coeff_nonneg valuation_compat_3 hAN hBN h_c0_le_n h_deriv_degree_le hAB
  have hR : Real.log (10 * R₀) ≤ η * Real.log N / 10 := by
    rw [hη, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have h_nonneg_product_4 : 60 / (1 / 2 ^ (50 * s) * η) ≤ Real.log N := by
    have term_qkqgjr : (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) ≤ u := by exact_mod_cast zmod_two_2
    have : 60 / (1 / (2 : ℝ) ^ (50 * s) * η) = (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) / 2 := by
      rw [hη]; field_simp; ring
    rw [this]; linarith
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let P : Finset (HeightOneSpectrum (𝓞 K)) :=
    insert ⟨p, hp, hp0⟩ ((A ∪ C).biUnion fun x => (finite_nonzero_height_one_primes x).toFinset)
  have hP : P.Nonempty := insert_nonempty _ _
  have shift_span_pair_third : ∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_log_val q x = 0 := by
    intro q hq x hx
    by_contra h
    exact hq (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr h⟩))
  obtain ⟨σ, h_main_result_6, hσ⟩ := main_result_29 main_entropy_theorem decomposition_existence_entropy_axioms_and_sumset_bounds_2 fiber_card η (1 / 2 ^ (50 * s)) R₀ K P A B C N (log_height_setoid K)
    h_cc_nonzero eta_le_one_2 h_nonneg_expression h_softplus_cont_diff hR₀ hA hB hC h_poly_coeff_nonneg valuation_compat_3 hAN hBN h_c0_le_n hP shift_span_pair_third hR h_nonneg_product_4 hstart hAB hAC
  have pred_trace := height_one_spectrum_weighted_condition_result (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t (1 / 2 ^ 2 ^ (200 * t ^ 3)) R₀ K P A B C σ h_nonneg_expression h_softplus_cont_diff hR₀
    hB hC h_poly_coeff_nonneg valuation_compat_3 shift_span_pair_third h_main_result_6 hσ fun q hq => by
      obtain ⟨Δ, m', hΔ⟩ := h_lift_5 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t hε0 epsilon_minus_one_mem (by positivity) height_of_finite_family_nonneg h_measure_condition R₀ K P
        A B C σ hB hC h_poly_coeff_nonneg valuation_compat_3 hσ q hq
      exact ⟨Δ, m', hΔ, h_coeff_bound_21 t (η / 70) (1 / 2 ^ (50 * s)) epsilon_tendsto_zero aeval_comp_eq h_weierstrass_bound R₀ K P A B C σ hB hC valuation_compat_3 hσ q hq Δ m' hΔ⟩
  refine monotone_in_parameters_entropy_density_shifted_bounds ?_ (by exact_mod_cast coord_projection_conv) pred_trace
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ext_2)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
