import Proofs.frame_region_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module lattice_reduction_core frame_region_valuation
open scoped NNReal Classical

theorem height_implication_chain_eight : height_degree_bounds := by
  intro hC hA hB h_cond_3 hL L Ω F _ _ _ _ _ _ t ht hg C x h hh E hE
  obtain ⟨μ, hμ, im_eq_neg_c_sq, rfl⟩ := hh
  have hM := hA.mean L Ω t ht
  have h_valuation_bound_4 := hA.degree L Ω t ht F F F
  have hg2 : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
  have h_poly_comb_prop : 0 ≤ E x := Finsupp.le_def.mp hE x
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 + E.degree_2.natAbs + 2 * genus_2 Ω F := ⟨_, rfl⟩
  have total_coeff_degree : ∀ m ≥ N, 2 * (genus_2 Ω F : ℤ) ≤ (m • C.X.K + -E).degree_2 := by
    intro m hm
    rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.valuation_neg_reduced_basis_valuation, hC.rank_formula_3 Ω F C.X]
    have : E.degree_2 ≤ (E.degree_2.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  choose u hu hl using fun r : ℕ => nonvanishing_element_in_frame_region hC h_cond_3 C.X x (N + r) E (total_coeff_degree _ (by omega))
  refine ⟨∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * step_mean (fun b => neg_log (μ b)) - norm_of_vector (C.ν (N + r)) (u r)|,
    N, fun n hn => ?_⟩
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < 3 ∧ n = N + r + 3 * j :=
    ⟨((n - N) % 3).toNat, ((n - N) / 3).toNat, by omega, by omega⟩
  have hc : ((N + r : ℤ) : ℝ) * step_mean (fun b => neg_log (μ b)) - norm_of_vector (C.ν (N + r)) (u r) ≤
      ∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * step_mean (fun b => neg_log (μ b)) - norm_of_vector (C.ν (N + r)) (u r)| :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun r : ℕ => |((N + r : ℤ) : ℝ) * step_mean (fun b => neg_log (μ b)) - norm_of_vector (C.ν (N + r)) (u r)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have nonvanishing_on_closed_ball := hu r
  have ball_image_subset := hl r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = N + r := ⟨_, rfl⟩
  rw [← hm] at hc nonvanishing_on_closed_ball ball_image_subset ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = dual_coefficient_map C.X m x.frame_K_of_other_place x (E x) (u r) := ⟨_, rfl⟩
  rw [← ha] at ball_image_subset
  have exponential_inverse_for_level_two : 2 ≤ m := by omega
  have hu0 : u r ∈ C.X.R m 0 := frame_region_monotonicity hC C.X m hE nonvanishing_on_closed_ball
  obtain ⟨lm, hlm⟩ := linear_map_existence_for_valuation hC h_cond_3 C.X x m (E x)
  have u_ne_zero : u r ≠ 0 := fun h0 => ball_image_subset (by rw [ha, ← hlm, h0, map_zero])
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, hs⟩ := (hμ b).unit
    rw [hb] at hs
    simp at hs
  have hba : ∀ b : ring_hom_data L t, b.1 a ≠ 0 := fun b => (map_ne_zero b.1).mpr ball_image_subset
  have h_nonneg_7 : ∀ b, C.ν m b (u r) ≠ 0 := by
    intro b h0
    have bound_monotone_exponent := (hμ b).upper m (by omega) (E x).toNat (u r) hu0 (by
      rw [Int.toNat_of_nonneg h_poly_comb_prop]
      exact (valuation_index_congruence (by simp; ring)).mp (((mem_radius_iff_le_one hC C.X m (-E) (u r)).mp nonvanishing_on_closed_ball) x))
    rw [Int.toNat_of_nonneg h_poly_comb_prop, ← ha] at bound_monotone_exponent
    change _ ≤ C.ν m b (u r) at bound_monotone_exponent
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at bound_monotone_exponent
    rcases bound_monotone_exponent with h1 | h1
    · exact hba b h1
    · exact zpow_ne_zero _ (hμ0 b) h1
  obtain ⟨φ, hφ⟩ : ∃ φ : ring_hom_data L t → ℝ≥0, φ = fun b => C.ν m b (u r) * (μ b ^ 3) ^ j * (b.1 a)⁻¹ :=
    ⟨_, rfl⟩
  have phi_bound : ∀ b, φ b ≠ 0 := fun b => by
    rw [hφ]
    exact mul_ne_zero (mul_ne_zero (h_nonneg_7 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b))
  have h_log_cubed_eq_4 : (fun b => neg_log (φ b)) =
      fun b => neg_log (C.ν m b (u r)) + (3 * j : ℝ) * neg_log (μ b) + (-1) * neg_log (b.1 a) := by
    funext b
    rw [hφ, log_mul_nonneg (mul_ne_zero (h_nonneg_7 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b)),
      log_mul_nonneg (h_nonneg_7 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b))), log_pow_nonneg, log_pow_nonneg, valuation_inv_reduced_basis_valuation]
    push_cast
    ring
  have sc_from_ack_two : finite_dg_structure fun b => neg_log (C.ν m b (u r)) :=
    (h_valuation_bound_4.line (C.ν m) (C.X.R m 0) (u r) (hB L Ω F t ht hg C m exponential_inverse_for_level_two).1 hu0 u_ne_zero).1
  have filter_bilinear_form_step := (hM.product a ball_image_subset).1
  have sM : finite_dg_structure ((3 * j : ℝ) • fun b : ring_hom_data L t => neg_log (μ b)) :=
    hM.map₂ (fun p _ => (3 * j : ℝ) * p) _ _ (by simp) im_eq_neg_c_sq im_eq_neg_c_sq
  have h_finite_dg_2 : finite_dg_structure ((-1 : ℝ) • fun b : ring_hom_data L t => neg_log (b.1 a)) :=
    hM.map₂ (fun p _ => (-1) * p) _ _ (by simp) filter_bilinear_form_step filter_bilinear_form_step
  have h_finite_dg : finite_dg_structure ((fun b => neg_log (C.ν m b (u r))) + (3 * j : ℝ) • fun b : ring_hom_data L t => neg_log (μ b)) :=
    hM.map₂ (· + ·) _ _ (by simp) sc_from_ack_two sM
  have h_phi_compat : (fun b => neg_log (φ b)) = ((fun b => neg_log (C.ν m b (u r))) + (3 * j : ℝ) • fun b : ring_hom_data L t => neg_log (μ b)) +
      (-1 : ℝ) • fun b : ring_hom_data L t => neg_log (b.1 a) := by
    rw [h_log_cubed_eq_4]
    funext b
    simp [smul_eq_mul]
  have h_cont_diff_eventually : finite_dg_structure fun b => neg_log (φ b) := by
    rw [h_phi_compat]
    exact hM.map₂ (· + ·) _ _ (by simp) h_finite_dg h_finite_dg_2
  have h_sieve_weight : step_mean (fun b => neg_log (φ b)) = norm_of_vector (C.ν m) (u r) + (3 * j : ℝ) * step_mean (fun b => neg_log (μ b)) := by
    rw [h_phi_compat, hM.integral_axioms_2.add _ _ h_finite_dg h_finite_dg_2, hM.integral_axioms_2.add _ _ sc_from_ack_two sM, hM.integral_axioms_2.smul _ _ im_eq_neg_c_sq,
      hM.integral_axioms_2.smul _ _ filter_bilinear_form_step, (hM.product a ball_image_subset).2]
    simp [norm_of_vector]
  obtain ⟨l, hlq⟩ := linear_map_existence_for_valuation hC h_cond_3 C.X x (m + 3 * j) (E x)
  have h_cross_bound : ∀ b : ring_hom_data L t, ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R 3 0,
      C.ν (n + 3) b (q * q') ≤ C.ν n b q * C.ν 3 b q' := fun b n hn q hq q' hq' =>
    ((hB L Ω F t ht hg C n hn).2.2.2.2 3 (by norm_num) b q hq q' hq').1
  have hwit : ∀ b : ring_hom_data L t, ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 ∧
      C.ν (m + 3 * j) b v ≤ b.1 (l v) * φ b := by
    intro b
    obtain ⟨s, hs, hs1, hsμ⟩ := (hμ b).unit
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := power_product_valuation_bound hC h_cond_3 C.X x (fun n q => C.ν n b q) (h_cross_bound b) exponential_inverse_for_level_two hE nonvanishing_on_closed_ball hs j
    rw [← ha] at degree_formula_local_embedding_approximation
    have hcs : b.1 (dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 s) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsμ
      exact zero_ne_one hsμ
    refine ⟨u r * s ^ j, ceiling_quotient_formula, ?_, ?_⟩
    · rw [hlq, degree_formula_local_embedding_approximation]
      exact mul_ne_zero ball_image_subset (pow_ne_zero _ fun h0 => hcs (by rw [h0, map_zero]))
    · rw [hlq, degree_formula_local_embedding_approximation]
      have e1 : b.1 a * (b.1 a)⁻¹ = 1 := mul_inv_cancel₀ (hba b)
      calc C.ν (m + 3 * j) b (u r * s ^ j) ≤ C.ν m b (u r) * C.ν 3 b s ^ j := unit_shift_lemma
        _ ≤ C.ν m b (u r) := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs1)
        _ = C.ν m b (u r) * (b.1 (dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 s) * μ b ^ 3) ^ j * (b.1 a * (b.1 a)⁻¹) := by
          rw [hsμ, one_pow, mul_one, e1, mul_one]
        _ = b.1 (a * dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 s ^ j) * φ b := by
          rw [hφ, map_mul, map_pow]
          ring
  have frame_mono_sub := h_valuation_bound_4.sub (C.ν (m + 3 * j)) _ _ (hB L Ω F t ht hg C (m + 3 * j) (by omega)).1 (frame_region_monotonicity hC C.X _ hE)
  have hex : ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 := by
    obtain ⟨v, frame_derivative_formula, hv'⟩ := nonvanishing_element_in_frame_region hC h_cond_3 C.X x (m + 3 * j) E (total_coeff_degree _ (by omega))
    exact ⟨v, frame_derivative_formula, by rw [hlq]; exact hv'⟩
  have key := ((hL L Ω t ht F (C.ν (m + 3 * j)) _ l φ frame_mono_sub hex phi_bound).2 h_cont_diff_eventually).2 hwit
  have existence_of_differentiable_determinant_function : C.X.R (m + 3 * j) (-E) ⊓ LinearMap.ker l = C.X.R (m + 3 * j) (-(E + Finsupp.single x 1)) := by
    ext q
    rw [Submodule.mem_inf, LinearMap.mem_ker, hlq, frame_region_single_update hC h_cond_3]
  rw [existence_of_differentiable_determinant_function, h_sieve_weight] at key
  unfold sup_value
  push_cast at hc ⊢
  linarith

end bounded_height_framework.reduced_basis_valuation.Height
