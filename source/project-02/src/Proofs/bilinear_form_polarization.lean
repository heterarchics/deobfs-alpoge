import Proofs.height_defect_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

namespace half_module

variable {N : Type} [AddCommGroup N] [Module ℚ N]

theorem B_smul_left (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B (q • u) v = (q : ℝ) * B u v := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

theorem B_smul_right (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B u (q • v) = (q : ℝ) * B u v := by
  rw [map_smul, Rat.smul_def]

theorem det_and_inverse_germ_bound (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ u v, B u v = B v u) (P c D : N) :
    B ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) =
      B P P / 4 + B P c - B P D / 2 + B c c - B c D + B D D / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, B_smul_left, B_smul_right]
  rw [hs c P, hs D P, hs D c]
  push_cast
  ring

end half_module

theorem half_module : implication_axioms_rank_two_to_character := by
  intro hI hS K W N _ _ _ _ _ Z morphism_evaluation_at_points Q hQ hD comp_matrix_eq
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z morphism_evaluation_at_points
  obtain ⟨C, hC, hSp⟩ := hS K W N Z morphism_evaluation_at_points Q (Z.B Z.H (Z.c Q)) hQ
  have hh : 0 < Z.B Z.H Z.H := morphism_evaluation_at_points.q_cross_term.1
  by_contra h_not_le_4
  have hcon := not_le.mp h_not_le_4
  have hix : ∀ P, Z.B Z.H Z.H * Z.B P P ≤ Z.B Z.H P ^ 2 := fun P => by
    simpa using hidx 0 le_rfl P
  have z_h_pos : 0 < Z.B Z.H (Z.c Q) := by
    rcases comp_matrix_eq.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := hix (Z.c Q)
      rw [← h1] at this
      linarith only [this, mul_pos hh hD]
  have hadm : ∀ P, Z.algebraic_independence_bounding (Z.c Q - P) →
      Z.B Z.H P ≤ Z.B Z.H (Z.c Q) := fun P hP => by
    have := (morphism_evaluation_at_points.effective_hilbert_nullstellensatz_char_zero_reduction_valuation _ hP).2
    simp only [map_sub] at this
    linarith
  obtain ⟨S, hSd⟩ : ∃ S : Set ℝ,
      S = {r | ∃ P, Z.algebraic_independence_bounding (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧ r = Z.B P P} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Z.B Z.H (Z.c Q) ^ 2 / Z.B Z.H Z.H, ?_⟩
    rintro r hr
    rw [hSd] at hr
    obtain ⟨P, hP, h_sum_bound_24, rfl⟩ := hr
    have h1 := hadm P hP
    have h2 := hix P
    rw [le_div_iff₀ hh]
    linarith only [h2, mul_le_mul h1 h1 h_sum_bound_24 z_h_pos.le]
  have h_primcodable : Z.algebraic_independence_bounding (Z.c Q - Z.c Q) := by simpa using morphism_evaluation_at_points.zero
  have h_eval_in_a_3 : Z.B (Z.c Q) (Z.c Q) ∈ S := by rw [hSd]; exact ⟨Z.c Q, h_primcodable, comp_matrix_eq, rfl⟩
  have kernel_nonzero : S.Nonempty := ⟨_, h_eval_in_a_3⟩
  have h_pow_pos_4 : 0 < Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    div_pos (mul_pos hh hD) z_h_pos
  have hg : 0 < 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) := by linarith
  have spectrum_map_comp : 0 < 3 * (C + 1) := by linarith
  obtain ⟨x, hx0, hxr⟩ := exists_rat_btwn (lt_min (lt_min (div_pos hg spectrum_map_comp)
    (div_pos (by linarith : 0 < 2 * Z.B (Z.c Q) (Z.c Q)) spectrum_map_comp)) (div_pos h_pow_pos_4 hC))
  have hx1 : (x : ℝ) * (3 * (C + 1)) ≤ 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ spectrum_map_comp).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx2 : (x : ℝ) * (3 * (C + 1)) ≤ 2 * Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ spectrum_map_comp).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx3 : (x : ℝ) * C ≤ Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    (le_div_iff₀ hC).mp (hxr.le.trans (min_le_right _ _))
  have h_nonempty_6 : (0 : ℚ) < x := by exact_mod_cast hx0
  obtain ⟨P, hP, h_sum_bound_24, h_product_bound_6, primcodable_bound⟩ : ∃ P, Z.algebraic_independence_bounding (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧
      Z.B (Z.c Q) (Z.c Q) ≤ Z.B P P ∧ sSup S - (x : ℝ) ^ 2 < Z.B P P := by
    have x_sq_pos : 0 < (x : ℝ) ^ 2 := pow_pos hx0 2
    obtain ⟨r, hr, hlt⟩ :=
      exists_lt_of_lt_csSup kernel_nonzero (show sSup S - (x : ℝ) ^ 2 < sSup S by linarith)
    rw [hSd] at hr
    obtain ⟨P0, h0, h1, rfl⟩ := hr
    by_cases hc : Z.B (Z.c Q) (Z.c Q) ≤ Z.B P0 P0
    · exact ⟨P0, h0, h1, hc, hlt⟩
    · exact ⟨Z.c Q, h_primcodable, comp_matrix_eq, le_rfl, by linarith⟩
  have z_pos : 0 < Z.B P P := lt_of_lt_of_le hD h_product_bound_6
  have h_admissibility_2 := hadm P hP
  have h_bound_2 := hix P
  have hLP : Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) ≤ Z.B Z.H P := by
    rw [div_le_iff₀ z_h_pos]
    linarith only [h_bound_2, mul_le_mul_of_nonneg_left h_admissibility_2 h_sum_bound_24, mul_le_mul_of_nonneg_left h_product_bound_6 hh.le]
  have hfP : 0 < Z.B Z.f P := hcone Z.H P hh he z_pos h_sum_bound_24
  obtain ⟨X, h_deriv_continuous⟩ : ∃ X : N, X = (1 / 6 : ℚ) • P := ⟨_, rfl⟩
  have hfX : 0 < Z.B Z.f X := by
    rw [h_deriv_continuous]; simp only [map_smul, Rat.smul_def]; push_cast; linarith
  have h_idempotent_eq : Z.B X X = Z.B P P / 36 := by
    rw [h_deriv_continuous]; simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]; push_cast; ring
  have h_continuous_on_6 : Z.B Z.H X = Z.B Z.H P / 6 := by
    rw [h_deriv_continuous]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have gauss_theta_witness : Z.B P X = Z.B P P / 6 := by
    rw [h_deriv_continuous]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have h_matrix_exists : Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X := by rw [h_idempotent_eq]; linarith
  obtain ⟨m, hm, l, hl, hE⟩ := morphism_evaluation_at_points.two Q X hQ hfX h_matrix_exists
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨X', h_property_10, h_x_prime_prop, h_b_eq_div, h_xprime_fst⟩ : ∃ X' : N, Z.B X' X' = Z.B P P / 36 ∧
      |Z.B Z.H X'| ≤ Z.B Z.H (Z.c Q) ∧ Z.B P X' ≤ Z.B P P / 6 ∧
      Z.algebraic_independence_bounding ((m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X') := by
    rcases hE with hE | hE
    · refine ⟨X, h_idempotent_eq, ?_, gauss_theta_witness.le, ?_⟩
      · rw [h_continuous_on_6, abs_le]; constructor <;> linarith
      · have := morphism_evaluation_at_points.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
    · refine ⟨-X, ?_, ?_, ?_, ?_⟩
      · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact h_idempotent_eq
      · rw [map_neg, h_continuous_on_6, abs_neg, abs_le]; constructor <;> linarith
      · rw [map_neg, gauss_theta_witness]; linarith
      · have := morphism_evaluation_at_points.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
  obtain ⟨E, disc_formula⟩ : ∃ E : N, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X' :=
    ⟨_, rfl⟩
  rw [← disc_formula] at h_xprime_fst
  obtain ⟨h_idempotent, h_ring_hypothesis⟩ := hSp X' (by rw [h_property_10]; positivity) h_x_prime_prop m hm l hl E disc_formula h_xprime_fst
  have h_one_le_prod : Z.B P E = ((m : ℝ))⁻¹ * ∑ i, Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 + Z.B P X' := by
    rw [disc_formula]; simp only [map_add, map_sub, map_smul, map_sum, Rat.smul_def]; push_cast; ring
  have local_covering_condition : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) ≤ sSup S := by
    apply le_csSup hbdd
    rw [hSd]
    refine ⟨P - x • E, ?_, ?_, rfl⟩
    · have : Z.c Q - (P - x • E) = (Z.c Q - P) + x • E := by abel
      rw [this]; exact morphism_evaluation_at_points.add _ _ hP (morphism_evaluation_at_points.smul _ _ h_nonempty_6.le h_xprime_fst)
    · simp only [map_sub, map_smul, Rat.smul_def]
      linarith only [mul_le_mul_of_nonneg_left h_ring_hypothesis hx0.le, hx3, hLP]
  have exp_nilpotent_intertiner : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) =
      Z.B P P - 2 * x * Z.B P E + x ^ 2 * Z.B E E := by
    have := morphism_evaluation_at_points.symm E P
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
    rw [this]; ring
  have key : 0 < (x : ℝ) * (2 * Z.B P E + x * (C + 1)) := by
    linarith only [exp_nilpotent_intertiner, local_covering_condition, primcodable_bound, mul_le_mul_of_nonneg_left h_idempotent (sq_nonneg (x : ℝ))]
  have h_pos_5 : 0 < 2 * Z.B P E + x * (C + 1) := pos_of_mul_pos_right key hx0.le
  have h_m_le_n : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i : Fin m, (Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2) <
      ∑ i, Z.B P (Z.c (l i)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, Z.B P (Z.c (l i)) = m * ((m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i))) := by
      field_simp
    rw [this]
    have hlt : Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2 <
        (m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i)) := by
      linarith only [h_one_le_prod, h_pos_5, h_b_eq_div]
    exact mul_lt_mul_of_pos_left hlt h_m_le_n
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨T, h_poly_ideal⟩ : ∃ T : N, T = (1 / 2 : ℚ) • P + Z.c (l i) - (1 / 2 : ℚ) • Z.c Q := ⟨_, rfl⟩
  have primcodable_shift : Z.algebraic_independence_bounding (Z.c (l i) - T) := by
    have : Z.c (l i) - T = (1 / 2 : ℚ) • (Z.c Q - P) := by rw [h_poly_ideal, smul_sub]; abel
    rw [this]; exact morphism_evaluation_at_points.smul _ _ (by norm_num) hP
  have h1 := morphism_evaluation_at_points.step ⊥ (l i) bot_le (by rw [rank_in_subset, (hl i).2, finrank_bot]; norm_num)
  have h2 := morphism_evaluation_at_points.step (l i) Q (hl i).1 (by rw [rank_in_subset, (hl i).2, hQ]; norm_num)
  rw [morphism_evaluation_at_points.bot.1, morphism_evaluation_at_points.bot.2, sub_zero, sub_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h2
  have main_theorem_chain_2_main_implication_chains := morphism_evaluation_at_points.symm (Z.c Q) (Z.c (l i))
  have h_indep_family : Z.B T T = Z.B P P / 4 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 +
      Z.B (Z.c (l i)) (Z.c (l i)) - Z.B (Z.c (l i)) (Z.c Q) + Z.B (Z.c Q) (Z.c Q) / 4 := by
    rw [h_poly_ideal, half_module.det_and_inverse_germ_bound Z.B morphism_evaluation_at_points.symm]
  have wronskian_vanishing_membership : Z.B P T = Z.B P P / 2 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 := by
    rw [h_poly_ideal]; simp only [map_add, map_sub, map_smul, Rat.smul_def]; push_cast; ring
  have iterated_tower_bounds_2 : 0 < Z.B T T := by rw [h_indep_family]; linarith only [h1, h2, main_theorem_chain_2_main_implication_chains, hi, h_product_bound_6, hx1]
  have zbp_nonneg : 0 ≤ Z.B P T := by rw [wronskian_vanishing_membership]; linarith only [hi, h_product_bound_6, hx2]
  have h_exists_24 : 0 < Z.B Z.f T := hcone P T z_pos hfP iterated_tower_bounds_2 zbp_nonneg
  have := morphism_evaluation_at_points.line (l i) T (hl i).2 primcodable_shift h_exists_24
  linarith only [this, iterated_tower_bounds_2]

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
