import Proofs.height_defect_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

namespace opaque_main_result_5

lemma aux_inequality_basic_case (h T d μ η r : ℝ) (hd : 0 ≤ d) (hη : 0 < η)
    (hr : 3 ≤ r) (mu_existence : μ * r ≤ d) (hS : h * T ≤ (μ + η) * d) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have h3 : 3 * μ ≤ d := by
    rcases le_or_gt 0 μ with h0 | h0
    · nlinarith
    · linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hd, mul_nonneg hη.le hd]

lemma aux_inequality_split_case (h T x d μ η : ℝ) (hη : 0 < η) (eta_le_one_2 : η ≤ 1)
    (hμ : -η ≤ μ) (hx : h * x ≤ η ^ 2) (hS : h * (T - x) ≤ (μ + η) * (d - μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left eta_le_one_2 hη.le
  nlinarith [sq_nonneg (2 * d - 3 * μ), sq_nonneg μ]

lemma aux_inequality_hx_bound (h x c2 u μ η : ℝ) (hh : 0 < h) (hη : 0 < η) (hμ : -η ≤ μ)
    (hu : u = μ * 2) (hdisc : h * (2 * x - c2) ≤ η) (hidx : h * c2 ≤ u ^ 2)
    (intertwining_structured_decomposition_partition_3 : 0 < c2 → 0 ≤ u → 3 * x ≤ c2) :
    h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2 := by
  subst hu
  by_cases hc : 0 < c2
  · by_cases hu0 : 0 ≤ μ * 2
    · have := mul_le_mul_of_nonneg_left (intertwining_structured_decomposition_partition_3 hc hu0) hh.le
      nlinarith [sq_nonneg η]
    · have hμ0 : μ < 0 := by linarith
      have : μ ^ 2 ≤ η ^ 2 := by nlinarith
      nlinarith
  · have : h * c2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hc)
    nlinarith [sq_nonneg μ, sq_nonneg η]

lemma aux_inequality_case_3mu_le_d (h T x d μ η : ℝ) (hd : 0 ≤ d) (hη : 0 < η) (eta_le_one_2 : η ≤ 1)
    (hμ : -η ≤ μ) (h3 : 3 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (μ + η) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left eta_le_one_2 hη.le
  have eval_one_neg_three_sum_twelve : 0 ≤ (d - μ) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le hd]

lemma aux_inequality_case_2mu_le_d_lt_3mu (h T x d μ η : ℝ) (hη : 0 < η) (eta_le_one_2 : η ≤ 1)
    (h3 : d < 3 * μ) (h2 : 2 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (d - 2 * μ) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left eta_le_one_2 hη.le
  have eval_one_neg_three_sum_twelve : 0 ≤ (4 * μ - d) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le (show 0 ≤ d by linarith)]

end opaque_main_result_5

theorem opaque_main_result_5 : weight_exponent_support_bounds := by
  intro hI hF hS hP K W N _ _ _ _ _ Z morphism_evaluation_at_points
  have : Module.Finite K W := morphism_evaluation_at_points.fin
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z morphism_evaluation_at_points
  have hh : 0 < Z.B Z.H Z.H := morphism_evaluation_at_points.q_cross_term.1
  have main_theorem_assembly_3 : ∀ A A' : Submodule K W,
      sup_value Z 0 A A' = Z.B Z.H (Z.c A') - Z.B Z.H (Z.c A) := by
    intro A A'; simp [sup_value]
  have hd : 0 ≤ Z.B Z.H (Z.c ⊤) := by
    have := morphism_evaluation_at_points.pos ⊥; rwa [morphism_evaluation_at_points.bot.1, map_zero] at this
  by_cases htop : (⊤ : Submodule K W) = ⊥
  · rw [htop, morphism_evaluation_at_points.bot.1, morphism_evaluation_at_points.bot.2]; simp
  apply le_of_forall_pos_le_add
  intro ε hε
  have h_pos_linear_comb : 0 < 3 * Z.B Z.H (Z.c ⊤) + 14 := by linarith
  obtain ⟨η, hη, eta_le_one_2, h_eta_witness⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) ≤ ε := by
    refine ⟨min 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14)), lt_min one_pos (div_pos hε h_pos_linear_comb),
      min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14))
    rwa [le_div_iff₀ h_pos_linear_comb] at this
  suffices key : 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2 +
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) by linarith
  obtain ⟨A1, μ, hlt, h_cubic_bound_4, hμ, cubic_diophantine_bound_for_helper_fn, h_covering_5, hdisc⟩ :=
    hF K W N Z morphism_evaluation_at_points ⊥ (fun e => htop e.symm) η hη
  have hrk : rank_in_subset (⊥ : Submodule K W) A1 = (finrank K A1 : ℝ) := by
    simp [rank_in_subset, finrank_bot]
  rw [main_theorem_assembly_3, morphism_evaluation_at_points.bot.1, map_zero, sub_zero, hrk] at h_cubic_bound_4
  simp only [affine_ratio_map, hrk, morphism_evaluation_at_points.bot.1, morphism_evaluation_at_points.bot.2, sub_zero] at hdisc
  have hr0 : 0 < finrank K A1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_bot] at this
  have h_morphism_eval_5 := morphism_evaluation_at_points.pos A1
  have hidx1 : Z.B Z.H Z.H * Z.B (Z.c A1) (Z.c A1) ≤ Z.B Z.H (Z.c A1) ^ 2 := by
    have := hidx 0 le_rfl (Z.c A1)
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  rcases (by omega : finrank K A1 = 1 ∨ finrank K A1 = 2 ∨ 3 ≤ finrank K A1)
    with hr | hr | hr
  ·
    rw [hr, Nat.cast_one, mul_one] at h_cubic_bound_4
    have reduce_polynomial_identity_to_S := morphism_evaluation_at_points.step ⊥ A1 bot_le (by rw [hrk, hr, Nat.cast_one])
    rw [morphism_evaluation_at_points.bot.1, morphism_evaluation_at_points.bot.2, sub_zero, sub_zero] at reduce_polynomial_identity_to_S
    have has_deriv_at_smul_single := morphism_evaluation_at_points.line A1 (Z.c A1) hr (by rw [sub_self]; exact morphism_evaluation_at_points.zero)
    have hx : Z.B Z.H Z.H * Z.ch A1 ≤ η ^ 2 := by
      rw [reduce_polynomial_identity_to_S]
      by_cases hc : Z.B (Z.c A1) (Z.c A1) ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hc, sq_nonneg η]
      · replace hc := not_le.mp hc
        have hf : Z.B Z.f (Z.c A1) ≤ 0 := by
          by_contra hf; replace hf := not_le.mp hf; exact absurd (has_deriv_at_smul_single hf) (not_le.mpr hc)
        have hu : Z.B Z.H (Z.c A1) < 0 := by
          by_contra hu; replace hu := not_lt.mp hu
          have := hcone Z.H (Z.c A1) hh he hc hu; linarith
        nlinarith
    have hs1 := hS K W N Z morphism_evaluation_at_points A1 (μ + η) h_covering_5
    rw [main_theorem_assembly_3, h_cubic_bound_4] at hs1
    exact opaque_main_result_5.aux_inequality_split_case _ _ _ _ μ η hη eta_le_one_2 hμ hx hs1
  ·
    rw [hr, Nat.cast_ofNat] at h_cubic_bound_4 hdisc
    have hx := opaque_main_result_5.aux_inequality_hx_bound _ _ _ _ μ η hh hη hμ h_cubic_bound_4 hdisc hidx1
      (hP K W N Z morphism_evaluation_at_points A1 hr)
    by_cases h3 : 3 * μ ≤ Z.B Z.H (Z.c ⊤)
    · have hs1 := hS K W N Z morphism_evaluation_at_points A1 (μ + η) h_covering_5
      rw [main_theorem_assembly_3, h_cubic_bound_4, mul_comm μ 2] at hs1
      exact opaque_main_result_5.aux_inequality_case_3mu_le_d _ _ _ _ μ η hd hη eta_le_one_2 hμ h3 hx hs1
    · replace h3 := not_le.mp h3
      have h2 : 2 * μ ≤ Z.B Z.H (Z.c ⊤) := by linarith
      have hyp : ∀ A'', A1 ≤ A'' →
          sup_value Z 0 A1 A'' ≤ (Z.B Z.H (Z.c ⊤) - 2 * μ) * rank_in_subset A1 A'' := by
        intro A'' h_a_double_prime
        rw [main_theorem_assembly_3]
        rcases eq_or_lt_of_le h_a_double_prime with heq | hlt'
        · subst heq; simp [rank_in_subset]
        · have h_finrank_lt := Submodule.finrank_lt_finrank_of_lt hlt'
          have h1 : 1 ≤ rank_in_subset A1 A'' := by
            unfold rank_in_subset
            have : (finrank K A1 : ℝ) + 1 ≤ finrank K A'' := by exact_mod_cast h_finrank_lt
            linarith
          have := morphism_evaluation_at_points.pos A''
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
      have hs1 := hS K W N Z morphism_evaluation_at_points A1 _ hyp
      rw [main_theorem_assembly_3, h_cubic_bound_4, mul_comm μ 2] at hs1
      exact opaque_main_result_5.aux_inequality_case_2mu_le_d_lt_3mu _ _ _ _ μ η hη eta_le_one_2 h3 h2 hx hs1
  ·
    have hs1 := hS K W N Z morphism_evaluation_at_points ⊥ (μ + η) cubic_diophantine_bound_for_helper_fn
    rw [main_theorem_assembly_3, morphism_evaluation_at_points.bot.1, morphism_evaluation_at_points.bot.2, map_zero, sub_zero, sub_zero] at hs1
    have hr' : (3 : ℝ) ≤ finrank K A1 := by exact_mod_cast hr
    exact opaque_main_result_5.aux_inequality_basic_case _ _ _ μ η _ hd hη hr' (h_cubic_bound_4 ▸ h_morphism_eval_5) hs1

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
