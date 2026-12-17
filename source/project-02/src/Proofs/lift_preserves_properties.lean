module
public import Proofs.sum_of_logs_bound
public import Proofs.lift_growth_estimates

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor in
private theorem lift_preserves_property_1 (hPL : main_hypotheses_bundle_main_approximation_theorem) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : has_nat_size.entropy_admissibility G)
    (hC : finite_solution_bound G) (hF : weighted_family.pair_height_bound_height_bounds_transfer G) : schmidt_subspace_theorem_instance_1 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hcard, hg1, h_moller_cond, h7, one_le_g_g, hfin⟩ := frames_log_sum_bounds.lift_bound_with_log_factorial hL g (finrank ℚ F) hd
  obtain ⟨hfinite, h_forall_q_2⟩ := frames_log_sum_bounds.frames_finite_and_bounded hG hC hP
  let : Fintype (frames_log_sum_bounds.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + finrank ℚ F) := by have := hG.lower_tail_sup (g + 1); omega
  have card_lt_bound : Fintype.card (frames_log_sum_bounds.frames g P T) ≤ G^[2] (g + finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_forall_q_2.trans hcard
  obtain ⟨𝒢, h𝒢, log_bound_2⟩ := hF (G^[2] (g + finrank ℚ F)) P T (frames_log_sum_bounds.frames g P T) (fun β => β.1)
    (pair_bound_monotone hgg hP) hD card_lt_bound
    (fun β i => approx_monotone_in_bound_v2 hg1 (frames_log_sum_bounds.frame_element_satisfies_property hS hP (β.2.1 i))) (fun β => β.2.2)
  have symplectic_faithful : exponent_bound_membership (G' (g + finrank ℚ F)) (P.x ∘ T) z := hz
  rcases log_bound_2 F z h_moller_cond (fun f hf => symplectic_faithful f (evaluation_divisibility_monotone one_le_g_g (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (eval_vanishes_monotone one_le_g_g hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have exp_bound_mem : exponent_bound_membership (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => symplectic_faithful f (evaluation_divisibility_monotone h7 hf)
    have key := frames_log_sum_bounds.sum_of_logs_bound hPL hG hS hC hP hD z exp_bound_mem _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have gauss_valuation_on_polynomials : 1 / ((G^[2] (g + finrank ℚ F) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right gauss_valuation_on_polynomials hH
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) + (Real.log |(discr F : ℝ)| + G' (g + finrank ℚ F))
    linarith

open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor in
private theorem lift_preserves_property_2_2 (hPL : main_hypotheses_bundle_main_approximation_theorem) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : has_nat_size.entropy_admissibility G)
    (hC : finite_solution_bound G) (hF : constructible_set_conclusion_bundle.valuation_derivation_height_inequality G) : schmidt_subspace_theorem_instance_2 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  obtain ⟨hcard, hg1, h7, one_le_g_g, hfin⟩ := frames_log_sum_bounds.lift_growth_estimates_d1 hL g (finrank ℚ F)
  obtain ⟨hfinite, h_forall_q_2⟩ := frames_log_sum_bounds.frames_finite_and_bounded hG hC hP
  let : Fintype (frames_log_sum_bounds.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + 1) := by have := hG.lower_tail_sup (g + 1); omega
  have card_lt_bound : Fintype.card (frames_log_sum_bounds.frames g P T) ≤ G^[2] (g + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_forall_q_2.trans hcard
  obtain ⟨𝒢, h𝒢, log_bound_2⟩ := hF (G^[2] (g + 1)) P T (frames_log_sum_bounds.frames g P T) (fun β => β.1)
    (pair_bound_monotone hgg hP) hD card_lt_bound
    (fun β i => approx_monotone_in_bound_v2 hg1 (frames_log_sum_bounds.frame_element_satisfies_property hS hP (β.2.1 i))) (fun β => β.2.2)
  have symplectic_faithful : exponent_bound_membership (G' g) (P.x ∘ T) z := hz
  rcases log_bound_2 F z (fun f hf => symplectic_faithful f (evaluation_divisibility_monotone one_le_g_g (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (eval_vanishes_monotone one_le_g_g hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have exp_bound_mem : exponent_bound_membership (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => symplectic_faithful f (evaluation_divisibility_monotone h7 hf)
    have key := frames_log_sum_bounds.sum_of_logs_bound hPL hG hS hC hP hD z exp_bound_mem _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have gauss_valuation_on_polynomials : 1 / ((G^[2] (g + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right gauss_valuation_on_polynomials hH
    have l_pos := nonneg_log_discriminant F
    have nonvanishing_log_representation : 0 ≤ Real.log (g.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
    have h1 := mul_le_mul_of_nonneg_right hfin (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : 0 ≤ 2 * (finrank ℚ F : ℝ) * Real.log (g.factorial : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
    nlinarith

theorem lift_preserves_pair_properties_valuation_wronskian_derivation_main_3 : frames_log_sum_bounds := fun hPL _ _ hL hS hC =>
  ⟨lift_preserves_property_1 hPL hL hS hC, lift_preserves_property_2_2 hPL hL hS hC⟩

end bounded_height_framework.distance_completeness
