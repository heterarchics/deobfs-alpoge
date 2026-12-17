import Proofs.integral_value_algebra

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem intermediate_result_proof : intermediate_prop_a := by
  intro k hF hA hN hG hR hI hV L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ σ₀ hs h_convolution hd
  have hC := k.def_X
  have h := k.local_existence_main ht
  obtain ⟨Z, derivation_pair_in_closure, total_scale⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l, l1, -, q_times_H1_times_exp_le_H1_pi⟩ := hR L Ω F t ht ι s hs0 Z derivation_pair_in_closure
  have hσ := (total_scale l l1).1
  have h1 := fun b => (hA L Ω F t ht ι s hs0 b).1 l
  generalize linear_combination_valuation_implication_chains Ω s l = σ at hσ q_times_H1_times_exp_le_H1_pi h1
  rw [(hI L Ω F t ht ι s hs0 ι s Φ Φ σ₀ σ hs hs hs hs h_convolution).2 hσ]
  have p := (((hF L Ω F t ht ι s hs0).2.2.2.1 σ hσ.1).2).1 hσ.2.1
  have hz : ∀ y ∈ (valuation_sum_construction Ω s σ).support, valuation_sum_construction Ω s σ y = 1 := fun y hy => by
    have h2 := Finsupp.mem_support_iff.1 hy
    have h3 := q_times_H1_times_exp_le_H1_pi y
    have h4 : (0 : ℤ) ≤ _ := p y
    omega
  have e1 : ∑ y ∈ (valuation_sum_construction Ω s σ).support, Finsupp.single y 1 = valuation_sum_construction Ω s σ :=
    (Finset.sum_congr rfl fun y hy => by rw [hz y hy]).trans (Finsupp.sum_single _)
  have h0 : ∀ b : ring_hom_data L t, inf_coefficient_bound s 1 b.1 σ ≠ 0 := fun b => by
    obtain ⟨c, c1, c2, -⟩ := (((hA L Ω F t ht ι s hs0 b).2 1).2 σ (by simpa using hσ.2.1)).1 hσ.1
    exact c2 ▸ (map_ne_zero _).2 c1
  have hm := integral_of_sigma_evaluation k hN ht hs0 hσ.1 hσ.2.1
  have frame_derivative_formula := (has_integral_value.zero_2 h).le h hm fun b => valuation_one_eq_zero_reduced_basis_valuation ▸ valuation_antitone_reduced_basis_valuation_2 (pos_iff_ne_zero.2 (h0 b)) (h1 b)
  have step : ∀ n : ℕ, volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s (n + 1) b.1) (bounded_element_submodule Ω ((n + 1) • neg_low_s Ω s)) ≤
      volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s)) + (n + 1) * color_count L t s s σ := fun n => by
    have a1 := hV L Ω F t ht ι s hs0 (n + 1) (valuation_sum_construction Ω s σ).support
    rw [e1] at a1
    have hi : ∀ φ, σ * φ ∈ bounded_element_submodule Ω ((n + 1) • neg_low_s Ω s - valuation_sum_construction Ω s σ) ↔ φ ∈ bounded_element_submodule Ω (n • neg_low_s Ω s) := fun φ => by
      rcases eq_or_ne φ 0 with rfl | hφ
      · simp
      rw [hC.valuation_ring_membership, hC.valuation_ring_membership]
      refine forall_congr' fun x => ?_
      rw [x.iff_le_valuation hφ, x.iff_le_valuation (mul_ne_zero hσ.1 hφ), hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ hσ.1 hφ, succ_nsmul, valuation_sum_construction,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 hσ.1]
      omega
    have hW : (bounded_element_submodule Ω ((n + 1) • neg_low_s Ω s - valuation_sum_construction Ω s σ)).map (LinearMap.mulLeft Ω σ⁻¹) = bounded_element_submodule Ω (n • neg_low_s Ω s) := by
      ext φ
      refine ⟨?_, fun hφ => ⟨_, (hi φ).2 hφ, by simp [hσ.1]⟩⟩
      rintro ⟨v, frame_derivative_formula, rfl⟩
      exact (hi _).1 (by simpa [hσ.1] using frame_derivative_formula)
    have hD := k.combined_axioms.degree L Ω t ht F F F
    have normalized_cross_term := hD.sub _ _ _ (hN L Ω F t ht ι s hs0 (n + 1)) (frame_rank_monotone hC.valuation_ring_membership (sub_le_self _ p))
    have a2 := hD.map_le _ (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (LinearMap.mulLeft Ω σ⁻¹) _
      (fun b => (inf_coefficient_bound s 1 b.1 σ)⁻¹) normalized_cross_term (hW ▸ hN L Ω F t ht ι s hs0 n)
      (fun b => pos_iff_ne_zero.2 (inv_ne_zero (h0 b))) (by simpa only [valuation_inv_reduced_basis_valuation] using (hm.neg_mem_2 h).1) fun b v frame_derivative_formula => by
        have := (((hA L Ω F t ht ι s hs0 b).2 n).2 _ (hW ▸ Submodule.mem_map_of_mem frame_derivative_formula)).2.2 Φ σ hs hσ
        rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hσ.1] at this
        rw [this, inv_mul_cancel_left₀ (h0 b), LinearMap.mulLeft_apply]
    rw [hW, LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero hσ.1)), inf_bot_eq,
      (k.height_implication L Ω t ht F _ _ 0 normalized_cross_term).1] at a2
    simp only [valuation_inv_reduced_basis_valuation, (hm.neg_mem_2 h).2] at a2
    have a3 := hC.rank_upper_bound_2 Ω F (n • neg_low_s Ω s) (by rw [← natCast_zsmul, divisor_data.divisor_smul_coeff]; positivity)
    rw [← natCast_zsmul (neg_low_s Ω s) n, divisor_data.divisor_smul_coeff, natCast_zsmul] at a3
    have a_le_t_minus_invR_times_J_with_Q : (finrank Ω (bounded_element_submodule Ω (n • neg_low_s Ω s)) : ℝ) ≤ (n + 1) * (neg_low_s Ω s).degree_2 := by
      have : (finrank Ω (bounded_element_submodule Ω (n • neg_low_s Ω s)) : ℤ) ≤ (n + 1) * (neg_low_s Ω s).degree_2 := by linarith
      exact_mod_cast this
    have ackermann_bound_by_A := mul_le_mul_of_nonneg_right a_le_t_minus_invR_times_J_with_Q frame_derivative_formula
    rw [color_count, Finsupp.sum, Finset.sum_congr rfl (g := fun y => weighted_sum_sieve_parameters_and_approximation L s t y) fun y hy => by simp [hz y hy]]
    push_cast at a1
    linarith
  generalize color_count L t s s σ = r at step
  have key : ∀ n : ℕ, volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s)) ≤
      volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s 0 b.1) (bounded_element_submodule Ω ((0 : ℕ) • neg_low_s Ω s)) + n * (n + 1) / 2 * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  generalize volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s 0 b.1) (bounded_element_submodule Ω ((0 : ℕ) • neg_low_s Ω s)) = a at key
  refine ⟨|a| + |r|, fun n => (key n).trans ?_⟩
  have := Nat.cast_nonneg (α := ℝ) n
  nlinarith [le_abs_self a, le_abs_self r, abs_nonneg a, abs_nonneg r]

end bounded_height_framework.scheme_height_bounds.Inter
