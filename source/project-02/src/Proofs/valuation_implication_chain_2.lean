import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem inter_implication_c_valuation_implication_chains_3 : inter_implication_c_valuation_implication_chains_2 := by
  intro k l hG L Ω F _ _ _ _ _ _ t ht X b S M hM ι _ s Φ hs hΦ n φ hφ
  obtain ⟨g1, g2, galois_factor_multiplicative, analytic_zeta_polynomial_dependence_result, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := ((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n
  obtain ⟨-, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2, K_Co_le, n0_pow3_le_no, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  have hL : φ ∈ bounded_element_submodule Ω (gauss_valuation_on_polynomials M (epsilon_select_normalizing_element M s ^ (n : ℤ))) := by rwa [p2, g2, natCast_zsmul]
  have up : ∀ c : Ω, c ≠ 0 → max_normalized_valuation_ratio M (epsilon_select_normalizing_element M s ^ (n : ℤ)) φ ≤ b.1 c →
      ∀ V, adjoin_simple_condition b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := fun c hc h V hV => by
    obtain ⟨β, hβ⟩ := l.centre L Ω F t ht X b S M hM V hV
    obtain ⟨i, hi⟩ := (galois_factor_multiplicative β).1
    have := (K_Co_le (c⁻¹ • φ)).2 ⟨Submodule.smul_mem _ _ hL, by
      rwa [n0_pow3_le_no, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hc)), mul_one]⟩ β
    refine ⟨i, _, hβ _ this, ?_⟩
    rw [hi, Pi.pow_apply, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero n (g1.ne β)), smul_inv_smul₀ hc]
  have down : ∀ c : Ω, (∀ V, adjoin_simple_condition b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) →
      max_normalized_valuation_ratio M (epsilon_select_normalizing_element M s ^ (n : ℤ)) φ ≤ b.1 c := fun c h => Finset.sup_le fun i _ => by
    obtain ⟨e, a, ha, rfl⟩ := h (M.v i).valuationSubring fun a ha => by
      rwa [Valuation.mem_valuationSubring_iff, hM.ext]
    rw [div_le_iff₀ (pos_iff_ne_zero.2 (one_le_Co_choice_cardinality_bounds_2 i)), hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, map_mul, map_pow, (two_pow_le_ack_three i).2.2, (analytic_zeta_polynomial_dependence_result i).2,
      zpow_natCast]
    exact mul_le_mul_right ((mul_le_of_le_one_left' ha).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e)) n)) _
  rcases eq_or_ne φ 0 with rfl | h0
  · have h1 : max_normalized_valuation_ratio M (epsilon_select_normalizing_element M s ^ (n : ℤ)) (0 : F) = 0 := by simp [max_normalized_valuation_ratio]
    refine ⟨h1 ▸ le_antisymm (le_of_forall_gt_imp_ge_of_dense      fun r hr => ?_) zero_le', fun h => (h rfl).elim⟩
    obtain ⟨c, hc, hr'⟩ := (k.product_ball ht b).exists_val_special_element r hr
    exact le_trans (csInf_le (OrderBot.bddBelow _) (by exact ⟨c,   hc, rfl, up c hc (h1 ▸ zero_le')⟩)) hr'.le
  have := S.pos
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => M.v i φ / gauss_valuation_supremum M (epsilon_select_normalizing_element M s ^ (n : ℤ)) i
  obtain ⟨P⟩ := (k.def_X.infinitely_many_valuations_2 L (S.K i)).nonempty
  obtain ⟨c, hc⟩ := ((k.to_fiber_data ht hM).h_derivation_prop i).2 (φ / (epsilon_select_normalizing_element M s ^ (n : ℤ)) ⟨i, P⟩)
  have hc0 : c ≠ 0 := (map_ne_zero b.1).1 (hc ▸ (map_ne_zero _).2 (div_ne_zero h0 (p1.ne _)))
  have h1 : max_normalized_valuation_ratio M (epsilon_select_normalizing_element M s ^ (n : ℤ)) φ = b.1 c := by
    rw [← hc, map_div₀, ← (three_le_two_pow_I1 ⟨i, P⟩).2.2.1]
    exact hi
  have h2 : inf_coefficient_bound s n b.1 φ = b.1 c := IsLeast.csInf_eq ⟨⟨c, hc0, rfl, up c hc0 h1.le⟩, by
    rintro _ ⟨c', -, rfl, h⟩
    exact h1 ▸ down c' h⟩
  exact ⟨h2.trans h1.symm, fun _ => ⟨c, hc0, h2.symm, up c hc0 h1.le⟩⟩

end bounded_height_framework.scheme_height_bounds.Inter
