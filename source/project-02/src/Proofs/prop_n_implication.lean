import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem prop_n_implication_instance : prop_n_implication := by
  intro G h_cond_3 h_span_ideal hF L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ a hreg h1
  have cl := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  have ha : a ≠ 0 := fun h => by simp [h] at h1
  obtain ⟨-, co, v1, -⟩ := h_cond_3 L Ω F t hB X b S M hM β
  have mv_poly_factorization := (h_span_ideal L Ω F t hB X b S M hM β).1
  obtain ⟨e, k, n, u, -, -, hn, hu, rfl, add_order_eq_n⟩ := hF L Ω F t hB X b S M hM β a ha
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have pos : ∀ ξ ∈ n.support, 0 ≤ n ξ := fun ξ h => by
    obtain ⟨x, ⟨hx, rfl⟩, -⟩ := co ξ (hn ξ h)
    exact add_order_eq_n x hx ▸ (x.iff_le_valuation ha).1 (hreg x hx)
  obtain ⟨u1, primrec_snd_unpair⟩ := hu.2 β (Set.mem_insert _ _)
  have p1 : ∀ ξ ∈ n.support, M.v β.1 ((M.par β - algebraMap Ω F ξ) ^ n ξ) = 1 := fun ξ h => by
    rw [map_zpow₀, (mv_poly_factorization ξ (hn ξ h)).1, one_zpow]
  have p2 : M.v β.1 (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 := by
    rw [Finsupp.prod, map_prod, Finset.prod_eq_one p1]
  have two_pow_le_ack_three : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, v1, one_zpow]
  have he : b.1 e = 1 := by rwa [hV.val_smul_valuation_order_reduction, map_mul, map_mul, p2, two_pow_le_ack_three, u1, mul_one, mul_one, mul_one] at h1
  have zp : ∀ {K : Type} [CommGroupWithZero K] (y : K), y ≠ 0 →
      ∏ ξ ∈ n.support, y ^ n ξ = y ^ ∑ ξ ∈ n.support, n ξ := by
    intro K _ y hy
    induction n.support using Finset.cons_induction with
    | empty => simp
    | cons ξ T h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hy]
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.red_ne_zero_iff_val_eq_one v1.le).1 v1
  have ord : β.2.to_fin_conversion (M.red β.1 (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) =
      k + ∑ ξ ∈ n.support, n ξ := by
    have pow_four_le_two_pow := hV.val_mul_le_one two_pow_le_ack_three.le p2.le
    obtain ⟨l, hl, -, h⟩ := hV.reduction_scaling_existence (G.combined_axioms.mean L Ω t hB) he (hV.val_mul_le_one pow_four_le_two_pow u1.le)
    rw [h, β.2.valuation_algebra_map_smul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.trivial_on_base hl, hV.cast_zmod_mul _ _ _ pow_four_le_two_pow u1.le, hV.cast_zmod_mul _ _ _ two_pow_le_ack_three.le p2.le,
      hV.valuation_pow_unit v1, Finsupp.prod, (hV.red_prod_integral _ _ fun ξ h => (p1 ξ h).le).1,
      Finset.prod_congr rfl fun ξ h => (hV.valuation_pow_unit (mv_poly_factorization ξ (hn ξ h)).1 _).trans (by rw [(mv_poly_factorization ξ (hn ξ h)).2.1]),
      zp _ hr0, ← zpow_add₀ hr0, cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (zpow_ne_zero _ hr0) (β.2.principal_congruent_one_implies_nonzero cl primrec_snd_unpair),
      β.2.principal_congruent_one_implies_val_zero cl primrec_snd_unpair, β.2.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio hr0, (hM.par β).2.1, mul_one, add_zero]
  have main : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b.1 c) → (∀ f ∈ M.computable_with_exp_bound β, w f ≤ 1) →
      (∀ ξ ∈ n.support, w (M.par β) ≤ w (M.par β - algebraMap Ω F ξ)) →
      neg_log (w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) ≤
        (k + ∑ ξ ∈ n.support, n ξ : ℤ) * neg_log (w (M.par β)) := by
    intro w hw hO hle
    have h0 : w (M.par β) ≠ 0 := by simpa using hx0
    have : w (M.par β) ^ (k + ∑ ξ ∈ n.support, n ξ) ≤
        w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u)) := by
      rw [Algebra.smul_def, map_mul, hw, he, one_mul, map_mul, hu.one_val_eq_one cl w hO, mul_one, map_mul, map_zpow₀,
        zpow_add₀ h0, ← zp _ h0, Finsupp.prod, map_prod]
      refine mul_le_mul_right (Finset.prod_le_prod' fun ξ h => ?_) _
      rw [map_zpow₀]
      exact zpow_le_zpow_left₀ (pos ξ h) zero_le (hle ξ h)
    have h2 := Real.log_le_log (by exact_mod_cast pos_iff_ne_zero.2 (zpow_ne_zero _ h0)) (NNReal.coe_le_coe.2 this)
    rw [NNReal.coe_zpow, Real.log_zpow] at h2
    unfold neg_log
    linarith
  rw [ord]
  refine ⟨main _ (hV.ext _) (fun f hf => hf.2.2) fun ξ h => ?_, fun c m hc hm => ?_⟩
  · rw [(mv_poly_factorization ξ (hn ξ h)).2.2 hβ]
    exact ((hn ξ h).2 hβ).le
  · have hc0 : c ≠ 0 := fun h => by simpa [h] using hc.2 hβ
    have par : m (M.par β) = b.1 c := by simpa using hm.1.val_quotient_sub_eq_max hc0 0
    rw [← par]
    exact main m hm.1.val_eq_b_on_algebra_map hm.2 fun ξ _ => by rw [par, hm.1.val_quotient_sub_eq_max hc0]; exact le_max_left _ _

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
