import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField
open scoped NNReal

namespace linear_combination_and_log

theorem extend_norm_condition_via_submodule {ι : Type} (S : Finset ι) (o₁ o₂ : ι → ℤ)
    (h : ∀ i ∈ S, o₁ i ≠ 0 ∨ o₂ i ≠ 0) : ∃ n : ℕ, ∀ i ∈ S, o₁ i + n * o₂ i ≠ 0 := by
  refine ⟨1 + ∑ j ∈ S, (o₁ j).natAbs, fun i hi he => ?_⟩
  have hle : (o₁ i).natAbs ≤ ∑ j ∈ S, (o₁ j).natAbs :=
    Finset.single_le_sum (f := fun j => (o₁ j).natAbs) (fun j _ => Nat.zero_le _) hi
  by_cases h2 : o₂ i = 0
  · rw [h2, mul_zero, add_zero] at he
    exact (h i hi).elim (· he) (· h2)
  · have h1 : o₁ i = -((1 + ∑ j ∈ S, (o₁ j).natAbs : ℕ) * o₂ i) := eq_neg_of_add_eq_zero_left he
    have habs : (o₁ i).natAbs = (1 + ∑ j ∈ S, (o₁ j).natAbs) * (o₂ i).natAbs := by
      rw [h1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have hpos : 1 ≤ (o₂ i).natAbs := Int.natAbs_pos.mpr h2
    have hm := Nat.mul_le_mul_left (1 + ∑ j ∈ S, (o₁ j).natAbs) hpos
    rw [mul_one] at hm
    omega

theorem nnreal_log_zero_implies_one {x : ℝ≥0} (hx : x ≠ 0) (h : neg_log x = 0) : x = 1 := by
  have hl : Real.log x = 0 := by simpa [neg_log] using h
  rcases Real.log_eq_zero.mp hl with h0 | h1 | hm
  · exact absurd (by exact_mod_cast h0) hx
  · exact_mod_cast h1
  · have := x.coe_nonneg
    linarith

end linear_combination_and_log

theorem opaque_proposition_chain_holds : prop_j_h_l_m_p := by
  intro c hL hR hU L Ω _ _ _ t hb p q ⟨a₁, ha₁, hp⟩ ⟨a₂, ha₂, hq⟩
  classical
  obtain ⟨N, -, hs, -⟩ := hL L Ω t hb finite_intermediate_fields.app_bot {a₁, a₂}
  obtain ⟨h_hom_bound, π, -, -, add_order_eq_n⟩ := hR L Ω t hb N
  let x₁ : N.1 := ⟨a₁, hs a₁ (by simp)⟩
  let x₂ : N.1 := ⟨a₂, hs a₂ (by simp)⟩
  have hx₁ : x₁ ≠ 0 := fun h => ha₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => ha₂ (congrArg Subtype.val h)
  have morphism_evaluation_at_points := (c.valuation_finite_support_3 L N.1 x₁ hx₁).union (c.valuation_finite_support_3 L N.1 x₂ hx₂)
  obtain ⟨n, hn⟩ := linear_combination_and_log.extend_norm_condition_via_submodule morphism_evaluation_at_points.toFinset (fun P => P.to_fin_conversion x₁) (fun P => P.to_fin_conversion x₂)
    fun P hP => by simpa using hP
  refine ⟨a₁ * a₂ ^ n, mul_ne_zero ha₁ (pow_ne_zero _ ha₂), fun b hb1 => ?_⟩
  have hu : 0 < b.stdBasis_x N := (hU L Ω t hb N b).1
  have e₁ : neg_log (b.1 a₁) = (π b).to_fin_conversion x₁ * b.stdBasis_x N := add_order_eq_n b x₁
  have e₂ : neg_log (b.1 a₂) = (π b).to_fin_conversion x₂ * b.stdBasis_x N := add_order_eq_n b x₂
  have v₁ : b.1 a₁ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₁
  have v₂ : b.1 a₂ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₂
  have e : neg_log (b.1 (a₁ * a₂ ^ n)) = neg_log (b.1 a₁) + n * neg_log (b.1 a₂) := by
    rw [map_mul, map_pow, log_mul_nonneg v₁ (pow_ne_zero _ v₂), log_pow_nonneg]
  rw [hb1, valuation_one_eq_zero_reduced_basis_valuation, e₁, e₂] at e
  have hr : (((π b).to_fin_conversion x₁ + n * (π b).to_fin_conversion x₂ : ℤ) : ℝ) * b.stdBasis_x N = 0 := by
    push_cast
    linear_combination -e
  have hsum : (π b).to_fin_conversion x₁ + n * (π b).to_fin_conversion x₂ = 0 := by
    exact_mod_cast (mul_eq_zero.mp hr).resolve_right hu.ne'
  have hP : π b ∉ morphism_evaluation_at_points.toFinset := fun hP => hn _ hP hsum
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
  have l₁ : neg_log (b.1 a₁) = 0 := by rw [e₁, hP.1]; simp
  have l₂ : neg_log (b.1 a₂) = 0 := by rw [e₂, hP.2]; simp
  exact ⟨hp b (linear_combination_and_log.nnreal_log_zero_implies_one v₁ l₁), hq b (linear_combination_and_log.nnreal_log_zero_implies_one v₂ l₂)⟩

end bounded_height_framework.reduced_basis_valuation
