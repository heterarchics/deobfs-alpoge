module

public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

private lemma one_le_valuation_height_bounds_5 (x k : ℤ) : 1 ≤ discriminant_radical_bound_valuation_height_bounds_5 x k := by
  unfold discriminant_radical_bound_valuation_height_bounds_5
  apply Nat.succ_le_of_lt
  refine Finset.prod_pos fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma pow_le_pow_of_weierstrass_base (W : WeierstrassCurve ℤ) {a b : ℝ} (hab : a ≤ b) :
    (curve_radical_bound W : ℝ) ^ a ≤ (curve_radical_bound W : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_valuation_height_bounds_5 W.c₄ W.Δ) hab

private lemma nonneg_weierstrass {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    0 ≤ conductor_height_valuation_height_bounds_5 W :=
  div_nonneg (finsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)

private lemma exists_one_div_succ_le_delta {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, hm.le⟩

theorem opaque_theorem_valuation_height_bounds_5 : conjunction_of_five_sequence_implications := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_one_div_succ_le_delta hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_weierstrass_base W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_one_div_succ_le_delta hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_weierstrass_base W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_one_div_succ_le_delta hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := exists_one_div_succ_le_delta hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (nonneg_weierstrass W)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := exists_one_div_succ_le_delta hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (nonneg_weierstrass W)) le_rfl

end valuation_height_bounds_4
