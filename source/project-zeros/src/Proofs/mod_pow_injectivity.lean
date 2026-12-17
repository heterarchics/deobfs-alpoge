module
public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.mod_pow_two_injectivity

theorem injective_mod_pow_two {κ m N n : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (hinj : Function.Injective (lifted_eval 𝓔 N))
    {pairwise_ord_bounded : ℝ} (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (hn : 2 * pairwise_ord_bounded < (2 : ℝ) ^ n) :
    Function.Injective fun (x : lifted_state 𝓔 N) (α : is_norm_on_R2 κ m) => ((lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ n)) := by
  intro x y hxy
  apply hinj
  funext α
  have h : ((lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ n)) = ((lifted_eval 𝓔 N y α : ℤ) : ZMod (2 ^ n)) := congrFun hxy α
  have hd : ((2 ^ n : ℕ) : ℤ) ∣ lifted_eval 𝓔 N y α - lifted_eval 𝓔 N x α :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (lifted_eval 𝓔 N x α) (lifted_eval 𝓔 N y α) (2 ^ n)).1 h
  have hr : |(lifted_eval 𝓔 N y α : ℝ) - lifted_eval 𝓔 N x α| < (2 : ℝ) ^ n :=
    calc |(lifted_eval 𝓔 N y α : ℝ) - lifted_eval 𝓔 N x α| ≤ |(lifted_eval 𝓔 N y α : ℝ)| + |(lifted_eval 𝓔 N x α : ℝ)| := abs_sub _ _
      _ ≤ pairwise_ord_bounded + pairwise_ord_bounded := add_le_add (hR y α) (hR x α)
      _ = 2 * pairwise_ord_bounded := by ring
      _ < 2 ^ n := hn
  have hz : |lifted_eval 𝓔 N y α - lifted_eval 𝓔 N x α| < ((2 ^ n : ℕ) : ℤ) := by
    have : ((|lifted_eval 𝓔 N y α - lifted_eval 𝓔 N x α| : ℤ) : ℝ) < (((2 ^ n : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      exact hr
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd hz
  linarith

end spectral_character_approximation.Filter.mod_pow_two_injectivity
