module
public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.injective_evaluation_entropy_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem entropy_log_bound_injective_evaluation_entropy_bound {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (hinj : Function.Injective (lifted_eval 𝓔 N))
    {pairwise_ord_bounded : ℝ} (h1 : 1 ≤ pairwise_ord_bounded) (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (X : product_finite_type → lifted_state 𝓔 N) (hX : uniform_random_variable X) :
    H X ≤ κ * (m + 1) * Real.log (3 * pairwise_ord_bounded) := by
  classical
  rw [hX.H]
  set F : ℤ := ⌊pairwise_ord_bounded⌋ with hF
  have hF0 : (0 : ℤ) ≤ F := Int.floor_nonneg.mpr (by linarith)
  have h_ring : (F : ℝ) ≤ pairwise_ord_bounded := Int.floor_le pairwise_ord_bounded
  have hmem : ∀ x α, lifted_eval 𝓔 N x α ∈ Finset.Icc (-F) F := by
    intro x α
    have h := hR x α
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-lifted_eval 𝓔 N x α : ℤ) : ℝ) ≤ pairwise_ord_bounded := by push_cast; linarith
      have := Int.le_floor.mpr h'
      linarith
    · exact Int.le_floor.mpr h.2
  let f : lifted_state 𝓔 N → (is_norm_on_R2 κ m → ↥(Finset.Icc (-F) F)) := fun x α => ⟨lifted_eval 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrArg Subtype.val (congrFun hxy α)
    simpa [f] using this
  have hc1 := Fintype.card_le_of_injective f hf
  have h_card_icc : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
    ring
  have norm_inv_two_complex_le_one : Fintype.card (is_norm_on_R2 κ m → ↥(Finset.Icc (-F) F)) = (Finset.Icc (-F) F).card ^ (κ * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have h_card_eq_2 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by
    exact_mod_cast h_card_icc
  have h_card_bound_43 : (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (3 * pairwise_ord_bounded) ^ (κ * (m + 1)) := by
    have h1 : (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (((Finset.Icc (-F) F).card : ℕ) : ℝ) ^ (κ * (m + 1)) := by
      exact_mod_cast hc1.trans (le_of_eq norm_inv_two_complex_le_one)
    refine h1.trans ?_
    rw [h_card_eq_2]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hpos : (0 : ℝ) < 3 * pairwise_ord_bounded := by linarith
  have h_log_nonneg_59 : 0 ≤ Real.log (3 * pairwise_ord_bounded) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (Fintype.card (lifted_state 𝓔 N)) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (by exact_mod_cast h0) h_card_bound_43
    rw [Real.log_pow] at this
    push_cast at this
    linarith

end spectral_character_approximation.Filter.injective_evaluation_entropy_bound
