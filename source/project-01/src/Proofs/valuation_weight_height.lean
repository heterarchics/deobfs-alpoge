module
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.valuation_weight_and_derivation_bounds
open Matrix bounded_height_framework_2.V.adelic_transcendence_setup
open Fintype (card)

private theorem prime_indicator_multiplicative (w : Option Nat.Primes) (x y : ℚ) : weighted_norm_adelic_transcendence_setup w (x * y) = weighted_norm_adelic_transcendence_setup w x * weighted_norm_adelic_transcendence_setup w y := by
  cases w with
  | none => simp [weighted_norm_adelic_transcendence_setup, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [weighted_norm_adelic_transcendence_setup, padicNorm.mul]

private theorem prime_indicator_one (w : Option Nat.Primes) : weighted_norm_adelic_transcendence_setup w 1 = 1 := by
  cases w with
  | none => simp [weighted_norm_adelic_transcendence_setup]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [weighted_norm_adelic_transcendence_setup]

private theorem norm_pow_valuation_weight_and_derivation_bounds (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : weighted_norm_adelic_transcendence_setup w (x ^ n) = weighted_norm_adelic_transcendence_setup w x ^ n := by
  induction n with
  | zero => simp [prime_indicator_one]
  | succ n ih => rw [pow_succ, prime_indicator_multiplicative, ih, pow_succ]

private theorem abs_val_pos_of_ne_zero (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < weighted_norm_adelic_transcendence_setup w x := by
  cases w with
  | none => simpa [weighted_norm_adelic_transcendence_setup] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [weighted_norm_adelic_transcendence_setup] using h

theorem germ_bound_monotone_decreasing {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : witt_vector_bound x V U G) : witt_vector_bound x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩

theorem height_lift_bound {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), witt_coefficient_filter_condition w 1 x' (y ᵥ* U') → ∃ y' : κ → ℚ, witt_coefficient_filter_condition w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : witt_vector_bound x V U G) : witt_vector_bound x' (empty_index_matrix ι') U' (G + card β * ∑ᶠ w, Real.log (weighted_norm_adelic_transcendence_setup w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (weighted_norm_adelic_transcendence_setup w (c w)) with hl
  have support_finite_6 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, prime_indicator_one, Real.log_one]
  have h_support_finite : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    support_finite_6.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union h_support_finite).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho h_support_finite, ← mul_finsum]
    linarith
  · intro w C' C hC
    have height_bound_bilinear : ∀ a, witt_coefficient_filter_condition w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * empty_index_matrix ι' + C * U') a = C a ᵥ* U' := by
        simp [empty_index_matrix]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (height_bound_bilinear a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, prime_indicator_multiplicative, norm_pow_valuation_weight_and_derivation_bounds] at key
    have hpos : 0 < weighted_norm_adelic_transcendence_setup w (c w) ^ card β := pow_pos (abs_val_pos_of_ne_zero w (hc w)) _
    have exp_nilpotent_intertiner : weighted_norm_adelic_transcendence_setup w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [exp_nilpotent_intertiner] at key
    show weighted_norm_adelic_transcendence_setup w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (weighted_norm_adelic_transcendence_setup w C.det)]

end bounded_height_framework_2.V.height_bound_roth_theorem.valuation_weight_and_derivation_bounds
