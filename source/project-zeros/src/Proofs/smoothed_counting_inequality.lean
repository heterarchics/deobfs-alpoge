module

public import Proofs.additive_combinatorics_sieve_10

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem sieve_inequality_with_arbitrary_subset.smoothed_counting_inequality [Nonempty Γ] (h_approx_cond_14 : valid_smoothing_weights sh) {𝒬 : Set ℕ} {δ : ℝ}
    (h_delta_prime_bound : δ ≤ 1) (h : sieve_inequality_with_arbitrary_subset sh 𝒬 δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → ∀ c : Γ,
        third_order_smoothed_derivative (sh c) (1 / Fintype.card Γ) (t + Real.log q) -
          third_order_smoothed_derivative (sh c) (1 / Fintype.card Γ) t ≤ C * rexp (-δ * t) := by
  obtain ⟨A, hA1, hCB⟩ := h
  refine ⟨A, hA1, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hCB B
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  choose K hK using fun c => prime_sum_approximation_error_bound (h_approx_cond_14.1 c) (h_approx_cond_14.entry_le_one c) hα hα'
  refine ⟨C + ∑ c, |K c|, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht height_of_finite_family_nonneg q h_point
    h_coeff_bounded h_choose_property c
  set x := rexp t with hx
  have hx1 : 1 ≤ x := Real.one_le_exp height_of_finite_family_nonneg
  have hx0 : 0 < x := Real.exp_pos t
  have hxA : x ^ A = rexp (A * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have hxB : x ^ B = rexp (B * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have sub_one_lt_delta : x ^ (-δ) = rexp (-δ * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := le_trans (by rw [← hxA]; exact Real.one_le_rpow hx1 (by linarith)) h_coeff_bounded
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
  have hxx : x ≤ q * x := by nlinarith
  have hbound := ht q h_point (by rw [hxA]; exact h_coeff_bounded) (by rw [hxB]; exact h_choose_property) c
  have reduce_polynomial_identity_to_S := hK c x (q * x) hx1 hxx
  have h_log_nonneg_26 : Real.log x = t := Real.log_exp t
  have h_log_two_nonneg : Real.log (q * x) = t + Real.log q := by
    rw [Real.log_mul zero_character_bounded_denominator.ne' hx0.ne', h_log_nonneg_26, add_comm]
  have h_constants_bound : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [h_log_nonneg_26, h_log_two_nonneg, h_constants_bound] at reduce_polynomial_identity_to_S
  have h_has_good_limit_3 : ∑' p : Nat.Primes, sh c p * Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (q * x / p) / (q * x)) ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
    have h0 : 0 ≤ 4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
      simpa using hbound ∅ (by simp)
    refine tsum_le_of_sum_le' h0 fun s => ?_
    classical
    have is_unit_preserved_under_ring_map := hbound (s.image Subtype.val) (by
      intro p hp
      obtain ⟨p', _, rfl⟩ := Finset.mem_image.1 hp
      exact p'.2)
    refine (le_of_eq ?_).trans is_unit_preserved_under_ring_map
    have e := Finset.sum_image (s := s) (g := (Subtype.val : Nat.Primes → ℕ))
      (f := fun p : ℕ => sh c p * Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (q * x / p) / (q * x)))
      fun a _ b _ hab => Subtype.val_injective hab
    exact e.symm
  have h_val_equiv : K c / x ≤ (∑ c, |K c|) * x ^ (-δ) := by
    have h1 : K c ≤ ∑ c, |K c| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun c _ => abs_nonneg (K c)) (Finset.mem_univ c))
    have h2 : 1 / x ≤ x ^ (-δ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : 0 ≤ ∑ c, |K c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    calc K c / x ≤ (∑ c, |K c|) / x := div_le_div_of_nonneg_right h1 hx0.le
      _ = (∑ c, |K c|) * (1 / x) := by ring
      _ ≤ (∑ c, |K c|) * x ^ (-δ) := mul_le_mul_of_nonneg_left h2 h3
  rw [← sub_one_lt_delta]
  have habs := (abs_le.1 reduce_polynomial_identity_to_S).2
  have h4 : 4 * (1 / (Fintype.card Γ : ℝ)) * Real.log q = 4 / Fintype.card Γ * Real.log q := by
    ring
  rw [h4] at habs
  nlinarith [h_has_good_limit_3, h_val_equiv, habs]

end additive_combinatorics_sieve
