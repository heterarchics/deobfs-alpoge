module
public import Proofs.weierstrass_isogeny_lattice
public import Proofs.galois_surjectivity_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module

noncomputable def bound_threshold (A : ℕ → ℕ) (d D : ℕ) : ℕ :=
  max 20 ⌈cm_effective_bound d D (1 + 1 / 100) (A d * (1 + log D))⌉₊

def conjecture_statement_valuation_height_bounds_5 : Prop :=
  cm_prime_isogeny_condition → large_prime_surjectivity_implies_full → ∀ A : ℕ → ℕ,
    (∀ d, cone_small_valuation d (1 / 100) (A d)) →
    effective_bound_property (bound_threshold A) ∧ rational_effective_bound_property (bound_threshold A 1 1)

theorem number_field_bound_instance {F : Type} [Field F] [NumberField F] {ε A : ℝ} (h : cone_small_valuation (finrank ℚ F) ε A) :
    height_bound_condition_valuation_height_bounds_5 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx hx1 => h F rfl x hx hx1

theorem conjecture_proved_result : conjecture_statement_valuation_height_bounds_5 := by
  intro hU hF A hA
  have key : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
      cm_by_integer_multiplication W → p.Prime → bound_threshold A (finrank ℚ F) (discr F).natAbs < p →
      ¬ (p : ℤ) ∣ discr F → galois_rep_full_surjectivity W p := by
    intro F _ _ W p hΔ h_span_insert hp hB hD
    let σ : F →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace F)).embedding
    have h_pow_le_pow_8 : 20 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
    have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast this
    have hcast : ((discr F).natAbs : ℝ) = |(discr F : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    refine hF F W p hΔ hp h_pow_le_pow_8 hD
      (hU F (1 + 1 / 100) (A (finrank ℚ F) * (1 + log |(discr F : ℝ)|)) (by norm_num)
        (by norm_num) ?_ (number_field_bound_instance (by exact_mod_cast hA (finrank ℚ F))) W σ p hΔ (h_span_insert σ) hp ?_)
    · have : 0 ≤ log |(discr F : ℝ)| := log_nonneg hD1
      positivity
    · have h1 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [← hcast]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨fun F _ _ W p hΔ h_span_insert hp hB hD => key F W p hΔ h_span_insert hp hB hD, ?_⟩
  intro W p hΔ h_span_insert hp hB
  refine key ℚ W p hΔ h_span_insert hp ?_ ?_
  · simpa [Module.finrank_self, NumberField.discr_rat] using hB
  · rw [NumberField.discr_rat]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end valuation_height_bounds_4
