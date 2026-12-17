module
public import Proofs.schwarz_lemma_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField

private lemma prod_single_pow_eq_pow_heights_valuations_kahler {M : Type} [DecidableEq M] [Fintype M] (μ : M → ℝ) (i : M) (j : ℕ) :
    ∏ k, μ k ^ (Pi.single i (j : ℤ) : M → ℤ) k = μ i ^ j := by
  rw [Fintype.prod_eq_single i (fun k hk => by simp [hk])]
  simp

private lemma iterated_derivation_absolute_value_bound {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hV : ultrafilter_limit_field_axioms) (D : Derivation F K K) (O : upper_range_set F K) (w : AbsoluteValue F ℝ) (f : K)
    (L : ℕ) (μ ν : ℝ) (hμ : 0 < μ) (hν : 1 ≤ ν) (h0 : w (valuation_apply_x O f) ≤ ν)
    (hr : ∀ m < L, D^[m] f ≠ 0 →
      valuation_apply_x O (D^[m] f) ≠ 0 ∧ w (valuation_apply_x O (D^[m + 1] f) / valuation_apply_x O (D^[m] f)) ≤ μ) :
    ∀ j ≤ L, w (valuation_apply_x O (D^[j] f)) ≤ μ ^ j * ν := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : valuation_apply_x O (0 : K) = 0 := by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ m ih =>
    have hm : m < L := hj
    have inductive_result := ih hm.le
    by_cases hf : D^[m] f = 0
    · have : D^[m + 1] f = 0 := by
        rw [Function.iterate_succ_apply', hf, map_zero]
      rw [this, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
      positivity
    · obtain ⟨kernel_nonzero, hle⟩ := hr m hm hf
      have hw : w (valuation_apply_x O (D^[m] f)) ≠ 0 := by simpa using kernel_nonzero
      have hpos : 0 < w (valuation_apply_x O (D^[m] f)) := lt_of_le_of_ne (by positivity) (Ne.symm hw)
      rw [map_div₀, div_le_iff₀ hpos] at hle
      calc w (valuation_apply_x O (D^[m + 1] f)) ≤ μ * w (valuation_apply_x O (D^[m] f)) := hle
        _ ≤ μ * (μ ^ m * ν) := by gcongr
        _ = μ ^ (m + 1) * ν := by ring

theorem auxiliary_valuation_bound_main_result : auxiliary_valuation_bound_under_separation := by
  intro hV F K _ _ _ _ 𝓑 q M _ _ x Γ L S w μ ν θ hμ hν hθ hS _ hΓ hdiff
  refine ⟨fun i f hf => ⟨(hΓ i f hf).1, fun j hj => ?_⟩, fun i c hc => ?_⟩
  · rw [hS]
    obtain ⟨_, h0, hr⟩ := hΓ i f hf
    have := iterated_derivation_absolute_value_bound hV 𝓑.D (x i) w f L (μ i) ν (hμ i) hν h0 hr j hj
    rw [prod_single_pow_eq_pow_heights_valuations_kahler]
    simpa using this
  · obtain ⟨kernel_nonzero, hle⟩ := hdiff i c hc
    refine ⟨kernel_nonzero, ?_⟩
    rw [hS]
    have h1 : ∏ k, μ k ^ (Pi.single i ((1 : ℕ) : ℤ) : M → ℤ) k = μ i ^ 1 := prod_single_pow_eq_pow_heights_valuations_kahler μ i 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    simpa using hle

end valuation_height_bounds_4.heights_valuations_kahler
