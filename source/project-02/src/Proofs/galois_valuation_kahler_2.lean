import Proofs.kahler_differential_bound

namespace bounded_height_framework.schneider_transcendence_height.galois_valuation_kahler

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem valuation_additive_multiplication {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) :
    log_derivatives k (y * z) = log_derivatives k y + log_derivatives k z := by
  simp only [log_derivatives, Derivation.leibniz, smul_add, smul_smul, mul_inv_rev]
  rw [add_comm]
  congr 2 <;> field_simp

private theorem valuation_pow_in_set (O : ValuationSubring E) {T : Set E} {γ : E} (hγ : γ ≠ 0)
    (h_log_deriv_mem : log_derivatives k γ ∈ kahler_span k O T) (n : ℕ) : log_derivatives k (γ ^ n) ∈ kahler_span k O T := by
  induction n with
  | zero => simp [log_derivatives]
  | succ n ih =>
    rw [pow_succ, valuation_additive_multiplication (pow_ne_zero n hγ) hγ]
    exact add_mem ih h_log_deriv_mem

private theorem kaehler_differential_scaled_in_set (O : ValuationSubring E) {T : Set E} {x y : E}
    (hy : log_derivatives k y ∈ kahler_span k O T) (frame_derivative_formula : O.valuation y ≤ O.valuation x) :
    x⁻¹ • KaehlerDifferential.D k E y ∈ kahler_span k O T := by
  have hD : KaehlerDifferential.D k E y = y • log_derivatives k y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [log_derivatives, smul_smul, mul_inv_cancel₀ hy0, one_smul]
  have hO : x⁻¹ * y ∈ O := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [O.zero_mem]
    · rw [← O.valuation_le_one_iff, map_mul]
      calc O.valuation x⁻¹ * O.valuation y ≤ O.valuation x⁻¹ * O.valuation x := by gcongr
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  rw [hD, smul_smul]
  exact (kahler_span k O T).smul_mem (⟨x⁻¹ * y, hO⟩ : O) hy

theorem galois_adjoin_element_valuation_in_range
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ)
    {x : E} (hx : x ∈ IntermediateField.adjoin K {γ}) :
    log_derivatives k x ∈ kahler_span k O (Set.range (algebraMap K E)) := by
  classical
  have hint : IsIntegral K γ := IsIntegral.of_finite K γ
  obtain ⟨q, total_coeff_degree, rfl⟩ : ∃ q : K[X], q.natDegree < (minpoly K γ).natDegree ∧ aeval γ q = x := by
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q₀, rfl⟩ := hx
    exact ⟨q₀ %ₘ minpoly K γ, natDegree_modByMonic_lt _ (minpoly.monic hint) (minpoly.ne_one K γ),
      aeval_modByMonic_eq_self_of_root (minpoly.aeval K γ)⟩
  obtain ⟨hcard, bounded_integral_power_and_root, h_mem_set_6, hS⟩ := galois_conjugates_valuation_separation O hσ hsep
  have hbound :
      ∀ j, O.valuation (algebraMap K E (q.coeff j) * γ ^ j) ≤ O.valuation (aeval γ q) := by
    intro j
    have h := valuation_coeff_bound_galois_valuation_kahler O _ hγ h_mem_set_6 hS
      (p := q.map (algebraMap K E)) (by rw [natDegree_map, hcard]; exact total_coeff_degree)
      (M := O.valuation (aeval γ q)) ?_ j
    · rwa [coeff_map] at h
    · intro r hr
      obtain ⟨σ, rfl⟩ := bounded_integral_power_and_root r hr
      rw [eval_map_algebraMap, aeval_algHom_apply]
      exact (valuation_invariant_under_automorphism_galois_valuation_kahler O σ (hσ σ) _).le
  have h_log_deriv_mem := kaehler_differential_valuation_bound (k := k) O hσ hγ hsep
  have hsum := aeval_eq_sum_range (p := q) γ
  simp_rw [Algebra.smul_def] at hsum
  rw [log_derivatives]
  conv => enter [2, 2, 2]; rw [hsum]
  rw [map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => kaehler_differential_scaled_in_set O ?_ (hsum ▸ hbound j)
  rcases eq_or_ne (q.coeff j) 0 with h0 | h0
  · simp [h0, log_derivatives]
  · rw [valuation_additive_multiplication ((_root_.map_ne_zero _).mpr h0) (pow_ne_zero j hγ)]
    exact add_mem (Submodule.subset_span ⟨_, ⟨q.coeff j, rfl⟩, rfl⟩) (valuation_pow_in_set O hγ h_log_deriv_mem j)

end bounded_height_framework.schneider_transcendence_height.galois_valuation_kahler
