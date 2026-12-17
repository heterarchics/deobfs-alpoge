import Proofs.galois_valuation_derivative
import Proofs.galois_valuation_stability
import Proofs.valuation_scaling_existence

open KaehlerDifferential

namespace bounded_height_framework.schneider_transcendence_height.valuation_module_galois

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E] [Algebra k E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {O : ValuationSubring E}

theorem valuation_unit_fixed_element_in_module (hk : ∀ a : k, algebraMap k E a ∈ O) {w : E} (hw : O.valuation w = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w)
    (hconj : ∀ σ : E ≃ₐ[K] E, O.valuation (σ w) ≤ 1) :
    log_derivatives k w ∈ kahler_span k O (Set.range (algebraMap K E)) := by
  obtain ⟨θ, hθ, theta_mem, theta_eventually_lt⟩ := prime_not_in_ker_squared_decomposition (k := k) (K := K) O hk
  have h_siegel_exists : θ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hθ]; exact one_ne_zero)
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h1 : log_derivatives k θ ∈ kahler_span k O (Set.range (algebraMap K E)) := galois_valuation_unit_membership O hθ fun σ => by
    by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
    · exact Or.inl (theta_mem σ hσ)
    · exact Or.inr (theta_eventually_lt σ hσ)
  have h2 : log_derivatives k (θ * w) ∈ kahler_span k O (Set.range (algebraMap K E)) :=
    galois_valuation_unit_membership O (by rw [map_mul, hθ, hw, one_mul]) fun σ => by
      by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
      · exact Or.inl (by rw [map_mul, theta_mem σ hσ, hfix σ hσ])
      · refine Or.inr ?_
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le (theta_eventually_lt σ hσ) (hconj σ)
  have e : log_derivatives k w = log_derivatives k (θ * w) - log_derivatives k θ := by rw [valuation_additive_multiplication h_siegel_exists hw0]; abel
  rw [e]
  exact sub_mem h2 h1

theorem valuation_unit_fixed_element_in_module_simplified (hk : ∀ a : k, algebraMap k E a ∈ O) {y : E} (hy : O.valuation y = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) :
    log_derivatives k y ∈ kahler_span k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨c, hc⟩ := existence_shifted_curve (k := k) O hk (Finset.univ.image fun σ : E ≃ₐ[K] E => σ y)
  have h_conj_apply := fun σ : E ≃ₐ[K] E => hc (σ y) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have bounded_dependence_14 : ∀ σ : E ≃ₐ[K] E, σ (y - c)⁻¹ = (σ y - c)⁻¹ := fun σ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hyc : O.valuation (y - c) = 1 := (hc y (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)).1 hy.le
  have hs : O.valuation (y - c)⁻¹ = 1 := by rw [map_inv₀, hyc, inv_one]
  have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy]; exact one_ne_zero)
  have hs0 : (y - c)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs]; exact one_ne_zero)
  have h1 : log_derivatives k (y - c)⁻¹ ∈ kahler_span k O (Set.range (algebraMap K E)) :=
    valuation_unit_fixed_element_in_module hk hs (fun σ hσ => by rw [bounded_dependence_14, hfix σ hσ]) fun σ => by
      rw [bounded_dependence_14]
      exact (h_conj_apply σ).2.1
  have h2 : log_derivatives k ((y - c)⁻¹ * y) ∈ kahler_span k O (Set.range (algebraMap K E)) :=
    valuation_unit_fixed_element_in_module hk (by rw [map_mul, hs, hy, one_mul])
      (fun σ hσ => by rw [map_mul, bounded_dependence_14, hfix σ hσ]) fun σ => by
      rw [map_mul, bounded_dependence_14, mul_comm]
      exact (h_conj_apply σ).2.2.1
  have e : log_derivatives k y = log_derivatives k ((y - c)⁻¹ * y) - log_derivatives k (y - c)⁻¹ := by rw [valuation_additive_multiplication hs0 hy0]; abel
  rw [e]
  exact sub_mem h2 h1

end bounded_height_framework.schneider_transcendence_height.valuation_module_galois

namespace bounded_height_framework.schneider_transcendence_height

open valuation_module_galois

theorem galois_invariant_implies_kahler_span : galois_invariant_kahler := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk y hfix
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [log_derivatives]
  obtain ⟨e, a, b, he, ha, hb, frame_derivative_formula⟩ := valuation_scaling_existence_valuation_module_galois (K := K) O hy0
  have ha' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : algebraMap K E b ≠ 0 := (map_ne_zero _).2 hb
  have hva : O.valuation (algebraMap K E a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  set w := algebraMap K E b * y ^ e / algebraMap K E a with h_w_def
  have hw : O.valuation w = 1 := by rw [h_w_def, map_div₀, frame_derivative_formula, div_self hva]
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h_sigma_fixes_w : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w := fun σ hσ => by
    rw [h_w_def, map_div₀, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, hfix σ hσ]
  have diagonal_neg_x := valuation_unit_fixed_element_in_module_simplified hk hw h_sigma_fixes_w
  have H_product_rule : algebraMap K E b * y ^ e = algebraMap K E a * w := by
    rw [h_w_def]
    field_simp
  have hsum : log_derivatives k (algebraMap K E b) + e • log_derivatives k y = log_derivatives k (algebraMap K E a) + log_derivatives k w := by
    rw [← log_deriv_pow hy0, ← valuation_additive_multiplication hb' (pow_ne_zero e hy0), H_product_rule, valuation_additive_multiplication ha' hw0]
  have hmem : e • log_derivatives k y ∈ kahler_span k O (Set.range (algebraMap K E)) := by
    have e2 : e • log_derivatives k y = log_derivatives k (algebraMap K E a) + log_derivatives k w - log_derivatives k (algebraMap K E b) := by
      rw [← hsum]; abel
    rw [e2]
    exact sub_mem (add_mem (valuation_of_mem_set ⟨a, rfl⟩) diagonal_neg_x) (valuation_of_mem_set ⟨b, rfl⟩)
  have h_valuation_bound_20 := valuation_nat_eq_one (k := k) hk he.ne'
  have he0 : (e : E) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [h_valuation_bound_20]; exact one_ne_zero)
  have hinv : (e : E)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_valuation_bound_20, inv_one])
  have eval_one_neg_three_sum_twelve : log_derivatives k y = (e : E)⁻¹ • (e • log_derivatives k y) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ he0, one_smul]
  rw [eval_one_neg_three_sum_twelve]
  exact valuation_module_smul_closed hinv hmem

end bounded_height_framework.schneider_transcendence_height
