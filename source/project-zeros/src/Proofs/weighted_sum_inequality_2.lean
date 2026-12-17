module

public import Proofs.weight_sieve_construction

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.weighted_sum_inequality

theorem log_product_le_pow {σ₀ : Type} [Fintype σ₀] [Nonempty σ₀] {r N' : ℕ} (ws equiv_gamma_in_lie_algebra wf : σ₀ × Fin (r + 1) → ℝ)
    {h D X e ε theta_shifted_by_characteristic C₆ L L₂ n m : ℝ} (hh : 0 ≤ h) (hN' : 1 ≤ (N' : ℝ)) (hX : 0 ≤ X) (hL : L ≤ L₂ + n)
    (hn : 1 ≤ n) (hm : m ≤ n) (he : 0 ≤ e) (lift_zeros_mod_nilpotent : e * n * L ^ 2 ≤ n ^ 2) (hε : 0 ≤ ε)
    (h_house_sum_bound : ε * n * L ^ 2 ≤ n ^ 2) (h_continuous_3 : theta_shifted_by_characteristic ≤ h) (h_coord_height_2 : 0 ≤ C₆)
    (hD : D ≤ h * (∑ α, wf α) * L + h * Fintype.card (σ₀ × Fin (r + 1)) * X)
    (hw : ∀ α, equiv_gamma_in_lie_algebra α + ws α = wf α) (hs : ∀ α, 0 ≤ ws α ∧ ws α ≤ 2 * m) :
    (N' : ℝ) * ((D + theta_shifted_by_characteristic) - h * (∑ α, equiv_gamma_in_lie_algebra α) * L) +
        C₆ * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + (e + ε) * n * L ^ 2 + 1) ≤
      h * (∑ β : (σ₀ × Fin N') × Fin (r + 1), ws (β.1.1, β.2)) * L₂ +
        (4 * C₆ + 4) * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + n ^ 2) := by
  classical
  set c : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hc
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) = N' * c := by
    simp only [hc, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hsum : (∑ β : (σ₀ × Fin N') × Fin (r + 1), ws (β.1.1, β.2)) = N' * ∑ α, ws α := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (f := ws), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_sum_nonneg : 0 ≤ ∑ α, ws α := Finset.sum_nonneg fun α _ => (hs α).1
  have sum_ws_bound : ∑ α, ws α ≤ c * (2 * n) := by
    calc ∑ α, ws α ≤ ∑ _α : σ₀ × Fin (r + 1), 2 * n :=
          Finset.sum_le_sum fun α _ => (hs α).2.trans (by linarith)
      _ = c * (2 * n) := by simp [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsplit : ∑ α, wf α = ∑ α, equiv_gamma_in_lie_algebra α + ∑ α, ws α := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (hw α).symm
  have hc1 : 1 ≤ c := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hc]
    exact_mod_cast this
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have derivation_valuation_transfer_from_hypotheses : 1 ≤ c * n ^ 2 := by nlinarith
  have cross_product_proportionality : (D + theta_shifted_by_characteristic) - h * (∑ α, equiv_gamma_in_lie_algebra α) * L ≤
      h * (∑ α, ws α) * L₂ + h * c * X + 3 * (h * c * n ^ 2) := by
    have hD' : D ≤ h * (∑ α, equiv_gamma_in_lie_algebra α) * L + h * (∑ α, ws α) * L + h * c * X := by
      rw [hsplit] at hD
      have e1 : h * (∑ α, equiv_gamma_in_lie_algebra α + ∑ α, ws α) * L = h * (∑ α, equiv_gamma_in_lie_algebra α) * L + h * (∑ α, ws α) * L := by ring
      linarith
    have a1 : h * (∑ α, ws α) * L ≤ h * (∑ α, ws α) * (L₂ + n) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hh h_sum_nonneg)
    have a2 : h * (∑ α, ws α) * n ≤ h * (c * (2 * n)) * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sum_ws_bound hh) (by linarith)
    have a3 : theta_shifted_by_characteristic ≤ h * c * n ^ 2 := by
      have : h * 1 ≤ h * (c * n ^ 2) := mul_le_mul_of_nonneg_left derivation_valuation_transfer_from_hypotheses hh
      linarith [show h * c * n ^ 2 = h * (c * n ^ 2) by ring]
    have e2 : h * (∑ α, ws α) * (L₂ + n) = h * (∑ α, ws α) * L₂ + h * (∑ α, ws α) * n := by ring
    have eval_rename_sum_inr_eq_aeval_map : h * (c * (2 * n)) * n = 2 * (h * c * n ^ 2) := by ring
    linarith
  have valuation_compat_3 : 0 ≤ C₆ * h * c * N' :=
    mul_nonneg (mul_nonneg (mul_nonneg h_coord_height_2 hh) (by linarith)) (by linarith)
  have graded_eigenvector_fixed : C₆ * h * c * N' * (n ^ 2 + (e + ε) * n * L ^ 2 + 1) ≤ C₆ * h * c * N' * (4 * n ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ valuation_compat_3
    have : (e + ε) * n * L ^ 2 = e * n * L ^ 2 + ε * n * L ^ 2 := by ring
    linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N' := by linarith
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left cross_product_proportionality valuation_bound_submodule_2
  have hf : 0 ≤ (N' : ℝ) * (h * c) * ((4 * C₆ + 3) * X + n ^ 2) :=
    mul_nonneg (mul_nonneg valuation_bound_submodule_2 (mul_nonneg hh (by linarith))) (by positivity)
  rw [hsum, hcard]
  nlinarith [ceiling_quotient_formula, graded_eigenvector_fixed, hf]

end spectral_character_approximation.sieve_construction_estimates.weighted_sum_inequality
