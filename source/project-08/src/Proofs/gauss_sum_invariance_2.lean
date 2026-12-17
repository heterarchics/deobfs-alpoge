module
public import Proofs.weierstrass_linear_independence

public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

namespace orbit_property_under_no_small_lift

theorem scalar_mult_invariant {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    eigenspace_of_vector (c • w) = eigenspace_of_vector w := by
  ext a
  change (∃ s : ZMod p, (c • w) ᵥ* a = s • (c • w)) ↔ ∃ s : ZMod p, w ᵥ* a = s • w
  simp only [Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h := congrArg (fun v => c⁻¹ • v) hs
    simpa [smul_smul, smul_comm s c, ← mul_assoc, inv_mul_cancel₀ hc] using h
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem standard_basis_vector_embedding (p : ℕ) :
    (fun i => (((![1, 0] : Fin 2 → ℤ) i : ℤ) : ZMod p)) = standard_basis_vector_weierstrass_norm_bound_main_chain p := by
  funext i
  fin_cases i <;> simp [standard_basis_vector_weierstrass_norm_bound_main_chain]

theorem polynomial_inequality_q_P_d (q P d : ℝ) (hq : 2 ≤ q) (hP : 0 ≤ P) (hd : 5 * P ≤ d) :
    q ^ 4 * (180 * P) ^ 2 ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 := by
  have h5 : (5 * P) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have hP2 : 0 ≤ q ^ 3 * P ^ 2 := by positivity
  have key : q ^ 3 * P ^ 2 * (32400 * q) ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hP2
  calc q ^ 4 * (180 * P) ^ 2 = q ^ 3 * P ^ 2 * (32400 * q) := by ring
    _ ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) := key
    _ = 10 ^ 4 * (q - 1) * q ^ 3 * (5 * P) ^ 2 := by ring
    _ ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq3)

end orbit_property_under_no_small_lift

open orbit_property_under_no_small_lift in
theorem orbit_property_implication_chain_weierstrass_norm_bound_main_chain_3 : orbit_property_implication_chain_weierstrass_norm_bound_main_chain_2 := by
  intro hC hF hD p _ Λ ν hp hΛ hν h_rho_short
  have hp3 : 3 ≤ p := le_trans (by norm_num) hp
  have hoff : ∀ t : ZMod p, standard_basis_vector_weierstrass_norm_bound_main_chain p ≠ t • ν := by
    intro t ht
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      have h0 := congrFun ht 0
      simp [standard_basis_vector_weierstrass_norm_bound_main_chain] at h0
    have hμ := h_rho_short ![1, 0] (by
        rw [standard_basis_vector_embedding]
        intro h
        have h0 := congrFun h 0
        simp [standard_basis_vector_weierstrass_norm_bound_main_chain] at h0)
      (by rw [standard_basis_vector_embedding, ht, scalar_mult_invariant t height_of_finite_family_nonneg])
    simp at hμ
    omega
  obtain ⟨S, x, hcard, h0, bound_add_diophantine_approximation_bounds_7, hmul, hdisj, hdiag⟩ := hF p ν hp3 hν hoff
  have hδ := hD p Λ ν hp hΛ hν h_rho_short
  refine hC p Λ (eigenspace_of_vector ν) (ZMod p)ˣ S x (sum_weierstrass_p_squared Λ (coset_finset (standard_basis_vector_weierstrass_norm_bound_main_chain p) ν)) hΛ h0 bound_add_diophantine_approximation_bounds_7 hmul
    hdisj (fun i => by rw [hdiag i]) ?_
  rw [hcard, ZMod.card_units]
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp3
  push_cast [Nat.cast_sub hp1]
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num) hp3
  have hP : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have h5 : 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) ≤ ‖sum_weierstrass_p_squared Λ (coset_finset (standard_basis_vector_weierstrass_norm_bound_main_chain p) ν)‖ := by
    rw [← mul_div_assoc]; exact hδ
  have := polynomial_inequality_q_P_d (p : ℝ) _ _ hq hP h5
  rw [mul_div_assoc]
  linarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
