module
public import Proofs.weierstrass_linear_independence

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open diophantine_approximation_height_bounds

namespace matrix_orbit_property

theorem card_nonzero_vectors_zmod_p (p : ℕ) [Fact p.Prime] :
    (Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} : ℝ) = (p : ℝ) ^ 2 - 1 := by
  have h1 : Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} = p ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [h1, Nat.cast_sub h2]
  push_cast
  ring

theorem polynomial_inequality_q_P_d (p b d : ℝ) (hp : 2 ≤ p) (hb : 0 ≤ b) (hd : 5 * b ≤ d) :
    p ^ 4 * (180 * b) ^ 2 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by
  have hsq : 25 * b ^ 2 ≤ d ^ 2 := by nlinarith
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hnum : 32400 * p ^ 4 ≤ 250000 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  have hc : 0 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  calc p ^ 4 * (180 * b) ^ 2 = 32400 * p ^ 4 * b ^ 2 := by ring
    _ ≤ 250000 * (p ^ 2 - 1) * p ^ 2 * b ^ 2 := by gcongr
    _ = 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * (25 * b ^ 2) := by ring
    _ ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by gcongr

end matrix_orbit_property

theorem matrix_orbit_implication_chain_main : matrix_orbit_property_implication_chain := by
  intro hC hF hD p _ Λ J hp hΛ left_kernel_of_one_minus_eps
  obtain ⟨S, x, hcard, h0, bound_add_diophantine_approximation_bounds_7, hmul, hdisj, hdiag⟩ := hF p J (by omega) left_kernel_of_one_minus_eps
  refine hC p Λ (span_of_identity_and_J J) _ S x (sum_weierstrass_p_squared Λ {standard_basis_vector_weierstrass_norm_bound_main_chain p}) hΛ h0 bound_add_diophantine_approximation_bounds_7 hmul hdisj
    (fun i => by rw [hdiag i]) ?_
  have hδ := hD p Λ hp hΛ
  rw [matrix_orbit_property.card_nonzero_vectors_zmod_p, hcard]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hb : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have key := matrix_orbit_property.polynomial_inequality_q_P_d p _ ‖sum_weierstrass_p_squared Λ {standard_basis_vector_weierstrass_norm_bound_main_chain p}‖ hp2 hb
    (by rw [← mul_div_assoc]; exact hδ)
  rw [mul_div_assoc]
  push_cast
  linarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
