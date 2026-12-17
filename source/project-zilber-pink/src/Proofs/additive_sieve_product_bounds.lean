module
public import Proofs.sieve_parameter_context

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem polynomial_inequality_bound_additive_combinatorics_sieve_4 {c c' h_b_le_power : ℕ} {u T E real_inner_product_compatibility ℓ : ℝ} (hu0 : 0 ≤ u) (hu_basis : u ≤ T) (hT : 4 ≤ T)
    (h_e_eq_zero : 0 ≤ E) (h_e_le_t : E ≤ T) (log_rho_nonneg_2 : 0 ≤ real_inner_product_compatibility) (log_rho_le_t : real_inner_product_compatibility ≤ T) (nonneg_l : 0 ≤ ℓ) (ell_witness : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ h_b_le_power * E * u ^ c)) * real_inner_product_compatibility + u ^ c' * (u ^ 2 * (T ^ h_b_le_power * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ h_b_le_power * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + h_b_le_power + c + 5) := by
  have valuation_subring_integral : 0 < T := by linarith
  have monic_map_eq : u ^ c' ≤ T ^ c' := pow_le_pow_left₀ hu0 hu_basis c'
  have unitary_inverse_product : u ^ c ≤ T ^ c := pow_le_pow_left₀ hu0 hu_basis c
  have exponential_inverse_for_level_two : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu0 hu_basis 2
  have h_pow_nonneg_10 : 0 ≤ ℓ ^ c := pow_nonneg nonneg_l c
  calc _ ≤ 2 * T ^ c' * (T ^ 2 * (T ^ h_b_le_power * T * T ^ c)) * T +
        T ^ c' * (T ^ 2 * (T ^ h_b_le_power * T * T ^ c)) * T + T ^ c' * T * (T * (T ^ h_b_le_power * T * T ^ c)) * T := by
        gcongr
    _ = 4 * T ^ (c' + h_b_le_power + c + 4) := by ring
    _ ≤ T * T ^ (c' + h_b_le_power + c + 4) := mul_le_mul_of_nonneg_right hT (pow_pos valuation_subring_integral _).le
    _ = T ^ (c' + h_b_le_power + c + 5) := by ring

theorem scaled_product_bound_additive_combinatorics_sieve {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (h_e_eq_zero : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  have h1 : 2 * (c : ℝ) * u ^ (a + c + 1) ≤ u ^ (a + c + 2) := by
    have := mul_le_mul_of_nonneg_left hu (pow_pos hu0 (a + c + 1)).le
    rw [pow_succ u (a + c + 1)]; linarith
  calc (c : ℝ) * (u * (β * E * u ^ c)) ≤ (c : ℝ) * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (2 * (c : ℝ) * u ^ (a + c + 1)) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left (h1.trans hT) hβ

theorem power_of_product_bound {a : ℕ} {u E : ℝ} (hu : 2 ≤ u) (h_e_eq_zero : 0 ≤ E) (hE : E ≤ 2 * u ^ a) :
    (E * u ^ 2) ^ 2 ≤ u ^ (2 * a + 6) := by
  have hu0 : 0 < u := by linarith
  have h4 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  calc (E * u ^ 2) ^ 2 ≤ (2 * u ^ a * u ^ 2) ^ 2 := by gcongr
    _ = 4 * u ^ (2 * a + 4) := by ring
    _ ≤ u ^ 2 * u ^ (2 * a + 4) := mul_le_mul_of_nonneg_right h4 (pow_pos hu0 _).le
    _ = u ^ (2 * a + 6) := by ring

theorem product_bound_via_power_identity {B W M : ℕ} {T u q Y X : ℝ} (analytic_approx_3 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hY : Y ≤ T ^ B) (alt_path_symplectic : T ^ (B + W) = u ^ M) (h_log_height_nonneg_3 : 0 ≤ X) (hX : X ≤ T ^ W) : Y * X ≤ q ^ M := by
  calc Y * X ≤ T ^ B * T ^ W := mul_le_mul hY hX h_log_height_nonneg_3 (pow_nonneg (by linarith) _)
    _ = u ^ M := by rw [← pow_add, alt_path_symplectic]
    _ ≤ q ^ M := pow_le_pow_left₀ hu0 hq M

theorem iterated_product_bound {B W M k n : ℕ} {T u q Y X : ℝ} (analytic_approx_3 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (integral_valued_implies_bounded_denominator : 1 ≤ q) (log_height_nonneg_2 : 0 ≤ Y) (hY : Y ≤ T ^ B) (alt_path_symplectic : T ^ (B + W) = u ^ M) (h_log_height_nonneg_3 : 0 ≤ X)
    (hX : X ≤ (T ^ W) ^ (n + 1)) (hk : M * (n + 1) ≤ k) : Y ^ n * X ≤ q ^ k := by
  have h_r_bound_le_qy : Y ^ n ≤ (T ^ B) ^ (n + 1) :=
    (pow_le_pow_left₀ log_height_nonneg_2 hY n).trans (pow_le_pow_right₀ (one_le_pow₀ analytic_approx_3) (Nat.le_succ n))
  calc Y ^ n * X ≤ (T ^ B) ^ (n + 1) * (T ^ W) ^ (n + 1) :=
        mul_le_mul h_r_bound_le_qy hX h_log_height_nonneg_3 (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = (u ^ M) ^ (n + 1) := by rw [← mul_pow, ← pow_add, alt_path_symplectic]
    _ ≤ (q ^ M) ^ (n + 1) := pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_pow_left₀ hu0 hq M) _
    _ = q ^ (M * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_right₀ integral_valued_implies_bounded_denominator hk

theorem sieve_context_existence (ω : prime_weight_structure) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.bounded_support_step lo Y) (hn : 1 ≤ n)
    (h_sep : n * Real.log Y ≤ T) (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (he : 0 < e) (h_ramification_tower : e ≤ 1 / T) (hτ : 0 < τ)
    (obtain_result : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : sieve_parameter_context, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, h_sep, hT, h_ideal_gen_prop, he, h_ramification_tower, hτ, obtain_result, hΛ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end additive_combinatorics_sieve
