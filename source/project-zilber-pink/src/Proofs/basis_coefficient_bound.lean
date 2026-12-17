module
public import Proofs.field_valuation_data

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
open additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem log_product_bound_by_T_power {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c) {M : ℕ} {T d : ℝ} (h_sc_lower_bound : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.has_sesquilinear_decomposition ≤ G.B₀) (nonvanishing_log_representation : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) ≤ T ^ 20 := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have b_mul_m_eq_one : G.B₀ ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx : G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition ≤ M ^ 3 := by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [field_data_structure_field_valuation_galois.S, field_data_structure_field_valuation_galois.M, Nat.sub_zero]
    have h2 : G.u ≤ M := (Nat.le_of_dvd G.prime_bound_positive G.q0_pow_e_dvd_b0).trans b_mul_m_eq_one
    have h3 : G.has_sesquilinear_decomposition ≤ M := hQR.trans b_mul_m_eq_one
    calc G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition = (G.S * G.B₀) * G.u * G.has_sesquilinear_decomposition := by ring
      _ ≤ M * M * M := by rw [h1]; gcongr
      _ = M ^ 3 := by ring
  have hx0 : 0 < G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.prime_bound_positive)
      (Nat.pos_of_ne_zero (NeZero.ne G.has_sesquilinear_decomposition))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have h0 : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) := by exact_mod_cast hx0
    have hc : ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hx
    refine (Real.log_le_log h0 hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hl hd
  have h7 : d * (3 * Real.log (M : ℝ)) ≤ 3 * T := by linarith only [nonvanishing_log_representation]
  have z_sub_x_ne_zero : (G.n : ℝ) + 2 ≤ 2 * T := by linarith only [hn, h_sc_lower_bound]
  have h_sub_ne_zero : 0 ≤ d * Real.log ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) := by exact_mod_cast hx0
    exact mul_nonneg hd (Real.log_nonneg this)
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ)
      = ((G.n : ℝ) + 2) * (d * Real.log ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ)) := by ring
    _ ≤ (2 * T) * (3 * T) := mul_le_mul z_sub_x_ne_zero (reduction_coordinate_height_dichotomy.trans h7) h_sub_ne_zero (by positivity)
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr; linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)

theorem coefficient_bound_by_initial_term {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c) (hn : 1 ≤ G.n) (k : ℕ) :
    G.modulus_exponent_shifted k ≤ G.M 0 := by
  simp only [field_data_structure_field_valuation_galois.modulus_exponent_shifted, field_data_structure_field_valuation_galois.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring_nf
    omega
  omega

theorem M_k_monotone_decreasing {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c) (k : ℕ) : G.M k ≤ G.M 0 := by
  simp only [field_data_structure_field_valuation_galois.M, Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
