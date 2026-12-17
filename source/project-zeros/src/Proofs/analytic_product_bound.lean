module
public import Proofs.field_valuation_data

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains

theorem analytic_bound_under_m {T β Y supported_by_K_only q d M : ℝ} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (h_supported_by_k_2 : 1 ≤ supported_by_K_only) (supported_by_k_3 : supported_by_K_only ≤ T) (integral_valued_implies_bounded_denominator : 1 ≤ q) (hq : q ≤ T) (moller_column_decomposition : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (supported_by_K_only ^ 4 * (supported_by_K_only ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (supported_by_K_only ^ 4 * (supported_by_K_only ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = β * T := ⟨_, rfl⟩
  rw [← b_def] at hM
  have h_equivariant_perm : T ≤ B := by rw [b_def]; nlinarith
  have h_card_le_iterate : β ≤ B := by rw [b_def]; nlinarith
  have h_b_lower_bound : 100 ≤ B := le_trans hT h_equivariant_perm
  have hB1 : 1 ≤ B := by linarith
  have h_supported_in_b : supported_by_K_only ≤ B := supported_by_k_3.trans h_equivariant_perm
  have h_choose_property : q ≤ B := hq.trans h_equivariant_perm
  have d_le_b : d ≤ B := hd.trans h_equivariant_perm
  have h_integrally_closed : (R : ℝ) ≤ n + 1 := by exact_mod_cast hR
  have z_sub_x_ne_zero : 8 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h32 : 32 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h_strict_witness : 1 ≤ Y ^ n := one_le_pow₀ hY
  have spectrum_map_composition_2 : T * ((T ^ 20) ^ c₁ * (supported_by_K_only ^ 4 * (supported_by_K_only ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β)) ≤
      B ^ (20 * c₁ + 13) := by
    calc T * ((T ^ 20) ^ c₁ * (supported_by_K_only ^ 4 * (supported_by_K_only ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))
        ≤ B * ((B ^ 20) ^ c₁ * (B ^ 4 * (B ^ 2 * B ^ 2)) * (B ^ 2 * B * B)) := by
          gcongr
      _ = B ^ (20 * c₁ + 13) := by ring
  have hE : 4 * R + 1 ≤ 5 * (n + 1) := by omega
  have h_main_result_3 : (T * ((T ^ 20) ^ c₁ * (supported_by_K_only ^ 4 * (supported_by_K_only ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) ≤
      (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) :=
    (pow_le_pow_left₀ (by positivity) spectrum_map_composition_2 _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have beta_in_t : β * T ^ 20 ≤ B ^ 20 := by
    rw [b_def, mul_pow]
    gcongr
    exact le_self_pow₀ hβ (by norm_num)
  have hP : 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ (20 * c₁ + 4) := by
    calc 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ 2 * B * B * (B ^ 20) ^ c₁ := by
          gcongr
      _ = B ^ (20 * c₁ + 4) := by ring
  have hk : B ^ (20 * c₁ + 4) + 1 ≤ B ^ (20 * c₁ + 5) := by
    have h1 : 1 ≤ B ^ (20 * c₁ + 4) := one_le_pow₀ hB1
    have h2 : B ^ (20 * c₁ + 5) = B ^ (20 * c₁ + 4) * B := by ring
    rw [h2]
    nlinarith
  have zmod_two_2 : 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1 ≤ Y ^ n * B ^ (20 * c₁ + 5) := by
    have h0 : 0 ≤ 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ := by positivity
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have ext_2 : supported_by_K_only ^ 4 * (supported_by_K_only ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : supported_by_K_only ^ 4 * (supported_by_K_only ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have exp_nilpotent_intertiner : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_right _ hc
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

end additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
