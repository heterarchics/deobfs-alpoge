module

public import Proofs.sieve_weighted_measure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.shifted_floor_index_bounds

open additive_combinatorics_sieve

def shifted_floor_index (Hn : ℝ) {k : ℕ} (u : Fin k) : ℤ := ⌊Hn⌋ + 1 + (u : ℕ)

theorem shifted_floor_index_injective (Hn : ℝ) {k : ℕ} : Function.Injective (shifted_floor_index Hn (k := k)) := by
  intro u v huv
  unfold shifted_floor_index at huv
  exact Fin.ext (by omega)

theorem shifted_floor_exceeds_Hn (Hn : ℝ) {k : ℕ} (u : Fin k) : Hn < (shifted_floor_index Hn u : ℝ) := by
  unfold shifted_floor_index
  have h1 := Int.lt_floor_add_one Hn
  have h2 : (0 : ℝ) ≤ ((u : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  linarith

theorem shifted_floor_at_least_two {Hn : ℝ} (term_odirzr : 1 ≤ Hn) {k : ℕ} (u : Fin k) : 2 ≤ shifted_floor_index Hn u := by
  unfold shifted_floor_index
  have : (1 : ℤ) ≤ ⌊Hn⌋ := Int.le_floor.2 (by exact_mod_cast term_odirzr)
  omega

theorem shifted_floor_upper_bound {Hn : ℝ} (term_odirzr : 1 ≤ Hn) {k : ℕ} (u : Fin k) :
    |((shifted_floor_index Hn u : ℤ) : ℝ)| ≤ Hn + k := by
  have h2 := shifted_floor_at_least_two term_odirzr u
  have hpos : (0 : ℝ) ≤ ((shifted_floor_index Hn u : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ shifted_floor_index Hn u)
  rw [abs_of_nonneg hpos]
  unfold shifted_floor_index
  have h1 := Int.floor_le Hn
  have hu : ((u : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast u.isLt
  push_cast
  linarith

theorem exponential_weight_ratio_bound {g : Parameters} {K : ℤ} (hr : Real.exp (K * g.η) ≤ 1.9) {i : ℕ} (hi : i < K.toNat)
    {μ : ℝ} (hμ : μ ∈ g.pairing_map i) : g.β ≤ μ ∧ μ ≤ 19 / 10 * g.β := by
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  simp only [Parameters.pairing_map, Set.mem_Ioc] at hμ
  constructor
  · have h1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  · have h_dim_extension : ((i : ℝ) + 1) ≤ (K : ℝ) := by
      have : ((i : ℤ) + 1) ≤ K := by omega
      exact_mod_cast this
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_dim_extension hη.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * 1.9 :=
      mul_le_mul_of_nonneg_left (h2.trans hr) hβ.le
    have h4 : μ ≤ g.β * 1.9 := by
      have := hμ.2
      push_cast at this
      linarith
    norm_num at h4 ⊢
    linarith

theorem bound_N_times_T_inv {c c₀ : ℕ} {Θ : ℝ} (hΘ : 12 ≤ Θ) (hc : 2 * c + 2 ≤ c₀) (M k : ℕ) {h hi ϖ T : ℝ} (t : ℝ≥0)
    (h_ratio_nonneg : 0 ≤ hi) (hhi : hi ≤ 2 * h) (hϖ : 0 ≤ ϖ) (hT : 0 < T) :
    (12 * Θ) ^ c * M * (k * hi * t * ϖ + hi ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T) ≤
      Θ ^ c₀ * M * (k * h * t * ϖ + h ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T) := by
  have hh : 0 ≤ h := by linarith
  have a1 : 0 ≤ (k : ℝ) * h * t * ϖ := by positivity
  have h_digit_weighted : (k : ℝ) * hi * t * ϖ ≤ 2 * ((k : ℝ) * h * t * ϖ) := by
    have : (k : ℝ) * hi * t * ϖ = hi * ((k : ℝ) * t * ϖ) := by ring
    have h2 : (k : ℝ) * h * t * ϖ = h * ((k : ℝ) * t * ϖ) := by ring
    have h0 : 0 ≤ (k : ℝ) * t * ϖ := by positivity
    rw [this, h2]
    nlinarith
  have a2 : hi ^ 2 ≤ 4 * h ^ 2 := by nlinarith
  have a3 : 0 ≤ (M : ℝ) * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have a_le_t_minus_invR_times_J_with_Q : 0 ≤ (k : ℝ) ^ 2 * (t : ℝ) ^ 2 / T := div_nonneg (by positivity) hT.le
  set S := (k : ℝ) * h * t * ϖ + h ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T with hS
  have hS0 : 0 ≤ S := by positivity
  have opaque_X_property_from_group_data : (k : ℝ) * hi * t * ϖ + hi ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T ≤ 4 * S := by
    rw [hS]
    nlinarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have hp1 : (12 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
  have hp2 : Θ ^ (2 * c + 2) ≤ Θ ^ c₀ := pow_le_pow_right₀ h_defect_lower_bound hc
  have hp3 : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have house_pow_le_pow_house : 4 * (12 * Θ) ^ c ≤ Θ ^ c₀ := by
    have e : Θ ^ (2 * c + 2) = Θ ^ 2 * Θ ^ c * Θ ^ c := by ring
    rw [mul_pow]
    have h_third_3 : 0 ≤ Θ ^ c := by positivity
    calc 4 * ((12 : ℝ) ^ c * Θ ^ c) ≤ Θ ^ 2 * (Θ ^ c * Θ ^ c) := by
          have : (12 : ℝ) ^ c * Θ ^ c ≤ Θ ^ c * Θ ^ c := mul_le_mul_of_nonneg_right hp1 h_third_3
          have h12 : 0 ≤ (12 : ℝ) ^ c * Θ ^ c := by positivity
          nlinarith
      _ = Θ ^ (2 * c + 2) := by rw [e]; ring
      _ ≤ Θ ^ c₀ := hp2
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (12 * Θ) ^ c * M := by positivity
  calc (12 * Θ) ^ c * M * ((k : ℝ) * hi * t * ϖ + hi ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T)
      ≤ (12 * Θ) ^ c * M * (4 * S) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data hX
    _ = (4 * (12 * Θ) ^ c) * M * S := by ring
    _ ≤ Θ ^ c₀ * M * S := by
        apply mul_le_mul_of_nonneg_right _ hS0
        exact mul_le_mul_of_nonneg_right house_pow_le_pow_house hM

end spectral_character_approximation.canonical_submodule_pair.shifted_floor_index_bounds
