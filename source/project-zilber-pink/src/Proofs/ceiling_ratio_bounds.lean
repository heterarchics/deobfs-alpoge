module
public import Proofs.composite_approximation

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.zmod_equidistribution_main

theorem ceiling_ratio_bounds_truncation_defect_and_composite_approximation {lo lam : ℝ} (hlo : 0 < lo) (is_homogeneous_2 : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq : 0 < lam / lo := div_pos is_homogeneous_2 hlo
  have hc : 0 < ⌈lam / lo⌉₊ := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have h_abs_m_eq : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_k_le_d : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have h_k_pos : (0 : ℝ) < k := by rw [h_k_le_d]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [h_k_le_d]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos is_homogeneous_2 h_k_pos, ?_⟩
  rw [div_le_iff₀ h_k_pos]
  rw [div_le_iff₀ hlo] at hle
  linarith

theorem scaled_gap_inequalities {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have z_sub_x_ne_zero : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have from_membership : (1 : ℝ) < k := by linarith
  have h_k_pos : (0 : ℝ) < k := by linarith
  have k_ne_m : (k : ℝ) ≠ 0 := h_k_pos.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one h_k_pos]; exact from_membership
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have theorem_implies : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht from_membership, ?_, ?_⟩
  · have h_k_minus_one_ne_zero : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [theorem_implies]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [theorem_implies]
    nlinarith

theorem explicit_modulus_formula {lam : ℝ} (is_homogeneous_2 : 0 < lam) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    power_param (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have k_ne_m : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold power_param
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end additive_combinatorics_sieve.zmod_equidistribution_main
