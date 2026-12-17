module
public import Proofs.cusp_form_integral_decay
public import Proofs.gamma0_power_level
public import Proofs.modular_series_subsample
public import Proofs.modular_sum_valuation_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private theorem period_map_linearity {b e : ℕ → ℤ}
    (hb : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (b n : ℂ) * q ^ n)
    (he : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (e n : ℂ) * q ^ n) (c d : ℤ) (γ : SL(2, ℤ))
    (τ : ℍ) : modular_action_difference (period_function fun n => c * b n - d * e n) γ τ =
      c * modular_action_difference (period_function b) γ τ - d * modular_action_difference (period_function e) γ τ := by
  simp only [modular_action_difference, q_expansion_linear hb he]
  ring

private theorem dilation_period_decomposition (hU : gamma0_conjugation_mod_pk) {a : ℕ → ℤ} {M N : ℕ}
    (k : ℕ) (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_action_difference (period_function a) γ τ = modular_action_difference (period_function a) γ τ')
    (hMN : M ∣ N) (h_divisibility_2 : 2 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ, modular_action_difference (period_function fun n => a (2 ^ k * n)) γ τ =
      2 ^ k * modular_action_difference (period_function a) γ τ + modular_action_difference (period_function a) g τ := by
  obtain ⟨ρ, δ, hδ⟩ := hU N 2 k Nat.prime_two h_divisibility_2 γ hγ
  have hh : 0 < 2 ^ k := by positivity
  obtain ⟨g, hg, h_mem_graded_ideal⟩ := modular_sum_decomposition_valuation_height_bounds_5 (Φ := period_function a) (h := 2 ^ k) hh hMN hΦ hγ
    ρ δ fun i => ⟨(hδ i).1, by push_cast; exact (hδ i).2⟩
  refine ⟨g, hg, fun τ => ?_⟩
  have h := h_mem_graded_ideal τ
  rw [sum_decomposition_modular_series ha hh, sum_decomposition_modular_series ha hh] at h
  push_cast at h
  exact h

private theorem uniform_multiplication_period_identity {a : ℕ → ℤ} {M N : ℕ}
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_action_difference (period_function a) γ τ = modular_action_difference (period_function a) γ τ')
    (h_valuation_six : ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N) (k : ℤ) (from_membership : 1 ≤ k) (hk : 6 * k ≤ 60)
    (H : ∀ γ ∈ Gamma0 N, ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      k * modular_action_difference (period_function a) γ τ = modular_action_difference (period_function a) g τ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧ ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
      m * (period_function a (γ • τ) - period_function a τ) = period_function a (γ' • τ) - period_function a τ := by
  refine ⟨(6 * k).toNat, by omega, by omega, fun γ hγ => ?_⟩
  obtain ⟨g, hg, h_mem_graded_ideal⟩ := H _ (h_valuation_six γ hγ)
  refine ⟨g, hg, fun τ => ?_⟩
  have reduction_coordinate_height_dichotomy := period_power_homomorphism hΦ hγ 6 τ
  rw [zpow_ofNat] at reduction_coordinate_height_dichotomy
  have hm : (((6 * k).toNat : ℕ) : ℂ) = ((6 * k : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  change _ * modular_action_difference (period_function a) γ τ = modular_action_difference (period_function a) g τ
  rw [← h_mem_graded_ideal τ, reduction_coordinate_height_dichotomy, hm]
  push_cast
  ring

theorem chain_to_cusp_form_multiplier_property_holds : chain_to_valuation_height_bounds_5_3 := by
  intro hE hU hH W M f a hM trunc_error_bound_2 hC
  have ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n :=
    fun q hq => hC.cusp_form_q_expansion_summable_valuation_height_bounds_5_3 hq
  have hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_action_difference (period_function a) γ τ = modular_action_difference (period_function a) γ τ' :=
    fun γ hγ τ τ' => (hE M f a hM hC).2.2.1 γ hγ τ τ'
  have hΓ : Gamma1 M ≤ Gamma0 M := Gamma1_in_Gamma0 M
  obtain ⟨N, hMN, h_divisibility_2, h_valuation_six⟩ : ∃ N : ℕ, M ∣ N ∧ 2 ∣ N ∧ ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N := by
    rcases Nat.even_or_odd M with homogeneous_form_eval_diophantine_approximation_main_2 | hodd
    · exact ⟨M, dvd_rfl, even_iff_two_dvd.mp homogeneous_form_eval_diophantine_approximation_main_2, fun γ hγ => Subgroup.pow_mem _ hγ 6⟩
    · exact ⟨2 * M, dvd_mul_left M 2, dvd_mul_right 2 M, fun γ hγ => gamma0_sixth_power_level hodd hγ⟩
  have h_prime_two := fun n => trunc_error_bound_2.2.2 2 n Nat.prime_two
  have main_implication_one_holds_number_theoretic_transfer := fun q (hq : ‖q‖ < 1) => summable_subseries_hn ha (h := 2 ^ 1) (by norm_num) hq
  set t := hasse_count W 2 with ht
  by_cases hb : (2 : ℤ) ∣ W.Δ
  ·
    have height_eq_one_when_in_ring : t ^ 2 ≤ 1 := by
      have := (hH W 2 Nat.prime_two).2 (by exact_mod_cast hb)
      rw [← ht] at this
      rw [this]
      split_ifs <;> norm_num
    have product_valuation_bound_relation_valuation_construction : -1 ≤ t ∧ t ≤ 1 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -2 by omega]
      · nlinarith [show 2 ≤ t by omega]
    have h_deg : (fun n => a (2 ^ 1 * n)) = fun n => t * a n - 0 * a n := by
      funext n
      rw [pow_one, h_prime_two n]
      simp [bad_reduction_indicator, hb]
    refine uniform_multiplication_period_identity hΦ h_valuation_six (2 - t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g, hg, h_mem_graded_ideal⟩ := dilation_period_decomposition hU 1 ha hΦ hMN h_divisibility_2 hγ
    refine ⟨g⁻¹, inv_mem hg, fun τ => ?_⟩
    have h := h_mem_graded_ideal τ
    rw [h_deg, period_map_linearity ha ha] at h
    have hinv := period_power_homomorphism hΦ (hΓ hg) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [hinv]
    push_cast at h ⊢
    linear_combination -h
  ·
    have h_schanuel_eventually : t ^ 2 ≤ 8 := by
      have := (hH W 2 Nat.prime_two).1 (by exact_mod_cast hb)
      rw [← ht] at this
      push_cast at this
      linarith
    have product_valuation_bound_relation_valuation_construction : -2 ≤ t ∧ t ≤ 2 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -3 by omega]
      · nlinarith [show 3 ≤ t by omega]
    have h_deg : (fun n => a (2 ^ 2 * n)) = fun n => t * a (2 ^ 1 * n) - 2 * a n := by
      funext n
      have h4 : 2 ^ 2 * n = 2 * (2 * n) := by ring
      rw [h4, h_prime_two (2 * n), pow_one]
      simp [bad_reduction_indicator, hb]
    refine uniform_multiplication_period_identity hΦ h_valuation_six (6 - 2 * t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g₂, hg₂, h_dilation_period⟩ := dilation_period_decomposition hU 1 ha hΦ hMN h_divisibility_2 hγ
    obtain ⟨g₄, hg₄, h_dilation_decomp⟩ := dilation_period_decomposition hU 2 ha hΦ hMN h_divisibility_2 hγ
    refine ⟨g₂ ^ t * g₄⁻¹, mul_mem (zpow_mem hg₂ t) (inv_mem hg₄), fun τ => ?_⟩
    have h2 := h_dilation_period τ
    have h4 := h_dilation_decomp τ
    rw [h_deg, period_map_linearity main_implication_one_holds_number_theoretic_transfer ha, h2] at h4
    have hinv := period_power_homomorphism hΦ (hΓ hg₄) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [period_additivity_on_product hΦ (hΓ (zpow_mem hg₂ t)), period_power_homomorphism hΦ (hΓ hg₂), hinv]
    push_cast at h4 ⊢
    linear_combination -h4

end valuation_height_bounds_4
