module
public import Proofs.cocycle_log_series

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem qparam_has_sum_zero_implies_coeff_zero_valuation_height_bounds_5_2 {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

theorem poincare_series_coefficient_conditions.c_neg_X_eq_c_X (hF : fourier_analytic_identities) (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    (m : ℤ) (X : mat2_zmod_p p) : c ψ m (-X) = c ψ m X := by
  obtain ⟨-, -, H⟩ := H
  obtain ⟨exp_nilpotent_intertiner, hinv, -, ideal_restriction_norm_bound, -⟩ := H ψ hψ
  have main_implication_5 : ∀ τ : ℍ, ModularGroup.S • ModularGroup.S • τ = τ := by
    intro τ
    have hS : ModularGroup.S * ModularGroup.S = -1 :=
      Subtype.ext (by simpa using ModularGroup.S_mul_S_eq)
    rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]
  have hsym : ∀ τ, F ψ (-X) τ = F ψ X τ := by
    intro τ
    have h1 := hinv X (ModularGroup.S • τ)
    rw [main_implication_5] at h1
    simp_rw [hinv _ τ] at h1
    rw [h1, ← (hF p).1 (fun Z => F ψ Z τ) X, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    ring
  rcases lt_or_ge m (-(m₀ : ℤ)) with hm | hm
  · rw [ideal_restriction_norm_bound m _ hm, ideal_restriction_norm_bound m _ hm]
  have hd : ∀ τ : ℍ, HasSum (fun n : ℕ => ((c ψ ((n : ℤ) - m₀) (-X) : ℂ) -
      c ψ ((n : ℤ) - m₀) X) * qParam p τ ^ n) 0 := by
    intro τ
    have h1 := ((exp_nilpotent_intertiner (-X)).2 τ).sub ((exp_nilpotent_intertiner X).2 τ)
    rw [hsym τ, sub_self] at h1
    simpa only [sub_mul] using h1
  have h0 := qparam_has_sum_zero_implies_coeff_zero_valuation_height_bounds_5_2 (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) hd
    (m + m₀).toNat
  rw [sub_eq_zero, Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h0
  exact_mod_cast h0

end valuation_height_bounds_4
