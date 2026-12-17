module
public import Proofs.theta_series_modular_lift

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace eta_shift_gauss_sum

theorem eta_shift_by_one (z : ℂ) :
    ModularForm.eta (z + 1) = Complex.exp (2 * π * Complex.I / 24) * ModularForm.eta z := by
  have hq : ∀ m : ℕ, ModularForm.eta_q m (z + 1) = ModularForm.eta_q m z := by
    intro m
    rw [ModularForm.eta_q_eq_pow, ModularForm.eta_q_eq_pow, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [ModularForm.eta, hq, Function.Periodic.qParam]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem gauss_sum_identity_concrete_instance {p n s k : ℕ} [hp : Fact p.Prime] (hp_lower_bound : 20 ≤ p) (ht : is_admissible_triple_valuation_height_bounds_5 p n s k)
    (N : ℤ) (hN : N ≡ 2 * n [ZMOD 48]) (x : Fin 3 → ZMod p) (hx : (N : ZMod p) = x ⬝ᵥ x) :
    Complex.exp (2 * π * Complex.I * N / (48 * p)) * Complex.exp (2 * π * Complex.I / 24) ^ s = scaled_additive_character (x ⬝ᵥ x) := by
  have h_four_le_b_pow : (48 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 48 := by
      have : ((48 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact (ZMod.natCast_eq_zero_iff 48 p).mp this
    have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
    have hpr := hp.out
    interval_cases p <;> first | omega | norm_num at hpr
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (48 : ZMod p) * w = 1 :=
    ⟨((48 : ZMod p)⁻¹).val, by simp [mul_inv_cancel₀ h_four_le_b_pow]⟩
  obtain ⟨u, hu⟩ : (p : ℤ) ∣ 48 * w - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw, sub_self]
  obtain ⟨j, hj⟩ : (48 : ℤ) ∣ N - 2 * n := (Int.ModEq.dvd hN.symm)
  obtain ⟨t, h_norm_sq_nonneg⟩ : ∃ t : ℕ, n + s * p = 24 * t := by
    obtain ⟨hn, z_sub_x_ne_zero, hc⟩ := ht
    have h3 : (n + s * p) % 3 = 0 := by
      rcases hc with ⟨hp3, rfl, -⟩ | ⟨hp3, rfl, -⟩ <;>
        rcases hn with rfl | rfl | rfl | rfl <;> omega
    have h_m_bound_2 : (n + s * p) % 8 = 0 := by
      rcases hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
    exact ⟨(n + s * p) / 24, by omega⟩
  have hinv : (48 : ZMod p)⁻¹ = (w : ZMod p) := inv_eq_of_mul_eq_one_right hw
  have hchar : scaled_additive_character (x ⬝ᵥ x) = Complex.exp (2 * π * Complex.I * ((w * N : ℤ) : ℂ) / p) := by
    rw [scaled_additive_character, ← hx, hinv, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [hchar, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(u * t - 2 * s * w + j * u), ?_⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu' : (48 * w - 1 : ℂ) = p * u := by exact_mod_cast hu
  have hj' : (N : ℂ) - 2 * n = 48 * j := by exact_mod_cast hj
  have ht' : (n : ℂ) + s * p = 24 * t := by exact_mod_cast h_norm_sq_nonneg
  push_cast
  field_simp
  linear_combination 24 * (-((N : ℂ) + 2 * p * s) * hu' - p * u * hj' - 2 * p * u * ht')

end eta_shift_gauss_sum

open eta_shift_gauss_sum in
theorem t_slash_transform_under_T_main : t_slash_transform_under_T := by
  intro p n s k _ κ hp_lower_bound ht hκ τ x
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [modular_T_smul, coe_vadd]
    push_cast
    ring
  have hden : denom ModularGroup.T τ = 1 := by simp [denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_apply, hden, _root_.one_zpow, mul_one]
  simp only [eta_power_theta_series, theta_series_mod_p]
  rw [hT, eta_shift_by_one, mul_pow, ← mul_assoc, ← mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  congr 1
  congr 1
  funext v
  split_ifs with boolean_component_weight
  · by_cases h0 : κ v = 0
    · simp [h0]
    have infimum_related_value : v ⬝ᵥ v ≡ 2 * n [ZMOD 48] := by
      have hsq := hκ.1 v
      split_ifs at hsq with hc
      · exact hc.2
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hsq) h0
    have hx : (((v ⬝ᵥ v : ℤ)) : ZMod p) = x ⬝ᵥ x := by
      subst boolean_component_weight
      simp [dotProduct]
    rw [← gauss_sum_identity_concrete_instance hp_lower_bound ht _ infimum_related_value x hx]
    have hsplit : Complex.exp (2 * π * Complex.I * ((τ : ℂ) + 1) * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) =
        Complex.exp (2 * π * Complex.I * τ * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) *
          Complex.exp (2 * π * Complex.I * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hsplit]
    ring
  · simp

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
