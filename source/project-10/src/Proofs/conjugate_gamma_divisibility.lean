module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem conjugate_gamma0_divisibility {N p : ℕ} (β : SL(2, ℤ)) (h_mem_norm : (N : ℤ) ∣ β 1 0)
    (h_integral_point : (p : ℤ) ∣ β 1 1) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (p * N)) :
    (p : ℤ) ∣ (β⁻¹ * γ * β) 0 1 ∧ (N : ℤ) ∣ (β⁻¹ * γ * β) 1 0 := by
  rw [Gamma0_mem] at hγ
  have hγ' : ((p * N : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hb : ((β 1 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h_integral_point
  have hc : ((β 1 0 : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h_mem_norm
  have h_gamma_one_zero : ((γ 1 0 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨N, by push_cast; ring⟩ hγ')
  have h_log_deriv_mem : ((γ 1 0 : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨p, by push_cast; ring⟩ hγ')
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb, h_gamma_one_zero]
    ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc, h_log_deriv_mem]
    ring

end valuation_height_bounds_4
