module
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.Nat.Prime.Int

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma SL2Z_coe_to_GL2R_matrix_entry (A : SL(2, ℤ)) (i j : Fin 2) :
    ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) :=
  rfl

theorem atkin_gross_sturmian_bound {k : ℤ} {M p : ℕ} (hp : p.Prime) (h_mem_filter_snd : ¬ p ∣ M) {f : ℍ → ℂ}
    {D : GL (Fin 2) ℝ} (hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1])
    (hf : ∀ γ ∈ Gamma0 M, f ∣[k] γ = f) (hg : ∀ γ ∈ Gamma0 M, (f ∣[k] D) ∣[k] γ = f ∣[k] D) :
    ∃ s : ℤ, ¬ (p : ℤ) ∣ s ∧ ∀ τ : ℍ, f (((s : ℝ) / p) +ᵥ τ) = f τ := by
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * (p : ℤ) ^ 2 - b * M = 1 := by
    have hcop : Nat.Coprime (p ^ 2) M :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h_mem_filter_snd)
    refine ⟨Nat.gcdA (p ^ 2) M, -Nat.gcdB (p ^ 2) M, ?_⟩
    have h := Nat.gcd_eq_gcd_ab (p ^ 2) M
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    linear_combination -h
  have hab' : (a : ℝ) * (p : ℝ) ^ 2 - b * M = 1 := by exact_mod_cast hab
  have ha : (a : ℝ) = (1 + b * M) / (p : ℝ) ^ 2 := by
    field_simp
    linear_combination hab'
  let U : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; (M : ℝ) / p, 1]
    (by simp [Matrix.det_fin_two_of])
  have h_chi_mul : (U : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; (M : ℝ) / p, 1] := rfl
  let L : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
  have hL : L ∈ Gamma0 M := Gamma0_mem.mpr (by simp [L])
  have h_u_le_d : U * D = D * (L : GL (Fin 2) ℝ) := by
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, SL2Z_coe_to_GL2R_matrix_entry, h_chi_mul, hD]
    fin_cases i <;> fin_cases j <;> simp [L, hp₀]
  have hU : f ∣[k] U = f := by
    have h₁ : (f ∣[k] U) ∣[k] D = f ∣[k] D := by
      rw [← SlashAction.slash_mul, h_u_le_d, SlashAction.slash_mul, ← ModularForm.SL_slash, hg L hL]
    calc f ∣[k] U = ((f ∣[k] U) ∣[k] D) ∣[k] D⁻¹ := by
          rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
      _ = f := by rw [h₁, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  let γ : SL(2, ℤ) := ⟨!![a, b; (M : ℤ), (p : ℤ) ^ 2], by
    rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  let γ' : SL(2, ℤ) := ⟨!![(p : ℤ) ^ 2, -b; -(M : ℤ), a], by
    rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  have hγ : γ ∈ Gamma0 M := Gamma0_mem.mpr (by simp [γ])
  have hγ' : γ' ∈ Gamma0 M := Gamma0_mem.mpr (by simp [γ'])
  set s : ℤ := b ^ 2 * M with hs
  let δ : SL(2, ℤ) :=
    ⟨!![1 + b * M * p, b * M * s; M * (p : ℤ) ^ 3, M * (p : ℤ) ^ 2 * s + 1 - b * M * p],
      by rw [Matrix.det_fin_two_of, hs]; ring⟩
  have hδ : δ ∈ Gamma0 M := Gamma0_mem.mpr (by simp [δ])
  let T : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom ((s : ℝ) / p)
  have hTm : (T : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (s : ℝ) / p; 0, 1] := rfl
  have hmul : (γ : GL (Fin 2) ℝ) * U * (γ' : GL (Fin 2) ℝ) * T = (δ : GL (Fin 2) ℝ) := by
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, SL2Z_coe_to_GL2R_matrix_entry, h_chi_mul, hTm]
    fin_cases i <;> fin_cases j <;> simp [γ, γ', δ, hs, ha] <;> field_simp <;> ring
  have sl_condition : ∀ A ∈ Gamma0 M, f ∣[k] (A : GL (Fin 2) ℝ) = f := fun A hA ↦ hf A hA
  have hT : f ∣[k] T = f := by
    have hY : f ∣[k] ((γ : GL (Fin 2) ℝ) * U * (γ' : GL (Fin 2) ℝ)) = f := by
      rw [SlashAction.slash_mul, SlashAction.slash_mul, sl_condition γ hγ, hU, sl_condition γ' hγ']
    calc f ∣[k] T = (f ∣[k] ((γ : GL (Fin 2) ℝ) * U * (γ' : GL (Fin 2) ℝ))) ∣[k] T := by rw [hY]
      _ = f := by rw [← SlashAction.slash_mul, hmul, sl_condition δ hδ]
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ prime_int_p.not_dvd_one (by
    rw [← hab]; exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
      (dvd_mul_of_dvd_left h _))
  have h_intro_36 : ¬ (p : ℤ) ∣ M := by exact_mod_cast h_mem_filter_snd
  refine ⟨s, fun h ↦ ?_, fun τ ↦ ?_⟩
  · rcases prime_int_p.dvd_or_dvd h with h | h
    · exact hpb (prime_int_p.dvd_of_dvd_pow h)
    · exact h_intro_36 h
  ·
    rw [← congr_fun hT τ]
    have aeval_scaling_homogeneous_norm_and_integral_dependence : T • τ = ((s : ℝ) / p) +ᵥ τ := by
      ext
      simp [T, σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
    simp_rw [ModularForm.slash_def, aeval_scaling_homogeneous_norm_and_integral_dependence]
    simp [T, σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

end valuation_height_bounds_4
