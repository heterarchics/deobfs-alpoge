module
public import Proofs.cusp_form_integral_decay
public import Proofs.slash_operator_invariance
public import Proofs.modular_form_slash_equiv
public import Proofs.slash_action_qparam_expansion
public import Proofs.sl2z_modular_bound
public import Proofs.cusp_form_vanishing

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem slash_invariance_implies_coefficient_divisibility_placeholder : slash_invariance_implies_coefficient_divisibility := by
  intro h_symplectic_invariance M p f a e hp hf ha₁ hpe
  by_contra h_mem_filter_snd
  have hp₀ : p ≠ 0 := hp.ne_zero
  have hfM : ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := fun γ hγ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [strictPeriods_Gamma0]
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have exp_nilpotent_intertiner : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) :=
    fun τ ↦ by
      convert ModularForm.hasSum_qExpansion (f := f) one_pos hΓ τ using 3 with n
      exact (hf n).symm
  let D : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of, hp₀])
  let A : ℕ → GL (Fin 2) ℝ := fun j ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, (j : ℝ); 0, (p : ℝ)] (by simp [Matrix.det_fin_two_of, hp₀])
  have hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl
  have hA : ∀ j, (A j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := fun _ ↦ rfl
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr h_mem_filter_snd
  have h_bezout : (p : ℤ) * Nat.gcdA p M + M * Nat.gcdB p M = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  let β : SL(2, ℤ) := ⟨!![1, Nat.gcdB p M; -(M : ℤ), p * Nat.gcdA p M], by
    rw [Matrix.det_fin_two_of]; linear_combination h_bezout⟩
  have hβ₀ : β 0 0 = 1 := rfl
  have hβ₁ : β 1 0 = -M := rfl
  have h_integral_point : (p : ℤ) ∣ β 1 1 := ⟨Nat.gcdA p M, rfl⟩
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] D with g_def
  have hg : ∀ γ ∈ Gamma0 (p * M), g ∣[(2 : ℤ)] γ = g := slash_operator_diagonal_compatibility hD hfM
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = (e : ℂ) • (f : ℍ → ℂ) := by
    have log_height_bound : ∀ j : ℕ, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = (f : ℍ → ℂ) ∣[(2 : ℤ)] A j :=
      fun j ↦ modular_form_slash_equivalence β j hD (hA j) hβ₀ hβ₁ h_integral_point hfM
    simp_rw [log_height_bound]
    funext τ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (qparam_expansion_mod_p hp₀ exp_nilpotent_intertiner A hA τ).unique ?_
    simpa [hpe, mul_assoc] using (exp_nilpotent_intertiner τ).mul_left (e : ℂ)
  have h_vec_mul_zero_2 : ∀ γ ∈ Gamma0 M, g ∣[(2 : ℤ)] γ = g := fun γ hγ ↦ by
    have h := h_symplectic_invariance M p g β hp hβ₀ hβ₁ h_integral_point hg γ hγ
    rw [hsum, SlashAction.add_slash, ModularForm.SL_smul_slash, hfM γ hγ] at h
    exact add_right_cancel h
  obtain ⟨s, hs, hvadd⟩ := atkin_gross_sturmian_bound hp h_mem_filter_snd hD hfM h_vec_mul_zero_2
  have h₁ := cusp_form_coeff_one_vanishes hp f s hs hvadd
  rw [hf 1] at h₁
  exact ha₁ (by exact_mod_cast h₁)

end valuation_height_bounds_4
