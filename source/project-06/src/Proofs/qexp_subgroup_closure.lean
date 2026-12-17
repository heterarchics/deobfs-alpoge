module
public import Proofs.qexp_modular_ideal

@[expose] public section
namespace valuation_height_bounds_3

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

theorem mul_mem_l_th_power_set {l : ℕ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ scalar_mul_add_subgroup S l) :
    x * y ∈ scalar_mul_add_subgroup S l := by
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨x * c, S.mul_mem hx hc, by ring⟩

theorem all_coeffs_qexp_in_subgroup.add (hP : all_coeffs_qexp_in_subgroup N I P) (hQ : all_coeffs_qexp_in_subgroup N I Q) :
    all_coeffs_qexp_in_subgroup N I fun τ => P τ + Q τ := by
  intro m
  have key : ∀ τ, (P τ + Q τ).coeff m = (P τ).coeff m + (Q τ).coeff m := fun τ => by simp
  simpa only [key] using (hP m).add (hQ m)

theorem all_coeffs_qexp_in_subgroup.sub_2 (hP : all_coeffs_qexp_in_subgroup N I P) (hQ : all_coeffs_qexp_in_subgroup N I Q) :
    all_coeffs_qexp_in_subgroup N I fun τ => P τ - Q τ := by
  intro m
  simpa only [MvPolynomial.coeff_sub] using (hP m).sub_2 (hQ m)

theorem all_coeffs_qexp_in_subgroup.eval_finset_sum_valuation_height_bounds_5 {ι : Type*} (s : Finset ι) {P : ι → ℍ → MvPolynomial σ ℂ}
    (h : ∀ i ∈ s, all_coeffs_qexp_in_subgroup N I (P i)) : all_coeffs_qexp_in_subgroup N I fun τ => ∑ i ∈ s, P i τ := by
  intro m
  simpa only [MvPolynomial.coeff_sum] using growth_with_coefficients_in_subgroup.eval_finset_sum_valuation_height_bounds_5 s fun i hi => h i hi m

theorem variable_polynomial_has_qexp_in_subgroup (i : σ) : all_coeffs_qexp_in_subgroup N S.toAddSubgroup fun _ => MvPolynomial.X i := by
  intro m
  classical
  simp only [MvPolynomial.coeff_X]
  split_ifs
  · exact growth_with_coefficients_in_subgroup.const S.one_mem
  · exact growth_with_coefficients_in_subgroup.const S.zero_mem

theorem constant_polynomial_preserves_qexp_subgroup {f : ℍ → ℂ} (hf : growth_with_coefficients_in_subgroup N I f) :
    all_coeffs_qexp_in_subgroup N I fun τ => (MvPolynomial.C (f τ) : MvPolynomial σ ℂ) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact growth_with_coefficients_in_subgroup.const I.zero_mem

theorem all_coeffs_qexp_in_subgroup.scalar_mul_valuation_height_bounds_5_2 (l : ℕ) (hP : all_coeffs_qexp_in_subgroup N S.toAddSubgroup P) :
    all_coeffs_qexp_in_subgroup N (scalar_mul_add_subgroup S l) fun τ => (l : MvPolynomial σ ℂ) * P τ := by
  intro m
  obtain ⟨A, β, hβ, h_half_dim, hsum⟩ := hP m
  have key : ∀ τ, ((l : MvPolynomial σ ℂ) * P τ).coeff m = l * (P τ).coeff m := fun τ => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℂ)) l, MvPolynomial.coeff_C_mul]
  refine ⟨A, fun n => l * β n, fun n => ⟨β n, hβ n, rfl⟩, ?_, fun τ => ?_⟩
  · simp only [key]
    exact mdifferentiable_const.mul h_half_dim
  · simp only [key]
    convert (hsum τ).mul_left (l : ℂ) using 1
    · ext n; ring
    · ring

theorem all_coeffs_qexp_in_subgroup.rename {σ' : Type*} {e : σ → σ'} (he : Function.Injective e)
    (hP : all_coeffs_qexp_in_subgroup N I P) :
    all_coeffs_qexp_in_subgroup N I fun τ => MvPolynomial.rename e (P τ) := by
  intro m
  by_cases hm : ∃ u, Finsupp.mapDomain e u = m
  · obtain ⟨u, rfl⟩ := hm
    simpa only [MvPolynomial.coeff_rename_mapDomain e he] using hP u
  · push Not at hm
    have h0 : ∀ τ, (MvPolynomial.rename e (P τ)).coeff m = 0 := fun τ =>
      MvPolynomial.coeff_rename_eq_zero e (P τ) m fun u hu => absurd hu (hm u)
    simp only [h0]
    exact growth_with_coefficients_in_subgroup.const I.zero_mem

end valuation_height_bounds_3
