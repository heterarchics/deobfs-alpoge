import Proofs.dual_lattice_height_bounds
import Proofs.number_field_height_extension

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open NumberField Module Height

namespace dual_log_height_scaling

theorem logHeight_proportional_eq {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] (j : K →+* ℂ)
    {u v : ι → K} (hu : u ≠ 0) {l : ℂ} (h : ∀ a, j (u a) = l * j (v a)) : logHeight u = logHeight v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hva : v a ≠ 0 := by
    intro h0
    apply ha
    apply j.injective
    rw [h a, h0]
    simp
  have h_val_lt_one_2 : j (v a) ≠ 0 := (map_ne_zero j).mpr hva
  have hc : u a / v a ≠ 0 := div_ne_zero ha hva
  have hu' : u = (u a / v a) • v := by
    funext b
    apply j.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, h]
    field_simp
  rw [hu', logHeight_smul_eq_logHeight v hc]

theorem logHeight_field_extension_scaling {ι L F : Type} [Finite ι] [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] (x : ι → L) : logHeight (algebraMap L F ∘ x) / finrank ℚ F = logHeight x / finrank ℚ L := by
  have hL : (0 : ℝ) < finrank L F := Nat.cast_pos.2 finrank_pos
  rw [bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.logHeight_extension_linear, ← Module.finrank_mul_finrank ℚ L F, Nat.cast_mul,
    mul_comm (finrank ℚ L : ℝ), mul_div_mul_left _ _ hL.ne']

end dual_log_height_scaling

open dual_log_height_scaling in
theorem dual_height_instance : dual_log_height_scaling := by
  intro g R W L _ _ i y kernel_nonzero ⟨κ, hκ⟩ L' _ _ i' y' ⟨κ', hκ'⟩
  let f : L →ₐ[ℚ] ℂ := i.toRatAlgHom
  let f' : L' →ₐ[ℚ] ℂ := i'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange := LinearEquiv.finiteDimensional f.equivFieldRange.toLinearEquiv
  haveI : FiniteDimensional ℚ f'.fieldRange := LinearEquiv.finiteDimensional f'.equivFieldRange.toLinearEquiv
  let F : IntermediateField ℚ ℂ := f.fieldRange ⊔ f'.fieldRange
  haveI : NumberField F := ⟨⟩
  let ρ : L →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_left).comp f.equivFieldRange.toAlgHom
  let ρ' : L' →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_right).comp f'.equivFieldRange.toAlgHom
  letI : Algebra L F := ρ.toRingHom.toAlgebra
  letI : Algebra L' F := ρ'.toRingHom.toAlgebra
  have hρ : ∀ x, (algebraMap L F x : ℂ) = i x := fun x => rfl
  have h_one_le_rho : ∀ x, (algebraMap L' F x : ℂ) = i' x := fun x => rfl
  have h_nonneg_expression : κ ≠ 0 := by
    rintro rfl
    exact kernel_nonzero (by simpa using hκ)
  have hy : algebraMap L' F ∘ y' ≠ 0 := by
    intro h0
    apply kernel_nonzero
    rw [hκ']
    funext c
    have := congrArg (fun v : _ → F => (v c : ℂ)) h0
    simp only [Function.comp_apply, Pi.zero_apply, h_one_le_rho] at this
    simp [this]
  have key : ∀ c, ((algebraMap L' F ∘ y') c : ℂ) = κ / κ' * ((algebraMap L F ∘ y) c : ℂ) := by
    intro c
    have e := congrFun (hκ.symm.trans hκ') c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e
    have kappa_ne_zero : κ' ≠ 0 := by
      rintro rfl
      exact kernel_nonzero (by simpa using hκ')
    simp only [Function.comp_apply, hρ, h_one_le_rho]
    rw [div_mul_eq_mul_div, eq_div_iff kappa_ne_zero]
    linear_combination -e
  have eq := logHeight_proportional_eq F.val.toRingHom (v := algebraMap L F ∘ y) (l := κ / κ') hy key
  refine le_of_eq ?_
  rw [mul_div_assoc, mul_div_assoc, ← logHeight_field_extension_scaling (F := F) y', ← logHeight_field_extension_scaling (F := F) y, eq]

end bounded_height_framework_2.gaussian_theta_transformations.Dual
