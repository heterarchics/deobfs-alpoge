import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

theorem main_result_valuation_matrix_supremum_identity : theorem_type_2_valuation_matrix_supremum := by
  intro E P _ _ v r a ⟨Q₁, hQ₁⟩
  have : Nonempty (Fin r → P) := ⟨Q₁⟩
  let f : (Fin r → P) → ℝ := fun Q => v (Matrix.of fun i j => a i (Q j)).det
  obtain ⟨Q₀, prod_monic⟩ := Finite.exists_max f
  let M : Matrix (Fin r) (Fin r) E := Matrix.of fun i j => a i (Q₀ j)
  have hpos : 0 < v M.det := lt_of_lt_of_le (v.pos hQ₁) (prod_monic Q₁)
  have det_bound_divisibility : M.det ≠ 0 := v.pos_iff.mp hpos
  have hsup : (⨆ Q : Fin r → P, f Q) = v M.det :=
    le_antisymm (ciSup_le prod_monic) (le_ciSup (Set.finite_range f).bddAbove Q₀)
  refine ⟨M⁻¹, ?_, ?_⟩
  · change v M⁻¹.det * (⨆ Q : Fin r → P, f Q) = 1
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, hsup]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i y
    have key : ∑ j, M⁻¹ i j * a j y = (M⁻¹.mulVec fun j => a j y) i := rfl
    have hcol : M.updateCol i (fun j => a j y) =
        Matrix.of fun j k => a j (Function.update Q₀ i y k) := by
      ext j k
      by_cases h : k = i
      · subst h; simp
      · simp [h, M]
    rw [key, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
      Pi.smul_apply, Matrix.cramer_apply, hcol, smul_eq_mul, map_mul, Ring.inverse_eq_inv',
      map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact prod_monic (Function.update Q₀ i y)

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
