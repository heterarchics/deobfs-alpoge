module
public import Proofs.fourier_coefficient_vanishing

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem det_neg_eq_det_2x2_valuation_height_bounds_5_2 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem modular_group_s_squared_eq_id (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  have hS : ModularGroup.S * ModularGroup.S = -1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_mul_S_eq, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
  rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]

theorem weakly_holomorphic_modular_form.modular_function_even_in_x (hL : fourier_analytic_identities) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : weakly_holomorphic_modular_form F)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) : F (-X) τ = F X τ := by
  symm
  calc F X τ = F X (ModularGroup.S • (ModularGroup.S • τ)) := by rw [modular_group_s_squared_eq_id]
    _ = ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
          ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * ZMod.stdAddChar (matrix_trace_product_adjugate Y Z) * F Z τ := by
        simp only [hF.2, fourier_transform_on_matrices, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
        ring
    _ = F (-X) τ := (hL p).1 (fun Z => F Z τ) X

theorem negative_index_coefficient_relation.coefficients_even_and_determinant_support (hL : fourier_analytic_identities) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} (hF : weakly_holomorphic_modular_form F) (hP : negative_index_coefficient_relation F P) :
    (∀ m X, P (m, -X) = P (m, X)) ∧ ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det := by
  obtain ⟨A, c, hc, hPc⟩ := hP
  have hneg : ∀ X, F (-X) = F X := fun X => funext fun τ => hF.modular_function_even_in_x hL X τ
  have hc' : matrix_coefficient_vanishing_condition F A (fun m X => c m (-X)) := by
    intro X
    obtain ⟨h1, h2, h3⟩ := hc (-X)
    refine ⟨by simpa only [hneg] using h1, h2, fun m hm => h3 m ?_⟩
    rwa [det_neg_eq_det_2x2_valuation_height_bounds_5_2]
  have hcc := hc.coefficient_function_unique hc'
  refine ⟨fun m X => ?_, fun m X h_dvd_count => ?_⟩
  · have h := congrFun (congrFun hcc (-(m : ℤ))) X
    exact_mod_cast (hPc m (-X)).symm.trans (h.symm.trans (hPc m X))
  · have kernel_nonzero : c (-(m : ℤ)) X ≠ 0 := by
      rw [hPc]
      exact_mod_cast h_dvd_count
    by_contra h
    refine kernel_nonzero ((hc X).2.2 _ ?_)
    push_cast
    exact fun h' => h (neg_injective h')

private theorem odd_coefficients_cancel {R : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hR : R ∈ determinant_relation_submodule p) {m : ℕ} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hm : (m : ZMod p) = X.det) : R (m, X) + R (m, -X) = 0 := by
  let l : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.lapply (m, X) + Finsupp.lapply (m, -X)
  suffices h : determinant_relation_submodule p ≤ LinearMap.ker l from LinearMap.mem_ker.1 (h hR)
  refine Submodule.span_le.2 ?_
  rintro _ (⟨m', X', hm', rfl⟩ | ⟨m', X', rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.single_apply, Prod.mk.injEq]
    have h1 : ¬(m' = m ∧ X' = X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' hm
    have h2 : ¬(m' = m ∧ X' = -X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' (hm.trans (det_neg_eq_det_2x2_valuation_height_bounds_5_2 X).symm)
    simp [h1, h2]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg]
    ring

theorem decompose_even_coefficients_as_modular_form (hL : fourier_analytic_identities) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (heven : ∀ m X, P (m, -X) = P (m, X)) (jacobian_eq : ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det)
    (hP : P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p) :
    ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := Submodule.mem_sup.1 hP
  obtain ⟨F, hF, affine_theta_formula⟩ := mem_iff_realizable_period.1 hQ
  obtain ⟨hQe, one_minus_eps_commutes_with_ad⟩ := affine_theta_formula.coefficients_even_and_determinant_support hL hF.1
  have r_expression : ∀ m X, R (m, -X) = R (m, X) := fun m X => by
    have h := heven m X
    rw [Finsupp.add_apply, Finsupp.add_apply, hQe] at h
    exact add_left_cancel h
  have h_transform_set : ∀ m X, R (m, X) ≠ 0 → (m : ZMod p) = X.det := fun m X h => by
    by_cases hq : Q (m, X) = 0
    · exact jacobian_eq m X (by rwa [Finsupp.add_apply, hq, zero_add])
    · exact one_minus_eps_commutes_with_ad m X hq
  have r_nonneg : R = 0 := by
    refine Finsupp.ext fun ⟨m, X⟩ => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra h
    have h2 := odd_coefficients_cancel hR (h_transform_set m X h)
    rw [r_expression] at h2
    exact h (add_self_eq_zero.1 h2)
  subst r_nonneg
  exact ⟨F, hF, by rwa [add_zero]⟩

end valuation_height_bounds_4
