module
public import Proofs.theta_function_bidegree_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private theorem aeval_homogeneous_scaling_gaussian_theta_transformations_6 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem aeval_decomposition_via_X_ratio {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F)
    (P : MvPolynomial (shift_pair g M) L) :
    ((aeval (ratio_of_polynomial_generators hM ρ) P : intermediate_field_from_ratio hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (zero_index_pair_gaussian_theta_transformations hM))) P := by
  change (intermediate_field_from_ratio hM ρ).val (aeval (ratio_of_polynomial_generators hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem homogeneous_rho_factorization {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F)
    (h0 : ρ (X (zero_index_pair_gaussian_theta_transformations hM)) ≠ 0) {P : MvPolynomial (shift_pair g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (zero_index_pair_gaussian_theta_transformations hM)) ^ e *
      ((aeval (ratio_of_polynomial_generators hM ρ) P : intermediate_field_from_ratio hM ρ) : F) := by
  rw [aeval_decomposition_via_X_ratio, ← aeval_homogeneous_scaling_gaussian_theta_transformations_6 hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem adjoin_range_derived_map_eq_top {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (ratio_of_polynomial_generators hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (intermediate_field_from_ratio hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem is_gaussian_theta_transformations : module_realization_reduction := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB h_rho_eval_nonzero rho_le_iterate hyb h0 hx
  classical
  have submatrix_from_rows := homogeneous_rho_factorization hM ρ h0 hA
  have hBe := homogeneous_rho_factorization hM ρ h0 hB
  have ha : (aeval (ratio_of_polynomial_generators hM ρ) A : intermediate_field_from_ratio hM ρ) ≠ 0 := by
    intro h
    apply h_rho_eval_nonzero
    rw [submatrix_from_rows, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (ratio_of_polynomial_generators hM ρ) B : intermediate_field_from_ratio hM ρ) ≠ 0 := by
    intro h
    apply rho_le_iterate
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (ratio_of_polynomial_generators hM ρ) : Finset (intermediate_field_from_ratio hM ρ)) :
        Set (intermediate_field_from_ratio hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact adjoin_range_derived_map_eq_top hM ρ
  obtain ⟨m, hypothesis_name, hcoeff⟩ := hTop L (intermediate_field_from_ratio hM ρ) g _ hS x
    (aeval (ratio_of_polynomial_generators hM ρ) B /
      (aeval (ratio_of_polynomial_generators hM ρ) A * algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, hypothesis_name, ?_⟩
  have hcoe : ((algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2) : intermediate_field_from_ratio hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, submatrix_from_rows, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end bounded_height_framework.gaussian_theta_transformations
