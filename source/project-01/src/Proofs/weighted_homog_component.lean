module
public import Proofs.weighted_homogeneous_reduction_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

private theorem finsupp_weight_eq_zero_iff {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h ratio_le_sum_cross => (h ratio_le_sum_cross).resolve_left ratio_le_sum_cross, fun h ratio_le_sum_cross => .inr (h ratio_le_sum_cross)⟩

private theorem weighted_homogeneous_component_zero {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v ratio_le_sum_cross => ?_
      simp only [(finsupp_weight_eq_zero_iff w s).mp hs v ratio_le_sum_cross, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, ratio_le_sum_cross, hwv⟩ := not_forall₂.mp (mt (finsupp_weight_eq_zero_iff w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero ratio_le_sum_cross (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp ratio_le_sum_cross)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem constant_coeff_preserves_ideal_membership (𝒞 : Cone) {y : 𝒞.η}
    {q : Polynomial (MvPolynomial 𝒞.θ ℤ)} (hy : 𝒞.wt y = 0)
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) :
    (q.map constantCoeff).eval₂ C (X (.inr y)) ∈ 𝒞.I := by
  have h := 𝒞.adjusted_value _ hq 0
  rw [weighted_homogeneous_component_zero, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [hy]

theorem constant_coefficient_vanishing_graded_kernel_cone_2 : constant_coefficient_vanishing_graded_kernel_cone_3 := by
  intro 𝒞 y q hy hq A _ z hz
  have h := hz _ (constant_coeff_preserves_ideal_membership 𝒞 hy hq)
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [Polynomial.aeval_def, ← h]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
