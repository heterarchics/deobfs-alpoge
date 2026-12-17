module
public import Proofs.graded_nullstellensatz

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open MvPolynomial Matrix

variable {c B : Type} [CommRing B]

private def homogeneous_component_of_int (m : ℤ) : MvPolynomial c B →ₗ[B] MvPolynomial c B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem coeff_homogeneous_component_of_int (m : ℤ) (p : MvPolynomial c B) (e : c →₀ ℕ) :
    (homogeneous_component_of_int m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [homogeneous_component_of_int, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [homogeneous_component_of_int, hm]

private theorem integer_homogeneous_component_mul_homogeneous {f : MvPolynomial c B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial c B) :
    homogeneous_component_of_int (n + m) (f * q) = f * homogeneous_component_of_int m q := by
  classical
  ext e
  rw [coeff_homogeneous_component_of_int, coeff_mul, coeff_mul]
  simp only [coeff_homogeneous_component_of_int]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

private theorem weighted_component_eq_homogeneous_component {κ : Type} (t : κ → ℤ) (d : ℤ)
    (v : κ → MvPolynomial c B) (l : κ) :
    shifted_homogeneous_components t d v l = homogeneous_component_of_int (d - t l) (v l) := by
  by_cases h : t l ≤ d <;> simp [shifted_homogeneous_components, homogeneous_component_of_int, h]

private theorem matrix_vec_mul_weighted_component {μ κ : Type} [Fintype κ] {ta : μ → ℤ} {tb : κ → ℤ}
    {D : Matrix μ κ (MvPolynomial c B)} (hD : matrix_is_weight_homogeneous ta tb D) (d : ℤ)
    (v : κ → MvPolynomial c B) :
    D *ᵥ shifted_homogeneous_components tb d v = fun k => homogeneous_component_of_int (d - ta k) ((D *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, map_sum, weighted_component_eq_homogeneous_component]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, integer_homogeneous_component_mul_homogeneous hh]

theorem graded_kernel_stability_main : graded_kernel_stability := by
  intro c B μ κ _ _ ta tb D hD v ratio_le_sum_cross d
  rw [matrix_vec_mul_weighted_component hD, ratio_le_sum_cross]
  funext k
  simp

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
