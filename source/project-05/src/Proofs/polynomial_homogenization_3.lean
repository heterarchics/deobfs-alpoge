module
public import Proofs.resultant_height_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

namespace homogenize_degree_bounds

variable {F : Type} [Field F]

theorem aeval_natDegree_le_totalDegree_homogenize_degree_bounds {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![(Polynomial.X : K[X]), 1] p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have total_coeff_degree := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at total_coeff_degree
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

theorem homogenize_expansion_homogenize_degree_bounds (g : (𝓞 F)[X]) :
    MvPolynomial.map (algebraMap (𝓞 F) F) (homogenize_polynomial_squarefree_value_density_3 g) =
      MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.C (algebraMap (𝓞 F) F (g.coeff i)) * MvPolynomial.X 0 ^ i *
          MvPolynomial.X 1 ^ (g.natDegree - i) := by
  simp [homogenize_polynomial_squarefree_value_density_3, map_sum, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]

theorem aeval_homogenize_eq_map (g : (𝓞 F)[X]) :
    MvPolynomial.aeval ![(Polynomial.X : F[X]), 1] (MvPolynomial.map (algebraMap (𝓞 F) F) (homogenize_polynomial_squarefree_value_density_3 g)) =
      g.map (algebraMap (𝓞 F) F) := by
  rw [homogenize_expansion_homogenize_degree_bounds]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (g.map (algebraMap (𝓞 F) F)),
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F)]
  simp [map_sum, Polynomial.coeff_map]

theorem homogenize_totalDegree_bound (g : (𝓞 F)[X]) :
    (MvPolynomial.map (algebraMap (𝓞 F) F) (homogenize_polynomial_squarefree_value_density_3 g)).totalDegree ≤ g.natDegree + 1 := by
  rw [homogenize_expansion_homogenize_degree_bounds]
  refine (MvPolynomial.IsHomogeneous.totalDegree_le (n := 1 + g.natDegree) ?_).trans (by omega)
  refine (MvPolynomial.isHomogeneous_X F 1).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_)
  have hi' : i ≤ g.natDegree := by have := Finset.mem_range.mp hi; omega
  have h := ((MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) i).mul
    (MvPolynomial.isHomogeneous_X_pow (R := F) (1 : Fin 2) (g.natDegree - i))).C_mul
      (algebraMap (𝓞 F) F (g.coeff i))
  rw [Nat.add_sub_cancel' hi'] at h
  simpa [mul_assoc] using h

end homogenize_degree_bounds

open homogenize_degree_bounds in
theorem main_2 : homogenize_degree_bounds := by
  intro F _ _ g hg hsep y ⟨z, hz⟩
  set Φ := MvPolynomial.map (algebraMap (𝓞 F) F) (homogenize_polynomial_squarefree_value_density_3 g) with hΦ
  set ψ := MvPolynomial.aeval (R := F) ![(Polynomial.X : F[X]), 1] with hψ
  have hf : ψ Φ = g.map (algebraMap (𝓞 F) F) := aeval_homogenize_eq_map g
  have h_eq_aeval : (g.map (algebraMap (𝓞 F) F)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F) g
  have rational_in_zmultiples_implies_zero : g.map (algebraMap (𝓞 F) F) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at h_eq_aeval; omega
  have phi_zero : Φ ≠ 0 := by intro h; rw [h, map_zero] at hf; exact rational_in_zmultiples_implies_zero hf.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hz; exact phi_zero hz
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at hz; exact phi_zero hz
  have h_zero_locus_prop : ψ y * ψ y * ψ z = g.map (algebraMap (𝓞 F) F) := by rw [← hf, hz, map_mul, map_mul]
  have hunit : IsUnit (ψ y) := hsep.squarefree (ψ y) ⟨ψ z, h_zero_locus_prop.symm⟩
  have hdy : (ψ y).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hn : g.natDegree ≤ z.totalDegree := by
    calc g.natDegree = (ψ y * ψ y * ψ z).natDegree := by rw [h_zero_locus_prop, h_eq_aeval]
      _ ≤ (ψ y * ψ y).natDegree + (ψ z).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (ψ y).natDegree + (ψ y).natDegree + (ψ z).natDegree := by
          gcongr; exact Polynomial.natDegree_mul_le
      _ ≤ z.totalDegree := by rw [hdy]; simpa using aeval_natDegree_le_totalDegree_homogenize_degree_bounds z
  have h_sum_bound_8 : y.totalDegree + y.totalDegree + z.totalDegree ≤ g.natDegree + 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hy0 hy0,
      ← MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hy0 hy0) norm_nonneg_z, ← hz]
    exact homogenize_totalDegree_bound g
  have h_bound_72 : y.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h_bound_72
  rw [h_bound_72] at hy0 ⊢
  exact (isUnit_iff_ne_zero.mpr fun h => hy0 (by rw [h, map_zero])).map MvPolynomial.C

end bounded_height_framework.squarefree_value_density_3
