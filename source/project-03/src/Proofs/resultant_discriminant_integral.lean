module
public import Proofs.rational_minimal_polynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace height_bounds_and_integral_closure

theorem power_basis_gen_product_roots {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [IsAlgClosed E] [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) (h : E → E) :
    ∏ σ : L →ₐ[F] E, h (σ pb.gen) = (((minpoly F pb.gen).aroots E).map h).prod := by
  classical
  have roots_nodup : ((minpoly F pb.gen).aroots E).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  have H_product_rule : (((minpoly F pb.gen).aroots E).map h).prod = ∏ y ∈ ((minpoly F pb.gen).aroots E).toFinset, h y := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, roots_nodup.dedup]
  rw [H_product_rule, Finset.prod_subtype ((minpoly F pb.gen).aroots E).toFinset (p := fun y => y ∈ (minpoly F pb.gen).aroots E)
      (fun y => Multiset.mem_toFinset) h]
  exact Fintype.prod_equiv pb.liftEquiv' _ _ fun σ => rfl

theorem norm_derivative_resultant {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    Algebra.norm F (Polynomial.aeval pb.gen (minpoly F pb.gen).derivative) =
      (minpoly F pb.gen).resultant (minpoly F pb.gen).derivative pb.dim (pb.dim - 1) := by
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  have h_nat_degree_bound_3 := (minpoly.monic pb.isIntegral_gen).map (algebraMap F E)
  have total_coeff_degree : ((minpoly F pb.gen).map (algebraMap F E)).natDegree = pb.dim := by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map, pb.natDegree_minpoly]
  have h_deriv_degree_le : ((minpoly F pb.gen).map (algebraMap F E)).derivative.natDegree ≤ pb.dim - 1 := by
    rw [← total_coeff_degree]; exact Polynomial.natDegree_derivative_le _
  rw [Algebra.norm_eq_prod_embeddings F E, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← total_coeff_degree,
    Polynomial.resultant_eq_prod_eval _ _ _ (total_coeff_degree ▸ h_deriv_degree_le) (IsAlgClosed.splits _), h_nat_degree_bound_3.leadingCoeff, one_pow,
    one_mul, ← power_basis_gen_product_roots pb]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Polynomial.aeval_algHom_apply, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]

end height_bounds_and_integral_closure

open height_bounds_and_integral_closure

variable {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace auxiliary_polynomial_system_height_bound_transcendence
variable (M : auxiliary_polynomial_system_height_bound_transcendence g w)

attribute [local instance] alg_gen_w alg_fraction_ring_gen_w

def abbrev_polynomial_in_X : MvPolynomial (Fin M.dim) ℤ :=
  M.minimal.resultant (Polynomial.derivative M.minimal) M.minimal.natDegree (M.minimal.natDegree - 1)

theorem minimal_polynomial_map_fraction_ring : minpoly (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.power_basis.gen =
    M.minimal.map ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))).comp
      (map (algebraMap ℤ ℚ))) := by
  rw [power_basis_gen_eq_resultant_integral_basis, minpoly.isIntegrallyClosed_eq_field_fractions' _ M.is_integral_element_resultant_integral_basis, minpoly_eq_rational_minimal,
    minimal_polynomial_rational, Polynomial.map_map]

theorem discriminant_via_resultant : Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.power_basis.basis =
    (-1) ^ (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
      (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2) *
      algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
        (map (algebraMap ℤ ℚ) M.abbrev_polynomial_in_X) := by
  rw [Algebra.discr_powerBasis_eq_norm, norm_derivative_resultant, minimal_polynomial_map_fraction_ring,
    Polynomial.derivative_map, Polynomial.resultant_map_map, power_basis_dim_eq_minimal_degree]
  rfl

theorem mordell_discriminant_nonzero : M.abbrev_polynomial_in_X ≠ 0 := by
  intro h
  have h1 := Algebra.discr_not_zero_of_basis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.power_basis.basis
  rw [discriminant_via_resultant, h, map_zero, map_zero, mul_zero] at h1
  exact h1 rfl

theorem integral_element_times_resultant_in_order {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    map (algebraMap ℤ ℚ) M.abbrev_polynomial_in_X • x ∈ M.order := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (R := MvPolynomial (Fin M.dim) ℚ) (B := M.power_basis) (by rw [power_basis_gen_eq_resultant_integral_basis]; exact M.is_integral_element_resultant_integral_basis) hx
  rw [power_basis_gen_eq_resultant_integral_basis] at h
  set e := Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
    (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2
  have key : map (algebraMap ℤ ℚ) M.abbrev_polynomial_in_X • x = ((-1) ^ e : MvPolynomial (Fin M.dim) ℚ) •
      (Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.power_basis.basis • x) := by
    rw [discriminant_via_resultant]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ)
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w), map_mul, map_pow, map_neg, map_one]
    have h2 : ((-1 : gen w) ^ e) * ((-1) ^ e) = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  rw [key]
  exact Subalgebra.smul_mem _ h _

end auxiliary_polynomial_system_height_bound_transcendence
end bounded_height_framework.bounded_integral_presentation
