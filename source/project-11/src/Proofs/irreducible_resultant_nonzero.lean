import Proofs.homogeneous_height_lift

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

theorem resultant_with_derivative_nonzero [CharZero F] {G : (analytic_growth_bounds F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : project_x G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (analytic_growth_bounds L)
  set φ : analytic_growth_bounds F →+* analytic_growth_bounds L := MvPolynomial.map (algebraMap F L)
  have h_phi : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : analytic_growth_bounds F →+* K := (algebraMap (analytic_growth_bounds L) K).comp φ
  have h_psi_injective_2 : Function.Injective ψ := (IsFractionRing.injective (analytic_growth_bounds L) K).comp h_phi
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (h_psi_injective_2.comp (MvPolynomial.C_injective _ _))
  have is_unit_preserved_under_ring_map : G.map ψ = (lift L G).map (algebraMap (analytic_growth_bounds L) K) := by
    rw [lift, Polynomial.map_map]
  have h_irreducible_3 : Irreducible (G.map ψ) := by
    rw [is_unit_preserved_under_ring_map]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible h_irreducible_3
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective h_psi_injective_2 G,
      ← Polynomial.natDegree_map_eq_of_injective h_psi_injective_2 (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have total_coeff_degree : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
      (derivative G) le_rfl le_rfl
    (Or.inl total_coeff_degree)
  have main_conjunction_third_group_holds : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (analytic_growth_bounds F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (analytic_growth_bounds F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (analytic_growth_bounds F)) main_conjunction_third_group_holds
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (analytic_growth_bounds F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
