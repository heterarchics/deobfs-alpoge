module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace bivariate_poly_equivalence.bivariate_poly_equivalence_2

open MvPolynomial
open scoped Polynomial

def eval_to_polynomial_biv : lie_adjoint_and_bilinear_forms →ₐ[ℚ] ℚ[X][X] := aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def eval_from_polynomial_biv : ℚ[X][X] →ₐ[ℚ] lie_adjoint_and_bilinear_forms :=
  ((Polynomial.aeval (X 1 : lie_adjoint_and_bilinear_forms)).restrictScalars ℚ).comp
    (Polynomial.mapAlgHom (Polynomial.aeval (X 0 : lie_adjoint_and_bilinear_forms)))

theorem eval_const_polynomial_bivariate_poly_equivalence (d : ℚ[X]) : eval_from_polynomial_biv (Polynomial.C d) = Polynomial.aeval (X 0 : lie_adjoint_and_bilinear_forms) d := by
  simp [eval_from_polynomial_biv]

theorem eval_left_inverse (f : lie_adjoint_and_bilinear_forms) : eval_from_polynomial_biv (eval_to_polynomial_biv f) = f := by
  have h : eval_from_polynomial_biv.comp eval_to_polynomial_biv = AlgHom.id ℚ lie_adjoint_and_bilinear_forms := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [eval_to_polynomial_biv, eval_from_polynomial_biv]
  exact DFunLike.congr_fun h f

theorem eval_right_inverse (f : ℚ[X][X]) : eval_to_polynomial_biv (eval_from_polynomial_biv f) = f := by
  have h : eval_to_polynomial_biv.comp eval_from_polynomial_biv = AlgHom.id ℚ ℚ[X][X] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [eval_to_polynomial_biv, eval_from_polynomial_biv]
    · simp [eval_to_polynomial_biv, eval_from_polynomial_biv]
  exact DFunLike.congr_fun h f

def alg_equiv_polynomial_biv : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] ℚ[X][X] :=
  AlgEquiv.ofAlgHom eval_to_polynomial_biv eval_from_polynomial_biv (AlgHom.ext eval_right_inverse)
    (AlgHom.ext eval_left_inverse)

theorem bezout_in_polynomial_biv {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : ℚ[X][X]) (d : ℚ[X]), d ≠ 0 ∧ a * G + b * H = Polynomial.C d := by
  by_cases h0 : G.natDegree = 0
  · refine ⟨1, 0, G.coeff 0, ?_, ?_⟩
    · intro h
      apply hG.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
  · have hprim := hG.isPrimitive h0
    have hirr : Irreducible (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) :=
      hprim.irreducible_iff_irreducible_map_fraction_map.1 hG
    have hnd : ¬ G.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣
        H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) := fun h =>
      hGH ((hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℚ[X])).2 h)
    obtain ⟨u, v, huv⟩ := hirr.coprime_iff_not_dvd.2 hnd
    obtain ⟨b₁, hb₁, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) u
    obtain ⟨b₂, hb₂, boolean_component_weight⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) v
    refine ⟨Polynomial.C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u,
      Polynomial.C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) v, b₁ * b₂,
      mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
    apply Polynomial.map_injective (algebraMap ℚ[X] (FractionRing ℚ[X]))
      (IsFractionRing.injective _ _)
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu boolean_component_weight
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, boolean_component_weight, map_mul]
    linear_combination (Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₁) *
      Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₂)) * huv

theorem bezout_in_at_zero {G H : lie_adjoint_and_bilinear_forms} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : lie_adjoint_and_bilinear_forms) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 0 : lie_adjoint_and_bilinear_forms) r := by
  have hG' : Irreducible (alg_equiv_polynomial_biv G) := hG.map alg_equiv_polynomial_biv
  have h_iterate_le_3 : ¬ alg_equiv_polynomial_biv G ∣ alg_equiv_polynomial_biv H := fun h => hGH (by
    simpa using map_dvd alg_equiv_polynomial_biv.symm h)
  obtain ⟨a, b, d, hd, h⟩ := bezout_in_polynomial_biv hG' h_iterate_le_3
  refine ⟨alg_equiv_polynomial_biv.symm a, alg_equiv_polynomial_biv.symm b, d, hd, ?_⟩
  have h2 := congrArg alg_equiv_polynomial_biv.symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h2
  rw [h2]
  exact eval_const_polynomial_bivariate_poly_equivalence d

theorem bezout_in_at_one {G H : lie_adjoint_and_bilinear_forms} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : lie_adjoint_and_bilinear_forms) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 1 : lie_adjoint_and_bilinear_forms) r := by
  obtain ⟨a, b, r, hr, h⟩ := bezout_in_at_zero (G := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) G)
    (H := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) H)
    (hG.map (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)))
    (fun hd => hGH (by
      have hd' := map_dvd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm hd
      rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd'))
  refine ⟨(renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm a,
    (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm b, r, hr, ?_⟩
  have h2 := congrArg (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    ← Polynomial.aeval_algHom_apply] at h2
  rw [h2]
  simp [renameEquiv_symm]

theorem irreducible_divides_if_vanishes {G U : lie_adjoint_and_bilinear_forms} {p q : ℚ[X]} (hG : Irreducible G)
    (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) (continuous_on : aeval ![p, q] G = 0)
    (hU : aeval ![p, q] U = 0) : G ∣ U := by
  by_contra hGU
  have key : ∀ {r : ℚ[X]} {i : Fin 2}, r ≠ 0 →
      (∃ a b : lie_adjoint_and_bilinear_forms, a * G + b * U = Polynomial.aeval (X i) r) → (![p, q] i).natDegree = 0 := by
    rintro r i hr ⟨a, b, h⟩
    have h2 := congrArg (aeval ![p, q]) h
    rw [map_add, map_mul, map_mul, continuous_on, hU, mul_zero, mul_zero, add_zero,
      ← Polynomial.aeval_algHom_apply, aeval_X, ← Polynomial.comp_eq_aeval] at h2
    rcases Polynomial.comp_eq_zero_iff.1 h2.symm with h3 | ⟨-, h3⟩
    · exact absurd h3 hr
    · rw [h3, Polynomial.natDegree_C]
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := bezout_in_at_zero hG hGU
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := bezout_in_at_one hG hGU
  have hp : p.natDegree = 0 := by simpa using key hr₀ ⟨a₀, b₀, h₀⟩
  have hq : q.natDegree = 0 := by simpa using key hr₁ ⟨a₁, b₁, h₁⟩
  omega

theorem common_zeros_finite {G B : lie_adjoint_and_bilinear_forms} (hG : Irreducible G) (h_extra_8 : ¬ G ∣ B) :
    {z : ℤ × ℤ | val G z = 0 ∧ val B z = 0}.Finite := by
  have bounded_integral_power_and_root : ∀ {a b : lie_adjoint_and_bilinear_forms} {r : ℚ[X]} {i : Fin 2}, a * G + b * B = Polynomial.aeval (X i) r →
      ∀ z : ℤ × ℤ, val G z = 0 → val B z = 0 → r.eval (![(z.1 : ℚ), (z.2 : ℚ)] i) = 0 := by
    intro a b r i h z h_last_component h_fiber_eq
    have h2 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) h
    have term_wzxwjk : aeval ![(z.1 : ℚ), (z.2 : ℚ)] G = 0 := h_last_component
    have etale_lifting_3 : aeval ![(z.1 : ℚ), (z.2 : ℚ)] B = 0 := h_fiber_eq
    rw [map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, aeval_X,
      term_wzxwjk, etale_lifting_3, mul_zero, mul_zero, add_zero] at h2
    rw [← Polynomial.coe_aeval_eq_eval]
    exact h2.symm
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := bezout_in_at_zero hG h_extra_8
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := bezout_in_at_one hG h_extra_8
  refine (((Polynomial.finite_setOfPred_isRoot hr₀).preimage
    (Int.cast_injective (α := ℚ)).injOn).prod
    ((Polynomial.finite_setOfPred_isRoot hr₁).preimage
      (Int.cast_injective (α := ℚ)).injOn)).subset ?_
  rintro z ⟨h_last_component, h_fiber_eq⟩
  exact ⟨by simpa using bounded_integral_power_and_root h₀ z h_last_component h_fiber_eq, by simpa using bounded_integral_power_and_root h₁ z h_last_component h_fiber_eq⟩

end bivariate_poly_equivalence.bivariate_poly_equivalence_2

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
