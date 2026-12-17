module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
open MvPolynomial

private lemma optionEquiv_eval2_compat_bounded_complexity_framework_3 {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) κ) :
    (optionEquivLeft κ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  have h : (Polynomial.eval₂RingHom (aeval z).toRingHom x).comp (optionEquivLeft κ ι).toRingEquiv.toRingHom =
      (aeval (fun o : Option ι => o.elim x z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [optionEquivLeft_C]
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h P

private lemma aeval_is_integral_elem_of_adjoin {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (hx : IsIntegral (Algebra.adjoin κ (Set.range z)) x) :
    (aeval (R := κ) z).toRingHom.IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let S := Algebra.adjoin κ (Set.range z)
  have hmem : ∀ a : MvPolynomial ι κ, aeval z a ∈ S := by
    intro a
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z]
    exact ⟨a, rfl⟩
  let ψ : MvPolynomial ι κ →+* S := (aeval z).toRingHom.codRestrict S.toSubsemiring hmem
  have hψ : Function.Surjective ψ := by
    rintro ⟨s, hs⟩
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z] at hs
    obtain ⟨a, rfl⟩ := hs
    exact ⟨a, rfl⟩
  have hlift : p ∈ Polynomial.lifts ψ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact hψ _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hp
  refine ⟨q, hqm, ?_⟩
  have hcomp : (algebraMap S K).comp ψ = (aeval z).toRingHom := by
    ext a <;> rfl
  rw [← hcomp, ← Polynomial.eval₂_map, hq]
  exact hpx

theorem monic_polynomial_from_mvp_instance : monic_polynomial_from_mvp := by
  intro κ K ι _ _ _ _ z x g P hz hx hP total_coeff_degree hPx
  classical
  let A := MvPolynomial ι κ
  let _ : Algebra A K := (aeval z).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := hz
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hxA : IsIntegral A x := aeval_is_integral_elem_of_adjoin z x hx
  have hQ : Polynomial.aeval x (optionEquivLeft κ ι P) = 0 := by
    rw [Polynomial.aeval_def]
    exact (optionEquiv_eval2_compat_bounded_complexity_framework_3 z x P).trans hPx
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hxA hQ
  set m := minpoly A x
  let M := (optionEquivLeft κ ι).symm m
  have m_le_threshold : optionEquivLeft κ ι M = m := AlgEquiv.apply_symm_apply _ _
  have eq_inv_right : P = M * (optionEquivLeft κ ι).symm q := by
    rw [← map_mul, ← hq, AlgEquiv.symm_apply_apply]
  have omega1_relation : M ≠ 0 := by
    intro h
    exact hP (by rw [eq_inv_right, h, zero_mul])
  have zero_character_bounded_denominator : (optionEquivLeft κ ι).symm q ≠ 0 := by
    intro h
    exact hP (by rw [eq_inv_right, h, mul_zero])
  have h_nat_degree_eq_3 : M.totalDegree ≤ g := by
    rw [eq_inv_right, totalDegree_mul_of_isDomain omega1_relation zero_character_bounded_denominator] at total_coeff_degree
    omega
  refine ⟨m, minpoly.monic hxA, ?_, ?_, minpoly.aeval A x⟩
  · rw [← m_le_threshold, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree M none).trans h_nat_degree_eq_3
  · intro k
    rw [← m_le_threshold]
    exact (totalDegree_coeff_optionEquivLeft_le (R := κ) (S₁ := ι) M k).trans h_nat_degree_eq_3

end bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
