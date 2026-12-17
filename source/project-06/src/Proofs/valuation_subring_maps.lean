module
public import Proofs.geometric_height_statements
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements

namespace number_field_valuation_subring_maps

open bounded_height_framework.V.extended_scheme_height_properties IsLocalRing

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem algebraMap_into_valuation_subring [NumberField k] [CharZero K] (O : ValuationSubring K) (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) (c : k) :
    algebraMap k K c ∈ O := by
  let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by
    simpa using hO q
  have hc : IsIntegral O (algebraMap k K c) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
  exact hy ▸ y.2

theorem algebraic_independence_iff_unit_valuation (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O)
    {ι : Type} (z : ι → O) (P : MvPolynomial ι k) :
    letI : Algebra k (ResidueField O) :=
      ((residue O).comp ((algebraMap k K).codRestrict O hk)).toAlgebra
    O.valuation (MvPolynomial.aeval (fun i => (z i : K)) P) = 1 ↔
      MvPolynomial.aeval (fun i => residue O (z i)) P ≠ 0 := by
  let φ : k →+* O := (algebraMap k K).codRestrict O hk
  let _ : Algebra k (ResidueField O) := ((residue O).comp φ).toAlgebra
  have hK : ((MvPolynomial.eval₂ φ z P : O) : K) = MvPolynomial.aeval (fun i => (z i : K)) P :=
    MvPolynomial.eval₂_comp_left (algebraMap O K) φ z P
  have hR : residue O (MvPolynomial.eval₂ φ z P) = MvPolynomial.aeval (fun i => residue O (z i)) P :=
    MvPolynomial.eval₂_comp_left (residue O) φ z P
  rw [← hK, ← hR, ← O.valuation_eq_one_iff, residue_ne_zero_iff_isUnit]

end number_field_valuation_subring_maps

open bounded_height_framework.V.extended_scheme_height_properties IsLocalRing number_field_valuation_subring_maps

theorem valuation_rank_number_field : number_field_valuation_subring_maps := by
  intro k K _ _ _ _ _ n O hO
  obtain ⟨hQ, htop, z, hz, complex_sign_to_zmod2⟩ := hO
  have hk : ∀ c : k, algebraMap k K c ∈ O := algebraMap_into_valuation_subring O hQ
  refine ⟨hk, htop, z, hz, fun P hP => ?_⟩
  let z' : Fin (n - 1) → O := fun i => ⟨z i, hz i⟩
  let ψ : k →+* ResidueField O := (residue O).comp ((algebraMap k K).codRestrict O hk)
  let _ : Algebra k (ResidueField O) := ψ.toAlgebra
  let _ : Algebra ℚ (ResidueField O) := (ψ.comp (algebraMap ℚ k)).toAlgebra
  have : IsScalarTower ℚ k (ResidueField O) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hind : AlgebraicIndependent ℚ fun i => residue O (z' i) := by
    refine algebraicIndependent_iff.2 fun Q h_log_height_nonneg_2 => by_contra fun kernel_nonzero => ?_
    have h1 := complex_sign_to_zmod2 Q kernel_nonzero
    rw [← MvPolynomial.aeval_map_algebraMap k] at h1 h_log_height_nonneg_2
    exact (algebraic_independence_iff_unit_valuation O hk z' _).1 h1 h_log_height_nonneg_2
  have alg_indep_proof : AlgebraicIndependent k fun i => residue O (z' i) := hind.extendScalars k
  exact (algebraic_independence_iff_unit_valuation O hk z' P).2 fun h0 => hP (algebraicIndependent_iff.1 alg_indep_proof P h0)

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
