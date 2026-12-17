module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open IntermediateField KaehlerDifferential

namespace Lift

variable {K : Type} [Field K] [CharZero K]

theorem algebraic_closure_formally_etale : Algebra.FormallyEtale K (AlgebraicClosure K) :=
  Algebra.FormallyEtale.of_isSeparable ..

def cast_succ_2 (D : Derivation ℚ K K) : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K) :=
  haveI := algebraic_closure_formally_etale (K := K)
  ((((Algebra.linearMap K (AlgebraicClosure K)).compDer D).liftKaehlerDifferential.liftBaseChange
      (AlgebraicClosure K)) ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale ℚ K (AlgebraicClosure K)).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ (AlgebraicClosure K))

theorem lifted_derivation_commutes_with_algebra_map (D : Derivation ℚ K K) (z : K) :
    cast_succ_2 D (algebraMap K (AlgebraicClosure K) z) = algebraMap K (AlgebraicClosure K) (D z) := by
  have := algebraic_closure_formally_etale (K := K)
  simp [cast_succ_2, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

omit [CharZero K] in
theorem valuation_subring_lift_exists (O : ValuationSubring K) :
    ∃ O' : ValuationSubring (AlgebraicClosure K), O'.comap (algebraMap K _) = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap K (AlgebraicClosure K)).comp O.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra h_x_ne_zero
  have hx0 : x ≠ 0 := fun h => h_x_ne_zero (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_x_ne_zero
  obtain ⟨v, boolean_component_weight⟩ := (hloc.map_nonunit (⟨x⁻¹, hinv⟩ : O) (IsUnit.of_mul_eq_one
    (⟨algebraMap K _ x, hx⟩ : A) (Subtype.ext (by simp [hx0])))).exists_right_inv
  have hv' : v.1 = x := by
    have := congrArg Subtype.val boolean_component_weight
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    exact ((inv_mul_eq_one₀ hx0).1 this).symm
  exact h_x_ne_zero (hv' ▸ v.2)

theorem coord_ratios_algebraic (P : integral_data K) (z : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) P.x,
      algebraMap K (AlgebraicClosure K) P.y⟯ z := by
  let F := ℚ⟮P.x, P.y⟯
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic F K := ⟨P.instance_construction_discriminant_height_main⟩
  have : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
  obtain ⟨p, hp, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) z
  have hmem : ∀ a : F, φ a ∈ ℚ⟮φ P.x, φ P.y⟯ := by
    intro a
    have h : F.map φ = ℚ⟮φ P.x, φ P.y⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
    exact h ▸ ⟨a, a.2, rfl⟩
  let g : F →+* ℚ⟮φ P.x, φ P.y⟯ := (φ.toRingHom.comp F.val.toRingHom).codRestrict _ hmem
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff g.injective).2 hp, ?_⟩
  exact (Polynomial.eval₂_map g _ z).trans hpz

def half_module (P : integral_data K) : integral_data (AlgebraicClosure K) where
  x := algebraMap K _ P.x
  y := algebraMap K _ P.y
  D₁ := cast_succ_2 P.D₁
  D₂ := cast_succ_2 P.D₂
  independent := by
    convert P.independent.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective using 1
    ext i; fin_cases i <;> rfl
  instance_construction_discriminant_height_main := coord_ratios_algebraic P
  dual := by
    obtain ⟨h1, h2, h3, h4⟩ := P.dual
    simp [lifted_derivation_commutes_with_algebra_map, h1, h2, h3, h4]

end Lift

open Lift in
theorem lift : Lift := by
  intro K _ _ P O
  obtain ⟨O', h_comap_bound⟩ := valuation_subring_lift_exists O
  exact ⟨half_module P, O', rfl, rfl, h_comap_bound, fun z => ⟨lifted_derivation_commutes_with_algebra_map _ z, lifted_derivation_commutes_with_algebra_map _ z⟩⟩

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
