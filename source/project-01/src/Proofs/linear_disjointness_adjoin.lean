module
public import Proofs.dual_height_implication
public import Proofs.dual_property_symmetry_2
public import Proofs.algebra_independence

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open IntermediateField
open dual_pair_product_map_2 (dual_pair_product_map dual_pair_product_map_injective element_is_fraction)
open scoped TensorProduct

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q Ω]
  {a : F →ₐ[dual_algebraic_closure_Q] Ω} {b : E →ₐ[dual_algebraic_closure_Q] Ω}

private theorem linear_disjointness_iff_adjoin_top : dual_algebra_compatibility a b ↔ preserves_linear_independence_valuation_independence_main_theorems a b ∧ adjoin dual_algebraic_closure_Q (Set.range a ∪ Set.range b) = ⊤ := by
  have e : (algebraMap dual_algebraic_closure_Q F).toAlgebra = ‹Algebra dual_algebraic_closure_Q F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [dual_algebra_compatibility, commuting_square_compatible, and_iff_right (a.comp_algebraMap.trans b.comp_algebraMap.symm), e]
  refine and_congr .rfl ?_
  rw [← toSubfield_inj, adjoin_toSubfield, Set.union_eq_self_of_subset_left (s := Set.range (algebraMap dual_algebraic_closure_Q Ω))
    (by rintro _ ⟨c, rfl⟩; exact .inl ⟨_, a.commutes c⟩), Set.union_comm]
  rfl

private theorem linear_disjointness_comorphism_factorization (h : preserves_linear_independence_valuation_independence_main_theorems a b) : ∃ (L : IntermediateField dual_algebraic_closure_Q Ω) (a' : F →ₐ[dual_algebraic_closure_Q] L)
    (b' : E →ₐ[dual_algebraic_closure_Q] L), dual_algebra_compatibility a' b' ∧ L.val.comp a' = a ∧ L.val.comp b' = b := by
  let L := adjoin dual_algebraic_closure_Q (Set.range a ∪ Set.range b)
  refine ⟨L, a.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩),
    b.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩), linear_disjointness_iff_adjoin_top.2 ⟨.independence_descend L.val h, ?_⟩, rfl, rfl⟩
  apply lift_injective
  rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

private theorem algebra_adjoin_extension [IsAlgClosed Ω] {g : ℕ} {T : Fin g → F} {t : Fin g → Ω} (hT : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T)
    (ht : AlgebraicIndependent dual_algebraic_closure_Q t) : ∃ a : F →ₐ[dual_algebraic_closure_Q] Ω, a ∘ T = t := by
  let P := MvPolynomial (Fin g) dual_algebraic_closure_Q
  let _ : Algebra P F := (MvPolynomial.aeval T : P →ₐ[dual_algebraic_closure_Q] F).toRingHom.toAlgebra
  let _ : Algebra P Ω := (MvPolynomial.aeval t : P →ₐ[dual_algebraic_closure_Q] Ω).toRingHom.toAlgebra
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have := hT.2
  have : Algebra.IsAlgebraic P F :=
    have := isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic (adjoin dual_algebraic_closure_Q (Set.range T)) F)
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (hT.1.aevalEquiv : P →+* Algebra.adjoin dual_algebraic_closure_Q (Set.range T))
      (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  let l : F →ₐ[P] Ω := IsAlgClosed.lift
  have key : ∀ p : P, l (MvPolynomial.aeval T p) = MvPolynomial.aeval t p := l.commutes
  exact ⟨⟨l, fun c => by simpa [P] using key (MvPolynomial.C c)⟩, funext fun i => by simpa [P] using key (.X i)⟩

public theorem main_result_double_implication : double_implication_chain_a := by
  intro _ hD F E _ _ _ _
  refine ⟨fun g T hT => ?_, fun Ω _ _ a b => ⟨fun h => ?_, linear_disjointness_iff_adjoin_top, fun Φ _ _ i₁ i₂ p h => ?_⟩⟩
  · let R := FractionRing (MvPolynomial (Fin g) E)
    let Ω := AlgebraicClosure R
    have ind := ((MvPolynomial.algebraicIndependent_X (Fin g) E).map' (f := IsScalarTower.toAlgHom E _ R)
      (IsFractionRing.injective _ R)).map' (f := IsScalarTower.toAlgHom E R Ω) (algebraMap R Ω).injective
    obtain ⟨a, sum_selected_in_T⟩ := algebra_adjoin_extension hT (ind.restrictScalars (algebraMap dual_algebraic_closure_Q E).injective)
    have := hT.2
    obtain ⟨L, a', b', p, -⟩ := linear_disjointness_comorphism_factorization (a := a) (b := IsScalarTower.toAlgHom dual_algebraic_closure_Q E Ω)
      (independence_criterion_iff.2 fun n x hx y e => Fintype.linearIndependent_iff.1
        (hD dual_algebraic_closure_Q F E Ω a g T inferInstance (sum_selected_in_T ▸ ind) n x hx) y (by simpa [Algebra.smul_def] using e))
    exact ⟨L, _, _, a', b', p⟩
  · obtain ⟨L, a, b, p, rfl, rfl⟩ := linear_disjointness_comorphism_factorization h
    exact independence_criterion_iff.2 fun n x hx y e => independence_criterion_iff.1
      (linear_disjointness_iff_adjoin_top.1 (dual_valuation_properties.dual_property_symmetry_consequence _ _ _ _ _ _ _ _ p)).1 n x hx y (L.val.injective (by simpa using e))
  · obtain ⟨L, a, b, p', rfl, rfl⟩ := linear_disjointness_comorphism_factorization h
    have hμ := dual_pair_product_map_injective i₁ i₂ p
    let _ : Algebra (F ⊗[dual_algebraic_closure_Q] E) Φ := (dual_pair_product_map i₁ i₂).toRingHom.toAlgebra
    have : IsScalarTower dual_algebraic_closure_Q (F ⊗[dual_algebraic_closure_Q] E) Φ := .of_algebraMap_eq fun c => ((dual_pair_product_map i₁ i₂).commutes c).symm
    have : IsDomain (F ⊗[dual_algebraic_closure_Q] E) := hμ.isDomain (dual_pair_product_map i₁ i₂).toRingHom
    have : FaithfulSMul (F ⊗[dual_algebraic_closure_Q] E) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsFractionRing (F ⊗[dual_algebraic_closure_Q] E) Φ := .of_field (R := _) (K := Φ) (element_is_fraction i₁ i₂ p)
    have key : ∀ t, IsFractionRing.liftAlgHom (K := Φ) (dual_pair_product_map_injective a b p') (dual_pair_product_map i₁ i₂ t) = dual_pair_product_map a b t :=
      fun t => IsFractionRing.lift_algebraMap (dual_pair_product_map_injective a b p') t
    exact ⟨L.val.comp (IsFractionRing.liftAlgHom (dual_pair_product_map_injective a b p')),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (x ⊗ₜ 1)),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (1 ⊗ₜ x))⟩

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
