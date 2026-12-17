module
public import Proofs.dual_height_implication
public import Proofs.algebraic_independence_monomials
public import Proofs.dual_pair_automorphism_lift

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F E E' Ω Ω' : Type} [Field F] [Field E] [Field E'] [Field Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E]
  [Algebra dual_algebraic_closure_Q E'] [Algebra dual_algebraic_closure_Q Ω] [Algebra dual_algebraic_closure_Q Ω'] {g : ℕ}

public theorem independence_criterion_iff {a : F →ₐ[dual_algebraic_closure_Q] Ω} {b : E →ₐ[dual_algebraic_closure_Q] Ω} : preserves_linear_independence_valuation_independence_main_theorems a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent dual_algebraic_closure_Q x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

public theorem preserves_linear_independence_valuation_independence_main_theorems.comp {a : F →ₐ[dual_algebraic_closure_Q] Ω} {b : E →ₐ[dual_algebraic_closure_Q] Ω} (h : preserves_linear_independence_valuation_independence_main_theorems a b) (k : E' →ₐ[dual_algebraic_closure_Q] E) :
    preserves_linear_independence_valuation_independence_main_theorems a (b.comp k) :=
  independence_criterion_iff.2 fun n x hx y e i => by simpa using independence_criterion_iff.1 h n x hx (k ∘ y) e i

public theorem preserves_linear_independence_valuation_independence_main_theorems.independence_descend {a : F →ₐ[dual_algebraic_closure_Q] Ω} {b : E →ₐ[dual_algebraic_closure_Q] Ω} (l : Ω →ₐ[dual_algebraic_closure_Q] Ω')
    (h : preserves_linear_independence_valuation_independence_main_theorems (l.comp a) (l.comp b)) : preserves_linear_independence_valuation_independence_main_theorems a b :=
  independence_criterion_iff.2 fun n x hx y e => independence_criterion_iff.1 h n x hx y (by simpa using congrArg l e)

private theorem independence_via_adjoin (hD : adjoin_linear_independence_valuation) {c c' : F →ₐ[dual_algebraic_closure_Q] Ω} {e : E →ₐ[dual_algebraic_closure_Q] Ω} {T : Fin g → F}
    (hT : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T) (p : dual_algebra_compatibility c e) (top : adjoin dual_algebraic_closure_Q (Set.range c' ∪ Set.range e) = ⊤) : preserves_linear_independence_valuation_independence_main_theorems c' e := by
  let _ := (e : E →+* Ω).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := dual_algebraic_closure_Q) (S := E) (A := Ω) fun c => (e.commutes c).symm
  have := hT.2
  have ind : AlgebraicIndependent E (c ∘ T) := algebraicIndependent_iff.2 fun P hP => by
    have li := dual_pair_product_map_2.dual_pair_linear_independence_transfer c e p (algebraic_linear_independence.algebraic_independent_implies_linear_independent_monomials hT.1)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP
    exact MvPolynomial.ext _ _ fun d => by_contra fun ne => ne (linearIndependent_iff'.1 li P.support P.coeff
      (by simpa [Algebra.smul_def] using hP) d (MvPolynomial.mem_support_iff.2 ne))
  let L := adjoin E (Set.range (c' ∘ T))
  have le : adjoin dual_algebraic_closure_Q (Set.range T) ≤ (L.restrictScalars dual_algebraic_closure_Q).comap c' :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin E _ ⟨i, rfl⟩)
  have alg : Algebra.IsAlgebraic L Ω := ⟨fun y => by
    have hy : y ∈ adjoin dual_algebraic_closure_Q (Set.range c' ∪ Set.range e) := top ▸ mem_top
    have const_nat_is_pred : ∀ z, e z ∈ algebraicClosure L Ω := fun z => (algebraicClosure L Ω).algebraMap_mem (algebraMap E L z)
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure L Ω).toSubfield)).2 ?_ hy)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact e.commutes z ▸ const_nat_is_pred _
    · exact mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := adjoin dual_algebraic_closure_Q (Set.range T)) z).map_of_comp_eq
        (((c' : F →+* Ω).comp (algebraMap (adjoin dual_algebraic_closure_Q (Set.range T)) F)).codRestrict L fun t => le t.2)
        (c' : F →+* Ω) rfl)
    · exact const_nat_is_pred z⟩
  have := isAlgebraic_adjoin_iff_top.1 alg
  exact hD dual_algebraic_closure_Q F E Ω c' g T inferInstance
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (c' ∘ T) ind.cardinalMk_le_trdeg).1

public theorem triple_implication_independence_result : triple_implication_a_to_v := by
  intro _ hD hP F _ _ G _ g T E Ψ _ _ _ _ c e a hT p
  obtain ⟨d, top⟩ := ((hP F E).2 Ψ c e).2.1.1 p
  obtain ⟨c', e', d'⟩ := G.add c (e.comp a) (d.comp a)
  obtain ⟨ι, hι⟩ := G.neg
  have top' : adjoin dual_algebraic_closure_Q (Set.range c' ∪ Set.range e) = ⊤ := by
    let L := adjoin dual_algebraic_closure_Q (Set.range c' ∪ Set.range e)
    let c₁ : F →ₐ[dual_algebraic_closure_Q] L := c'.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩)
    let e₁ : E →ₐ[dual_algebraic_closure_Q] L := e.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩)
    obtain ⟨b, hb, -⟩ := G.add c₁ ((e₁.comp a).comp ι) (.independence_descend L.val (d'.comp ι))
    have eq : L.val.comp b = c := G.injective _ _ (by
      rw [← G.map_pt, hb, map_add, G.map_pt, G.map_pt, show L.val.comp c₁ = c' from rfl,
        show L.val.comp ((e₁.comp a).comp ι) = (e.comp a).comp ι from rfl, ← G.map_pt (e.comp a), hι, map_neg, G.map_pt,
        AlgHom.comp_id, e', add_neg_cancel_right])
    refine eq_top_iff.2 (top ▸ adjoin_le_iff.2 ?_)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    exacts [eq ▸ (b z).2, (e₁ z).2]
  have d₁ := independence_via_adjoin hD hT p top'
  obtain ⟨l, l₁, l₂⟩ := ((hP F E).2 Ψ c' e).2.2 Ψ c e p d₁
  have mvpoly_eq_sum_monomials_from_support : Function.Surjective l := fun y => by
    have : (⊤ : IntermediateField dual_algebraic_closure_Q Ψ) ≤ l.fieldRange := top' ▸ adjoin_le_iff.2 (by
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨c z, DFunLike.congr_fun l₁ z⟩, ⟨e z, DFunLike.congr_fun l₂ z⟩])
    exact this mem_top
  subst l₁
  exact ⟨.ofBijective l ⟨l.injective, mvpoly_eq_sum_monomials_from_support⟩, DFunLike.congr_fun l₂, ((hP F E).2 Ψ _ e).2.1.2 ⟨d₁, top'⟩, e'⟩

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
