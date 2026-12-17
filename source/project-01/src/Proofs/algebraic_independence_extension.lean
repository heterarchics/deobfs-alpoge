module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open scoped NNReal Cardinal

namespace algebraic_independence_existence

theorem exists_algebraically_independent_theta (K : Type) [Field K] [Algebra K ℂ] [Countable K] (g : ℕ) :
    ∃ t : Fin g → ℂ, AlgebraicIndependent K t := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K ℂ
  have : Infinite ι := by
    by_contra hfin
    have : Finite ι := not_infinite_iff_finite.mp hfin
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) ℂ := hx.isAlgebraic
    have hA : #(Algebra.adjoin K (Set.range x)) ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
      refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
      · exact Cardinal.mk_le_aleph0
      · exact Cardinal.mk_le_aleph0
    have hC := (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K (Set.range x)) ℂ).trans
      (max_le hA le_rfl)
    exact not_countable_complex (Cardinal.mk_le_aleph0_iff.mp (by simpa using hC)).to_set
  let e : Fin g ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q ℂ] {g : ℕ}

theorem algebraic_independence_extension_algebraic_independence_existence {T : Fin g → F} (hT : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T) {t : Fin g → ℂ}
    (ht : AlgebraicIndependent dual_algebraic_closure_Q t) : ∃ a : F →ₐ[dual_algebraic_closure_Q] ℂ, a ∘ T = t := by
  obtain ⟨hind, hfin⟩ := hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  let f : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T) →ₐ[dual_algebraic_closure_Q] ℂ := (IntermediateField.val _).comp
    (ht.aevalEquivField.toAlgHom.comp hind.aevalEquivField.symm.toAlgHom)
  obtain ⟨a, ha⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := dual_algebraic_closure_Q) (L := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)) (M := ℂ) (E := F) f
  refine ⟨a, funext fun i => ?_⟩
  have hTi : T i ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hX : hind.aevalEquivField.symm ⟨T i, hTi⟩ =
      algebraMap (MvPolynomial (Fin g) dual_algebraic_closure_Q) (FractionRing (MvPolynomial (Fin g) dual_algebraic_closure_Q)) (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  have := congrArg (fun φ => φ ⟨T i, hTi⟩) ha
  simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX] at this
  exact (by simpa using this :
    AlgHom.domRestrict (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)) a ⟨T i, hTi⟩ = t i)

end algebraic_independence_existence

theorem implication_chain_valuation_extension_main_theorems : verification_structure_A → valuation_extends_to_complex → valuation_preserving_algebraic_independent_embedding := by
  intro k extend _ F _ _ s v g T B w hT hB hw bdd_above_witness
  obtain ⟨t, ht⟩ := algebraic_independence_existence.exists_algebraically_independent_theta B g
  obtain ⟨a, ha⟩ := algebraic_independence_existence.algebraic_independence_extension_algebraic_independence_existence hT.frame.basis
    (ht.restrictScalars (algebraMap dual_algebraic_closure_Q B).injective)
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)) F := by
    have := hT.frame.basis.2
    have : Algebra.IsAlgebraic (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)) F :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hdis : valuation_independence_main_theorems.preserves_linear_independence_valuation_independence_main_theorems a B.val := fun n x hx =>
    k.separable_independence_preservation_property dual_algebraic_closure_Q F B ℂ a g T hsep (ha ▸ ht) n x hx
  obtain ⟨Φ, _, _, i₁, i₂, H_product_rule⟩ := (k.independence_axiom_property F B).1 g T hT.frame.basis
  obtain ⟨l, hl₁, hl₂⟩ := ((k.independence_axiom_property F B).2 ℂ a B.val).2.2 Φ i₁ i₂ H_product_rule hdis
  have hu : valuation_extends_value_group s (edge_point w B.val) := ⟨fun c => by simpa using hw c, fun y => bdd_above_witness y y.2⟩
  obtain ⟨w₀, -, hw₁, hw₂, -⟩ := k.valuation_existence_instance F B Φ i₁ i₂ s g v (edge_point w B.val) H_product_rule ⟨T, hT⟩ hu
  obtain ⟨w', hw'⟩ := extend Φ (l : Φ →+* ℂ) w₀
  refine ⟨a, w', ha ▸ ht, fun y => ?_, fun y hy => ?_⟩
  · rw [← hl₁, ← hw₁]
    exact hw' (i₁ y)
  · have h := hw' (i₂ ⟨y, hy⟩)
    have h₂ := congrArg (fun u : Valuation B ℝ≥0 => u ⟨y, hy⟩) hw₂
    simp only [AlgHom.coe_toRingHom] at h h₂
    rw [← AlgHom.comp_apply, hl₂] at h
    exact h.trans h₂

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
