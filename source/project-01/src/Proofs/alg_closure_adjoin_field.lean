module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra dual_algebraic_closure_Q ℂ]

def alg_closure_adjoin_range {J : Type} (t : J → ℂ) : IntermediateField dual_algebraic_closure_Q ℂ :=
  (algebraicClosure (adjoin dual_algebraic_closure_Q (Set.range t)) ℂ).restrictScalars dual_algebraic_closure_Q

theorem mem_alg_closure_adjoin_iff_algebraic_closure_adjoin_properties {J : Type} {t : J → ℂ} {z : ℂ} : z ∈ alg_closure_adjoin_range t ↔ algebraic_over_adjoined t z :=
  mem_algebraicClosure_iff

def alg_closure_adjoin_base_range (B : IntermediateField dual_algebraic_closure_Q ℂ) {J : Type} (t : J → ℂ) : Subfield ℂ :=
  (algebraicClosure (adjoin B (Set.range t)) ℂ).toSubfield

theorem mem_alg_closure_adjoin_base_iff {B : IntermediateField dual_algebraic_closure_Q ℂ} {J : Type} {t : J → ℂ} {z : ℂ} :
    z ∈ alg_closure_adjoin_base_range B t ↔ IsAlgebraic (adjoin B (Set.range t)) z :=
  mem_algebraicClosure_iff

theorem base_field_in_adjoined_closure {B : IntermediateField dual_algebraic_closure_Q ℂ} {J : Type} (t : J → ℂ) {z : ℂ} (hz : z ∈ B) :
    z ∈ alg_closure_adjoin_base_range B t :=
  mem_alg_closure_adjoin_base_iff.mpr ((isAlgebraic_algebraMap (⟨z, hz⟩ : B)).tower_top (adjoin B (Set.range t)))

theorem pred_field_in_adjoined_closure (B : IntermediateField dual_algebraic_closure_Q ℂ) {J : Type} {t : J → ℂ} {z : ℂ}
    (hz : algebraic_over_adjoined t z) : z ∈ alg_closure_adjoin_base_range B t := by
  rw [mem_alg_closure_adjoin_base_iff]
  have hle : (adjoin dual_algebraic_closure_Q (Set.range t)).toSubfield ≤ (adjoin B (Set.range t)).toSubfield := fun x hx =>
    (adjoin_le_iff.mpr fun y hy => subset_adjoin B _ hy :
      adjoin dual_algebraic_closure_Q (Set.range t) ≤ (adjoin B (Set.range t)).restrictScalars dual_algebraic_closure_Q) hx
  let : Algebra (adjoin dual_algebraic_closure_Q (Set.range t)) (adjoin B (Set.range t)) :=
    (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin dual_algebraic_closure_Q (Set.range t)) (adjoin B (Set.range t)) ℂ :=
    .of_algebraMap_eq fun _ => rfl
  exact IsAlgebraic.tower_top (adjoin B (Set.range t)) (K := adjoin dual_algebraic_closure_Q (Set.range t)) hz

theorem adjoin_finset_countable {J : Type} [Finite J] (t : J → ℂ) : Countable (adjoin dual_algebraic_closure_Q (Set.range t)) := by
  have hQ : Cardinal.mk dual_algebraic_closure_Q ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ dual_algebraic_closure_Q).trans (by simp)
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  exact Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le dual_algebraic_closure_Q (Set.range t)).trans
    (max_le (max_le hQ hs) le_rfl))

theorem adjoined_subfield_countable (B : IntermediateField dual_algebraic_closure_Q ℂ) [Countable B] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (alg_closure_adjoin_base_range B t) := by
  have hB : Cardinal.mk B ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  have hK : Cardinal.mk (adjoin B (Set.range t)) ≤ Cardinal.aleph0 :=
    (cardinalMk_adjoin_le B (Set.range t)).trans (max_le (max_le hB hs) le_rfl)
  have : Module.IsTorsionFree (adjoin B (Set.range t)) (algebraicClosure (adjoin B (Set.range t)) ℂ) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hL := Algebra.IsAlgebraic.cardinalMk_le_max (adjoin B (Set.range t))
    (algebraicClosure (adjoin B (Set.range t)) ℂ)
  exact Cardinal.mk_le_aleph0_iff.mp (hL.trans (max_le hK le_rfl))

theorem alg_indep_union_over_base {I J : Type} {u : I → ℂ} {t : J → ℂ} (hu : AlgebraicIndependent dual_algebraic_closure_Q u)
    (B : IntermediateField dual_algebraic_closure_Q ℂ) (huB : ∀ i, u i ∈ B) (ht : AlgebraicIndependent B t) :
    AlgebraicIndependent dual_algebraic_closure_Q (Sum.elim u t) := by
  have hsub : Set.range u ⊆ Set.range (algebraMap B ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨u i, huB i⟩, rfl⟩
  have h := hu.sumElim_of_tower hsub ht
  convert h.comp Sum.swap Sum.swap_leftInverse.injective using 1
  ext (i | j) <;> rfl

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
