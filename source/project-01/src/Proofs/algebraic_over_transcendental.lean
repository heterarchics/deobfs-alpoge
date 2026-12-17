import Proofs.algebraic_element_ratios
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425
open reduction_valuation_roth (ratio_in_field)
variable {κ : Type} [Field κ]

variable {Ω : Type} [Field Ω] [Algebra κ Ω]
theorem algebraic_over_field_extension {O R : IntermediateField κ Ω} (lt : O < R) (orbit_set_is_closed : ∀ a ∈ R, IsAlgebraic O a → a ∈ O)
    (coefficient_true_branch : ∀ a : Fin 3 → Ω, (∀ i, a i ∈ R) → ¬ AlgebraicIndependent κ a) {u w : Ω} (hu : u ∈ O) (hw : w ∈ O)
    (unit_type_decidable : Transcendental κ u) : IsAlgebraic κ⟮u⟯ w := by
  by_contra t1
  refine lt.not_ge fun a ha => orbit_set_is_closed a ha (by_contra fun t2 => ?_)
  have choice_I2_lower_bound : AlgebraicIndependent κ fun o : Option Unit => o.elim w fun _ => u :=
    AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 unit_type_decidable,
      fun h => t1 (IntermediateField.isAlgebraic_adjoin_iff.2 (by rwa [Set.range_const] at h))⟩
  have le : Algebra.adjoin κ (Set.range fun o : Option Unit => o.elim w fun _ => u) ≤ O.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨_ | _, rfl⟩; exacts [hw, hu])
  have choice_alpha_exponential_bound := (AlgebraicIndependent.option_iff (a := a)).2 ⟨choice_I2_lower_bound, fun h => t2 (h.tower_top_of_subalgebra_le le)⟩
  refine coefficient_true_branch _ (fun i => ?_) (choice_alpha_exponential_bound.comp ![none, some none, some (some ())] (by decide))
  fin_cases i
  exacts [ha, lt.le hw, lt.le hu]
theorem section_eval_compat_ring_hom {L : Type} [Field L] [Algebra κ L] (g : L →ₐ[κ] Ω) {u w : L} (h : IsAlgebraic κ⟮u⟯ w) : IsAlgebraic κ⟮g u⟯ (g w) := by
  have le : κ⟮u⟯ ≤ κ⟮g u⟯.comap g := adjoin_simple_le_iff.2 (mem_adjoin_simple_self κ (g u))
  exact h.ringHom_of_comp_eq ((g.toRingHom.comp (algebraMap κ⟮u⟯ L)).codRestrict κ⟮g u⟯ fun b => le b.2) g.toRingHom
    (RingHom.injective _) (RingHom.ext fun _ => rfl)

end height_chain_conjectures.approximation_germ_main
