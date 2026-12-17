module
public import Proofs.place_norm_weight_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.product_formula_axiom
open NumberField Module bounded_height_framework.distance_completeness

variable {F : Type} [Field F] [NumberField F]
theorem sum_splits_places {M : Type} [AddCommMonoid M] (f : theory_with_continuous_lub F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (theory_with_continuous_lub F)) := by
    rintro (v | v) boolean_component_weight
    · simp
    · simpa using boolean_component_weight
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem norm_ne_one_finite {x : F} (hx : x ≠ 0) : {w : theory_with_continuous_lub F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → theory_with_continuous_lub F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) boolean_component_weight
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, boolean_component_weight, rfl⟩

theorem sum_log_norm_zero {x : F} (hx : x ≠ 0) : ∑ᶠ w : theory_with_continuous_lub F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (theory_with_continuous_lub.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v boolean_component_weight => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at boolean_component_weight ⊢
    intro h
    exact boolean_component_weight (by simp [theory_with_continuous_lub.norm, h])
  rw [sum_splits_places _ hfin]
  simp only [theory_with_continuous_lub.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end bounded_height_framework.distance_completeness.product_formula_axiom
