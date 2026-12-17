module
public import Proofs.place_norm_weight_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.distance_completeness.product_formula_axiom
open NumberField Module bounded_height_framework_2.distance_completeness

variable {F : Type} [Field F] [NumberField F]
theorem sum_splits_places {M : Type} [AddCommMonoid M] (f : surjective_valuation_structure F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (surjective_valuation_structure F)) := by
    rintro (v | v) ratio_le_sum_cross
    · simp
    · simpa using ratio_le_sum_cross
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem norm_ne_one_finite {x : F} (hx : x ≠ 0) : {w : surjective_valuation_structure F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → surjective_valuation_structure F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) ratio_le_sum_cross
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, ratio_le_sum_cross, rfl⟩

theorem sum_log_norm_zero {x : F} (hx : x ≠ 0) : ∑ᶠ w : surjective_valuation_structure F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (surjective_valuation_structure.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v ratio_le_sum_cross => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at ratio_le_sum_cross ⊢
    intro h
    exact ratio_le_sum_cross (by simp [surjective_valuation_structure.norm, h])
  rw [sum_splits_places _ hfin]
  simp only [surjective_valuation_structure.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end bounded_height_framework_2.distance_completeness.product_formula_axiom
