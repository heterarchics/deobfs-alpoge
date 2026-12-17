module
public import Proofs.place_norm_weight_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
open NumberField Module bounded_height_framework.distance_completeness

variable {F : Type} [Field F] [NumberField F]
theorem sum_splits_places {M : Type} [AddCommMonoid M] (f : valuation_subring_data_reduced_basis_valuation F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (valuation_subring_data_reduced_basis_valuation F)) := by
    rintro (v | v) frame_derivative_formula
    · simp
    · simpa using frame_derivative_formula
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem norm_ne_one_finite {x : F} (hx : x ≠ 0) : {w : valuation_subring_data_reduced_basis_valuation F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → valuation_subring_data_reduced_basis_valuation F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) frame_derivative_formula
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, frame_derivative_formula, rfl⟩

theorem sum_log_norm_zero {x : F} (hx : x ≠ 0) : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (valuation_subring_data_reduced_basis_valuation.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v frame_derivative_formula => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at frame_derivative_formula ⊢
    intro h
    exact frame_derivative_formula (by simp [valuation_subring_data_reduced_basis_valuation.norm, h])
  rw [sum_splits_places _ hfin]
  simp only [valuation_subring_data_reduced_basis_valuation.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
