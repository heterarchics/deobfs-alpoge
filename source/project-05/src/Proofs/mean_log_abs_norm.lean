module
public import Proofs.valuation_wronskian_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_bound_norm_decomposition
open TopologicalSpace proper_integral_group_object_etale_derivations_galois_spectrum

theorem finsum_eq_finset_sum_height_bound_norm_decomposition {α : Type*} {l : α → ℝ} (hl : l.support.Finite)
    (p : α → Prop) :
    ∃ T : Finset α, (∀ w ∈ T, p w) ∧ ∑ᶠ (w : α) (_ : p w), l w = ∑ w ∈ T, l w := by
  classical
  refine ⟨hl.toFinset.filter p, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hl.toFinset.filter p)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [finsum_eq_if, (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Function.mem_support, finsum_eq_if] at hw
    split_ifs at hw with hp
    · simp [hp, hw]
    · exact absurd rfl hw

theorem mean_log_abs_norm_nonneg {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) : 0 ≤ w.place_weight_place_norm_weight_bound := by
  cases w with
  | inl v => simp [theory_with_continuous_lub.place_weight_place_norm_weight_bound]
  | inr v => exact Real.log_natCast_nonneg _

theorem exists_closed_subvariety_containing_divisor (hU : proper_closed_generic_point_regularity) {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}
    (D : V.divisor_data) (Z : Closeds V.X) (morphism_evaluation_at_points : Z ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ Z ≤ Z' ∧ D.singular_locus ⊆ Z' := by
  obtain ⟨-, hsupp, hunion⟩ := hU k V
  obtain ⟨Z₁, finite_reindex_prop, hs⟩ := hsupp D
  obtain ⟨Z', hZ', hle⟩ :=
    hunion Bool (fun b => if b then Z else Z₁) (by intro b; cases b <;> simpa)
  exact ⟨Z', hZ', by simpa using hle true,
    hs.trans (by simpa using SetLike.coe_subset_coe.2 (hle false))⟩

end bounded_height_framework.distance_completeness.height_bound_norm_decomposition
