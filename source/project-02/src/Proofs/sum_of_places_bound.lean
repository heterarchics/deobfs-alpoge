import Proofs.derivation_height_bundle

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open NumberField bounded_height_framework.V

open Classical in
theorem norm_sum_le_sup {F B ι : Type} [Field F] [NumberField F] (size : AbsoluteValue F ℝ → ℝ)
    (inclusion_maps_integral_closure_into_val_ideal : FinitePlace F → ℝ) (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (hinf : ∀ v : InfinitePlace F, size v.1 ≤ Real.log (v (j (a v))))
    (hfin : ∀ w : FinitePlace F, size w.1 ≤ Real.log (w (j (b w))) -
      (if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + inclusion_maps_integral_closure_into_val_ideal w)
    (hS : (Function.support fun w : FinitePlace F => size w.1).Finite)
    (hA : (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite)
    (hB : (Function.support inclusion_maps_integral_closure_into_val_ideal).Finite) :
    ∑ v : InfinitePlace F, v.mult * size v.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
      height_sum_diophantine_approximation_framework_2_2 j u a b + ∑ᶠ w, inclusion_maps_integral_closure_into_val_ideal w := by
  unfold height_sum_diophantine_approximation_framework_2_2
  have e1 : ∑ᶠ w : FinitePlace F, size w.1 = ∑ w ∈ (hS.union (hA.union hB)).toFinset, size w.1 :=
    finsum_eq_sum_of_support_subset _ (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left)
  have e2 : ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
      ∑ w ∈ (hS.union (hA.union hB)).toFinset, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left.trans Set.subset_union_right)
  have eval_one_neg_three_sum_twelve : ∑ᶠ w : FinitePlace F, inclusion_maps_integral_closure_into_val_ideal w = ∑ w ∈ (hS.union (hA.union hB)).toFinset, inclusion_maps_integral_closure_into_val_ideal w :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right.trans Set.subset_union_right)
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * size v.1 ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ (hS.union (hA.union hB)).toFinset) => hfin w
  rw [Finset.sum_add_distrib] at h2
  rw [e1, e2, eval_one_neg_three_sum_twelve]
  linarith

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
