import Proofs.main_approximation_statement

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

theorem implies_main_statement : implies_main_statement_main_approximation_theorem := by
  intro pl F K _ _ _ _ _ _ n C g n₀ n₁ N₀ s X b e A₀ h
  refine ⟨⟨h.branch, ⟨h.branch.inj, h.ne, h.upper_range_set_is_closed⟩, h.rat.1, h.card⟩, ?_⟩
  obtain ⟨M, hM, nonvanishing_log_representation, hn⟩ := h.of_target
  obtain ⟨T, hT⟩ := pl.ext F
  obtain ⟨hfin, hsum⟩ := (pl.plain F).2.2.2.2 M hM
  have hle : ∀ l : FinitePlace F, Real.log (l M) ≤ 0 := fun l => by
    refine Real.log_nonpos (apply_nonneg _ _) ?_
    have := (hT.fin l).apply_natCast_le_one (n := M) (by simp) (by simp)
    rwa [← map_natCast (algebraMap F dual_algebraic_closure_Q), T.finite_homogeneous_polynomial_vanishing] at this
  refine ⟨fun l => -Real.log (l M), fun l => neg_nonneg.2 (hle l), fun S => ?_, fun l hl => ?_⟩
  · rw [finsum_eq_sum_of_support_subset (s := S ∪ hfin.toFinset) _ (by intro x hx; simp [hx])] at hsum
    have h1 : ∑ l ∈ S, -Real.log (l M) ≤ ∑ l ∈ S ∪ hfin.toFinset, -Real.log (l M) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun l _ _ => neg_nonneg.2 (hle l)
    rw [Finset.sum_neg_distrib (s := S ∪ hfin.toFinset), hsum, neg_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _))
  · refine ⟨T.fin l, 1, hT.fin l, one_pos, fun a => by rw [T.finite_homogeneous_polynomial_vanishing, Real.rpow_one], fun w hw => ?_⟩
    have := hn (T.fin l) (hT.fin l) (by rw [← map_natCast (algebraMap F dual_algebraic_closure_Q), T.finite_homogeneous_polynomial_vanishing]; exact hl) w hw
    rwa [← map_natCast (algebraMap F dual_algebraic_closure_Q), T.finite_homogeneous_polynomial_vanishing, ← one_mul (-Real.log _)] at this

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
