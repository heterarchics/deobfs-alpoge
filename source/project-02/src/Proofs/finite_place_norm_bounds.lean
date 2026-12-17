module
public import Proofs.transcendence_wronskian_heights
import Proofs.finite_place_log_support

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.iterated_approximation_valuations.regularity_lift_condition
open NumberField Height

private theorem log_absnorm_finite_place_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) + Real.posLog (w x⁻¹) := by
  have h₁ : Real.log (w x) ≤ Real.posLog (w x) := le_max_right _ _
  have h₂ : -Real.log (w x) ≤ Real.posLog (w x⁻¹) := by
    rw [map_inv₀, ← Real.log_inv]
    exact le_max_right _ _
  have h₃ : 0 ≤ Real.posLog (w x) := Real.posLog_nonneg
  have h₄ : 0 ≤ Real.posLog (w x⁻¹) := Real.posLog_nonneg
  rcases h.lt_or_gt with hlt | hgt
  · have := valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.finite_place_log_bound_below w hx hlt
    linarith
  · have := valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.finite_place_log_bound_above w hgt
    linarith

private theorem sum_poslog_bounded_by_log_height {F : Type} [Field F] [NumberField F] (y : F) :
    ∑ᶠ w : FinitePlace F, Real.posLog (w y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

open Classical in
theorem finite_places_nonunit_finite_and_sum_bound {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (x : J → F)
    (hx : ∀ j, x j ≠ 0) :
    {w : FinitePlace F | ∃ j, w (x j) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace F, (if ∃ j, w (x j) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * ∑ j, logHeight₁ (x j) := by
  have hfin : {w : FinitePlace F | ∃ j, w (x j) ≠ 1}.Finite :=
    (Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport (hx j)).subset fun w ⟨j, hj⟩ =>
      Set.mem_iUnion.mpr ⟨j, hj⟩
  refine ⟨hfin, ?_⟩
  set g : J → FinitePlace F → ℝ := fun j w => Real.posLog (w (x j)) + Real.posLog (w (x j)⁻¹) with def_g_def
  have hg : ∀ j, (Function.support (g j)).Finite := fun j =>
    ((valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite (x j)).union
      (valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite (x j)⁻¹)).subset
      (Function.support_add _ _)
  have hg₀ : ∀ j w, 0 ≤ g j w := fun j w => add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  have hsum : (Function.support fun w => ∑ j, g j w).Finite := by
    refine (Set.finite_iUnion hg).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
    exact hw (Finset.sum_eq_zero fun j _ => h j)
  calc ∑ᶠ w : FinitePlace F, (if ∃ j, w (x j) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ᶠ w : FinitePlace F, ∑ j, g j w := by
        refine finsum_le_finsum (hfin.subset fun w hw => ?_) hsum fun w => ?_
        · by_contra h
          exact hw (if_neg h)
        · dsimp only
          split_ifs with h
          · obtain ⟨j₀, sieve_bound⟩ := h
            exact (log_absnorm_finite_place_bound w (hx j₀) sieve_bound).trans
              (Finset.single_le_sum (fun j _ => hg₀ j w) (Finset.mem_univ j₀))
          · exact Finset.sum_nonneg fun j _ => hg₀ j w
    _ = ∑ j, ∑ᶠ w : FinitePlace F, g j w := (sum_finsum_comm _ g fun j _ => hg j).symm
    _ ≤ ∑ j, (logHeight₁ (x j) + logHeight₁ (x j)⁻¹) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [def_g_def, finsum_add_distrib
          (valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite (x j))
          (valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite (x j)⁻¹)]
        exact add_le_add (sum_poslog_bounded_by_log_height _) (sum_poslog_bounded_by_log_height _)
    _ = 2 * ∑ j, logHeight₁ (x j) := by
        simp only [logHeight₁_inv, ← two_mul, Finset.mul_sum]

end valuation_height_bounds_3.derivation_height_main.iterated_approximation_valuations.regularity_lift_condition
