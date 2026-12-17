module
public import Proofs.derivation_basis_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding

private lemma sup_absval_positive_for_nonzero {F β : Type} [Field F] [Finite β] {x : β → F} (hx : x ≠ 0)
    (v : AbsoluteValue F ℝ) : 0 < ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact (v.pos hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)

theorem log_sup_has_finite_support {F β : Type} [Field F] [NumberField F] [Finite β]
    (x : β → F) : (fun w : FinitePlace F => Real.log (⨆ i, w.1 (x i))).HasFiniteSupport := by
  have hfin : (⋃ j : {j // x j ≠ 0}, (fun w : FinitePlace F => w.1 (x j)).mulSupport).Finite :=
    Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport j.2
  refine hfin.subset fun w hw => ?_
  by_contra hout
  apply hw
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp only [Real.iSup_of_isEmpty, Real.log_zero]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.1 (x i))
  change Real.log (⨆ i, w.1 (x i)) = 0
  rw [← hi]
  by_cases h0 : x i = 0
  · simp [h0]
  · have h1 : w.1 (x i) = 1 := by
      by_contra kernel_nonzero
      exact hout (Set.mem_iUnion.mpr ⟨⟨i, h0⟩, kernel_nonzero⟩)
    simp [h1]

theorem log_height_decomposition_extension_existence_and_growth_bounds {F β : Type} [Field F] [NumberField F] [Finite β]
    {x : β → F} (hx : x ≠ 0) :
    logHeight x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (x i)) +
      ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (x i)) := by
  have hpos := sup_absval_positive_for_nonzero hx
  have hfin : 0 < ∏ᶠ w : FinitePlace F, ⨆ i, w.1 (x i) :=
    finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun w => hpos w.1
  have hinf : 0 < ∏ w : InfinitePlace F, (⨆ i, w.1 (x i)) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hpos w.1) _
  have hh : mulHeight x = (∏ w : InfinitePlace F, (⨆ i, w.1 (x i)) ^ w.mult) *
      ∏ᶠ w : FinitePlace F, ⨆ i, w.1 (x i) := NumberField.mulHeight_eq hx
  rw [logHeight_eq_log_mulHeight, hh, Real.log_mul hinf.ne' hfin.ne',
    Real.log_prod fun w _ => (pow_pos (hpos w.1) _).ne',
    Real.log_finprod (f := fun w : FinitePlace F => ⨆ i, w.1 (x i)) fun w => hpos w.1]
  simp only [Real.log_pow]

private lemma product_formula_log_extension_existence_and_growth_bounds {F : Type} [Field F] [NumberField F] {t : F} (ht : t ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w.1 t) +
      ∑ᶠ w : FinitePlace F, Real.log (w.1 t) = 0 := by
  have h := log_height_decomposition_extension_existence_and_growth_bounds (x := fun _ : Unit => t) (Function.ne_iff.mpr ⟨(), ht⟩)
  simpa only [logHeight_eq_zero_of_subsingleton, ciSup_const, eq_comm] using h

theorem height_linear_inequality_bound {F : Type} [Field F] [NumberField F] {β ι : Type} [Finite β]
    [Finite ι] (x : β → F) (γ : ι → F) (t : F) (hx : x ≠ 0) (hγ : γ ≠ 0) (ht : t ≠ 0) (a a' b : ℝ)
    (Y c : AbsoluteValue F ℝ → ℝ)
    (hloc : ∀ v : AbsoluteValue F ℝ,
      a * Real.log (⨆ i, v (x i)) + a' * Real.log (⨆ i, v (γ i)) + b * Real.log (v t) ≤ Y v + c v)
    (hY : (Function.support fun w : FinitePlace F => Y w.1).Finite)
    (hc : (Function.support fun w : FinitePlace F => c w.1).Finite) :
    a * logHeight x + a' * logHeight γ ≤
      ∑ w : InfinitePlace F, w.mult * (Y w.1 + c w.1) +
        ∑ᶠ w : FinitePlace F, (Y w.1 + c w.1) := by
  set log_supr_eval : AbsoluteValue F ℝ → ℝ := fun v => Real.log (⨆ i, v (x i))
  set log_sup_eval : AbsoluteValue F ℝ → ℝ := fun v => Real.log (⨆ i, v (γ i))
  set log_bound : AbsoluteValue F ℝ → ℝ := fun v => Real.log (v t) with h_log_abs_norm
  have mul_fintype : (fun w : FinitePlace F => a * log_supr_eval w.1).HasFiniteSupport :=
    (log_sup_has_finite_support x).subset fun w hw => right_ne_zero_of_mul hw
  have h_finite_support_6 : (fun w : FinitePlace F => a' * log_sup_eval w.1).HasFiniteSupport :=
    (log_sup_has_finite_support γ).subset fun w hw => right_ne_zero_of_mul hw
  have finite_support_3 : (fun w : FinitePlace F => b * log_bound w.1).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport ht).subset fun w hw h1 => hw ?_
    simp only [h_log_abs_norm, ← FinitePlace.coe_apply, h1, Real.log_one, mul_zero]
  have has_finite_support : (fun w : FinitePlace F => a * log_supr_eval w.1 + a' * log_sup_eval w.1).HasFiniteSupport :=
    (mul_fintype.union h_finite_support_6).subset (Function.support_add _ _)
  have h_main_9 :
      (fun w : FinitePlace F => a * log_supr_eval w.1 + a' * log_sup_eval w.1 + b * log_bound w.1).HasFiniteSupport :=
    (has_finite_support.union finite_support_3).subset (Function.support_add _ _)
  have h_finite_support_2 : (fun w : FinitePlace F => Y w.1 + c w.1).HasFiniteSupport :=
    (hY.union hc).subset (Function.support_add _ _)
  have finite_support_2 : ∑ᶠ w : FinitePlace F, (a * log_supr_eval w.1 + a' * log_sup_eval w.1 + b * log_bound w.1) =
      a * ∑ᶠ w : FinitePlace F, log_supr_eval w.1 + a' * ∑ᶠ w : FinitePlace F, log_sup_eval w.1 +
        b * ∑ᶠ w : FinitePlace F, log_bound w.1 := by
    rw [finsum_add_distrib has_finite_support finite_support_3, finsum_add_distrib mul_fintype h_finite_support_6, mul_finsum, mul_finsum,
      mul_finsum]
  have h_goal_2 :
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (a * log_supr_eval w.1 + a' * log_sup_eval w.1 + b * log_bound w.1) =
      a * ∑ w : InfinitePlace F, (w.mult : ℝ) * log_supr_eval w.1 +
        a' * ∑ w : InfinitePlace F, (w.mult : ℝ) * log_sup_eval w.1 +
          b * ∑ w : InfinitePlace F, (w.mult : ℝ) * log_bound w.1 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have H_product_rule := product_formula_log_extension_existence_and_growth_bounds (F := F) ht
  have key : a * logHeight x + a' * logHeight γ =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (a * log_supr_eval w.1 + a' * log_sup_eval w.1 + b * log_bound w.1) +
        ∑ᶠ w : FinitePlace F, (a * log_supr_eval w.1 + a' * log_sup_eval w.1 + b * log_bound w.1) := by
    rw [log_height_decomposition_extension_existence_and_growth_bounds hx, log_height_decomposition_extension_existence_and_growth_bounds hγ]
    linear_combination (-b) * H_product_rule - h_goal_2 - finite_support_2
  rw [key]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum h_main_9 h_finite_support_2 fun w => hloc w.1)
  exact mul_le_mul_of_nonneg_left (hloc w.1) (Nat.cast_nonneg _)

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
