module
public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain diophantine_approximation_height_bounds WithZero

private lemma exp_one_le_of_one_lt {x : ℤᵐ⁰} (h : 1 < x) : exp 1 ≤ x := by
  have hx : x ≠ 0 := (zero_lt_one.trans h).ne'
  rw [← exp_log hx, one_lt_exp_iff] at h
  rw [← exp_log hx, exp_le_exp]
  omega

private lemma pos_val_one_log_le_posLog {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {y : F} (boolean_component_weight : 1 < v.valuation F y) :
    Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v y) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have key : (Ideal.absNorm v.asIdeal : NNReal) ≤ WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F y) := by
    calc (Ideal.absNorm v.asIdeal : NNReal)
        = WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (exp 1) := by
          rw [WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
          simp [exp]
      _ ≤ _ := (WithZeroMulInt.toNNReal_strictMono hN).monotone (exp_one_le_of_one_lt boolean_component_weight)
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← Real.log_of_nat_eq_posLog]
  exact Real.posLog_le_posLog (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)).le
    (by exact_mod_cast key)

theorem height_lower_bound_valuation_height_bounds_5_2 : element_height_lower_bound := by
  intro F _ _ y
  unfold large_valuation_log_sum ht
  gcongr
  set S := {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}
  change ∑ᶠ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [finsum_mem_def, ← finsum_comp_equiv (f := S.indicator _) FinitePlace.equivHeightOneSpectrum,
    NumberField.logHeight₁_eq]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) ?_
  have hg : (fun w : FinitePlace F ↦ Real.posLog (w y)).HasFiniteSupport := by
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using Function.hasFiniteSupport_zero
    · refine (FinitePlace.hasFiniteMulSupport hy).subset fun w hw ↦ ?_
      contrapose! hw
      rw [Function.notMem_mulSupport] at hw
      simp [hw]
  have hle : ∀ w : FinitePlace F, S.indicator (fun v ↦ Real.log (Ideal.absNorm v.asIdeal))
      (FinitePlace.equivHeightOneSpectrum w) ≤ Real.posLog (w y) := by
    intro w
    by_cases hw : FinitePlace.equivHeightOneSpectrum w ∈ S
    · rw [Set.indicator_of_mem hw]
      simpa [FinitePlace.mk_maximalIdeal] using pos_val_one_log_le_posLog _ hw
    · rw [Set.indicator_of_notMem hw]
      exact Real.posLog_nonneg
  refine finsum_le_finsum (hg.subset fun w hw ↦ ?_) hg hle
  have hS : FinitePlace.equivHeightOneSpectrum w ∈ S := by
    by_contra h
    exact hw (Set.indicator_of_notMem h _)
  have hN : (1 : ℝ) < Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm _
  have h := hle w
  rw [Set.indicator_of_mem hS] at h
  exact ((Real.log_pos hN).trans_le h).ne'

end valuation_height_bounds_4
