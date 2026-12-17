module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.height_and_valuation_bounds
open NumberField bounded_height_framework.V

private theorem finite_exceptional_places_for_nonvanishing {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra kernel_nonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi kernel_nonzero))

open Classical in
private theorem finite_support_log_difference {F B κ : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    (j : B → F) (u : B → κ → F) (b : FinitePlace F → B) (hu : ∀ β t, u β t ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)).Finite := by
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := finite_exceptional_places_for_nonvanishing j
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := finite_exceptional_places_for_nonvanishing fun p : B × κ => u p.1 p.2
  refine (iterated_tower_bounds ∪ approximation_hypotheses_valuation_definitions).finite_toSet.subset fun w hw => ?_
  by_contra h_w_mem_t
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at h_w_mem_t
  apply hw
  show Real.log (w (j (b w))) - _ = 0
  have hc : ¬ ∃ t, w (u (b w) t) ≠ 1 := by
    push_neg
    exact fun t => implies_chain_step w h_w_mem_t.2 (b w, t) (hu _ t)
  rw [if_neg hc, sub_zero]
  by_cases hj : j (b w) = 0
  · rw [hj, map_zero, Real.log_zero]
  · rw [iterated_tower_bounds_2 w h_w_mem_t.1 _ hj, Real.log_one]

open Classical in
theorem height_comparison_inequality_height_and_valuation_bounds {F B B' κ κ' : Type} [Field F] [NumberField F] [Finite B] [Finite B']
    [Finite κ] [Finite κ'] (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (j' : B' → F) (u' : B' → κ' → F) (a' : InfinitePlace F → B') (b' : FinitePlace F → B')
    (hu : ∀ β t, u β t ≠ 0) (hu' : ∀ β t, u' β t ≠ 0)
    (unitary_condition : InfinitePlace F → ℝ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 : FinitePlace F → ℝ) (log_approx_bound : (Function.support algebraic_closure_zmod_p_probabilistic_independence_bounds_2).Finite)
    (P : FinitePlace F → Prop) (hP : {w | P w}.Finite)
    (hinf : ∀ v, Real.log (v (j (a v))) ≤ unitary_condition v + Real.log (v (j' (a' v))))
    (hfin : ∀ w, Real.log (w (j (b w))) -
        (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w + (Real.log (w (j' (b' w))) -
        (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
        (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) :
    height_sum_diophantine_approximation_framework_2_2 j u a b ≤ height_sum_diophantine_approximation_framework_2_2 j' u' a' b' + ∑ v, (v.mult : ℝ) * unitary_condition v + ∑ᶠ w, algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w +
      ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hf := finite_support_log_difference j u b hu
  have hg := finite_support_log_difference j' u' b' hu'
  have hPs : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hP.subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  have d_k_le_g : (Function.support fun w : FinitePlace F => algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w + (Real.log (w (j' (b' w))) -
      (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))).Finite :=
    (log_approx_bound.union hg).subset (Function.support_add _ _)
  have hsum := finsum_le_finsum hf ((d_k_le_g.union hPs).subset (Function.support_add _ _)) hfin
  rw [finsum_add_distrib d_k_le_g hPs, finsum_add_distrib log_approx_bound hg] at hsum
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (a' v))) + ∑ v, (v.mult : ℝ) * unitary_condition v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, add_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  unfold height_sum_diophantine_approximation_framework_2_2
  linarith

end valuation_height_bounds_3.derivation_height_main.height_and_valuation_bounds
