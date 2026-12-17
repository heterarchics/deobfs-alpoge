module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height bounded_height_framework.V

private theorem finite_exceptional_places_for_nonvanishing {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra kernel_nonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi kernel_nonzero))

theorem log_height_bound_schmidt_bunnell_jacobian_3 {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite η]
    (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) (h_val_lt_one_3 : ∀ v, j (a v) ≠ 0) (h_j_eq_comp : ∀ w, j (b w) ≠ 0)
    (hunit : ∀ (w : FinitePlace F) t, w (u (b w) t) = 1) (unitary_condition : InfinitePlace F → ℝ)
    (h_unitary_lower_bound : ∀ v, 1 ≤ unitary_condition v) (h_pow_le_12 : ∀ (v : InfinitePlace F) i, v (y i) ≤ unitary_condition v * v (j (a v)))
    (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 : FinitePlace F → ℝ) (h_bounds_ge_one : ∀ w, 1 ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) (h_mul_support : (Function.mulSupport algebraic_closure_zmod_p_probabilistic_independence_bounds_2).Finite)
    (log_approx_bound : ∀ (w : FinitePlace F) i, w (y i) ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w * w (j (b w))) :
    logHeight y ≤
      height_sum_diophantine_approximation_framework_2_2 j u a b + ∑ v, (v.mult : ℝ) * Real.log (unitary_condition v) + ∑ᶠ w, Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) := by
  classical
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, analytic_approx⟩ := finite_exceptional_places_for_nonvanishing y
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := finite_exceptional_places_for_nonvanishing j
  set T := T1 ∪ iterated_tower_bounds ∪ h_mul_support.toFinset with hT
  have not_in_t1 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have not_in_iterated_tower : ∀ w ∉ T, w ∉ iterated_tower_bounds := fun w hw h => hw (by simp [hT, h])
  have h_not_in_triple : ∀ w ∉ T, algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have sup_place_values_pos : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have h_place_sup_pos : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (unitary_condition v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (h_val_lt_one_3 v)
    have hK : 0 < unitary_condition v := lt_of_lt_of_le zero_lt_one (h_unitary_lower_bound v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (sup_place_values_pos v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (h_pow_le_12 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) := fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (h_j_eq_comp w)
    have hK : 0 < algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w := lt_of_lt_of_le zero_lt_one (h_bounds_ge_one w)
    rw [← Real.log_mul hj.ne' hK.ne']
    refine Real.log_le_log (h_place_sup_pos w) ?_
    rw [mul_comm]
    exact ciSup_le (log_approx_bound w)
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [analytic_approx w (not_in_t1 w hw) i hi]
    · rw [← analytic_approx w (not_in_t1 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have h_w_eval_one : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => iterated_tower_bounds_2 w (not_in_iterated_tower w hw) _ (h_j_eq_comp w)
  have hH : logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
      finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
        by_contra h_w_mem_t
        exact hw (hout w h_w_mem_t))]
    have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_pos fun v _ => pow_pos (sup_place_values_pos v) _
    have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => h_place_sup_pos w
    rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (sup_place_values_pos v) _).ne'),
      Real.log_prod (fun w _ => (h_place_sup_pos w).ne')]
    simp only [Real.log_pow]
  have hS : height_sum_diophantine_approximation_framework_2_2 j u a b = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) +
      ∑ w ∈ T, Real.log (w (j (b w))) := by
    have hz : ∀ w : FinitePlace F, (if ∃ t, w (u (b w) t) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := fun w => by simp [hunit w]
    simp only [height_sum_diophantine_approximation_framework_2_2, hz, sub_zero]
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_w_mem_t
      exact hw (by simp only [h_w_eval_one w h_w_mem_t, Real.log_one]))]
  have hK : ∑ᶠ w, Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) = ∑ w ∈ T, Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_w_mem_t
      exact hw (by simp only [h_not_in_triple w h_w_mem_t, Real.log_one]))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib] at hA hB
  rw [hH, hS, hK]
  linarith

end valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
