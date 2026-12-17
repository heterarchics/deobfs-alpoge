module
public import Proofs.trivial_index_gluing
public import Proofs.transcendence_wronskian_heights
import Proofs.finite_place_log_support

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schmidt_bunnell_jacobian
open NumberField Height bounded_height_framework.V IsDedekindDomain

private theorem finite_exceptional_places_for_nonvanishing {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra kernel_nonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi kernel_nonzero))

open Classical in
theorem log_height_upper_bound_height_bounds_finite_places {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    [Finite η] (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (h_val_lt_one_3 : ∀ v, j (a v) ≠ 0)
    (h_j_eq_comp : ∀ w, j (b w) ≠ 0) (hu0 : ∀ (w : FinitePlace F) t, u (b w) t ≠ 0)
    (unitary_condition : InfinitePlace F → ℝ) (h_unitary_lower_bound : ∀ v, 1 ≤ unitary_condition v)
    (h_pow_le_12 : ∀ (v : InfinitePlace F) i, v (y i) ≤ unitary_condition v * v (j (a v)))
    (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 : FinitePlace F → ℝ) (h_bounds_ge_one : ∀ w, 1 ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) (h_mul_support : (Function.mulSupport algebraic_closure_zmod_p_probabilistic_independence_bounds_2).Finite)
    (log_approx_bound : ∀ (w : FinitePlace F) i, w (y i) ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w * w (j (b w))) :
    logHeight y ≤
      height_sum_diophantine_approximation_framework_2_2 j u a b + ∑ v, (v.mult : ℝ) * Real.log (unitary_condition v) + ∑ᶠ w, Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) +
        ∑ᶠ w : FinitePlace F,
          if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, analytic_approx⟩ := finite_exceptional_places_for_nonvanishing y
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := finite_exceptional_places_for_nonvanishing j
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := finite_exceptional_places_for_nonvanishing fun p : B × κ => u p.1 p.2
  set T := T1 ∪ iterated_tower_bounds ∪ approximation_hypotheses_valuation_definitions ∪ h_mul_support.toFinset with hT
  have not_in_t1 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have not_in_iterated_tower : ∀ w ∉ T, w ∉ iterated_tower_bounds := fun w hw h => hw (by simp [hT, h])
  have h_not_in_triple : ∀ w ∉ T, w ∉ approximation_hypotheses_valuation_definitions := fun w hw h => hw (by simp [hT, h])
  have h_trivial_outside : ∀ w ∉ T, algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  set c : FinitePlace F → ℝ := fun w =>
    if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hc
  have h_c_zero_outside : ∀ w ∉ T, c w = 0 := fun w hw => by
    simp only [hc]
    rw [if_neg]
    push_neg
    exact fun t => implies_chain_step w (h_not_in_triple w hw) (b w, t) (hu0 w t)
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
      Real.log (⨆ i, w (y i)) ≤ (Real.log (w (j (b w))) - c w) + Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) + c w :=
    fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (h_j_eq_comp w)
    have hK : 0 < algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w := lt_of_lt_of_le zero_lt_one (h_bounds_ge_one w)
    have : Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) := by
      rw [← Real.log_mul hj.ne' hK.ne']
      refine Real.log_le_log (h_place_sup_pos w) ?_
      rw [mul_comm]
      exact ciSup_le (log_approx_bound w)
    linarith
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
      ∑ w ∈ T, (Real.log (w (j (b w))) - c w) := by
    unfold height_sum_diophantine_approximation_framework_2_2
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_w_mem_t
      refine hw ?_
      have := h_c_zero_outside w h_w_mem_t
      simp only [hc] at this
      simp only [h_w_eval_one w h_w_mem_t, Real.log_one, this, sub_zero])]
  have hK : ∑ᶠ w, Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) = ∑ w ∈ T, Real.log (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_w_mem_t
      exact hw (by simp only [h_trivial_outside w h_w_mem_t, Real.log_one]))
  have hC : ∑ᶠ w, c w = ∑ w ∈ T, c w :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_w_mem_t
      exact hw (h_c_zero_outside w h_w_mem_t))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
  rw [Finset.sum_add_distrib] at hA
  rw [hH, hS, hK, hC]
  linarith

private theorem finite_place_mk_lt_iff_valuation_lt_finite_place_norm_bounds_2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

open Classical in
theorem omega_as_finite_place_sum (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) :
    ω.restricted_log_height_good_points_derivations z = ∑ᶠ w : FinitePlace F,
      if ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold gluing_data_structure_derivation_height_main.restricted_log_height_good_points_derivations
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∀ o, ω.Λ o = ∅ → ∃ j, (E w).valuation F (z o) < (E w).valuation F (z j)) ↔
      ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) := by
    refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun j => ?_
    rw [← finite_place_mk_lt_iff_valuation_lt_finite_place_norm_bounds_2, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem restricted_sum_le_omega (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_cross_block : z o = 1) (ho : ω.Λ o = ∅)
    (P : FinitePlace F → Prop) (hP : ∀ w, P w → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)) :
    ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ω.restricted_log_height_good_points_derivations z := by
  have log_bound_4 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have h_det_norm_lower_bound : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)} ⊆
      ⋃ l, {w : FinitePlace F | 1 < w (z l)} := fun w hw => by
    obtain ⟨l, hl⟩ := hw o ho
    rw [h_cross_block, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have finite_places_set : (⋃ l, {w : FinitePlace F | 1 < w (z l)}).Finite := by
    refine Set.finite_iUnion fun l => ?_
    by_cases hl : z l = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z l) := hw
      rw [hl, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
  have support_finite_place : (Function.support fun w : FinitePlace F =>
      if ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    finite_places_set.subset fun w hw => h_det_norm_lower_bound (by
      by_contra h
      exact hw (if_neg h))
  have support_finite_6 : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    finite_places_set.subset fun w hw => h_det_norm_lower_bound (by
      by_contra h
      refine hw (if_neg fun sup_tangent_det_pos => h (hP w sup_tangent_det_pos)))
  rw [omega_as_finite_place_sum]
  refine finsum_le_finsum support_finite_6 support_finite_place fun w => ?_
  by_cases sup_tangent_det_pos : P w
  · rw [if_pos sup_tangent_det_pos, if_pos (hP w sup_tangent_det_pos)]
  · rw [if_neg sup_tangent_det_pos]
    split_ifs
    · exact log_bound_4 w
    · exact le_rfl

end valuation_height_bounds_3.derivation_height_main.schmidt_bunnell_jacobian
