module
public import Proofs.place_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.log_height_formula
open Finset NumberField Height Module

theorem exists_finite_set_trivial_place {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra kernel_nonzero
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi kernel_nonzero

theorem logHeight_formula {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra h_w_mem_t
      exact hw (hout w h_w_mem_t))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.log_height_formula

namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
open Finset NumberField Height Module System elimination_height_bounds log_height_formula place_height_bound_2

theorem height_bound_with_frames_holds : height_bound_with_frames_height_bound_system := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => infinite_place_height_bound_place_height_bound S h hl hN w
  have hfin := fun w : FinitePlace F => finite_place_height_bound_place_height_bound S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu h_place_height_2 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨T1, analytic_approx⟩ := exists_finite_set_trivial_place x
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := exists_finite_set_trivial_place (S.tangent_determinant v)
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := exists_finite_set_trivial_place (fun k : S.Frame => S.regulator_determinant lead x v k)
  set T := T1 ∪ iterated_tower_bounds ∪ approximation_hypotheses_valuation_definitions with hT
  have not_in_t1 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have not_in_iterated_tower : ∀ w ∉ T, w ∉ iterated_tower_bounds := fun w hw h2 => hw (by simp [hT, h2])
  have h_not_in_triple : ∀ w ∉ T, w ∉ approximation_hypotheses_valuation_definitions := fun w hw h3 => hw (by simp [hT, h3])
  have fiber_product_construction : S.tangent_determinant v ⟨Sum.inl, rfl⟩ = 1 := by
    have frame_derivative_formula := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [frame_derivative_formula, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.tangent_determinant v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.tangent_determinant v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set index_set_from_subset : InfinitePlace F → ℝ := fun w => Real.log (w (S.regulator_determinant lead x v (a w))) with h_index_set_def
  set log_frame_det : FinitePlace F → ℝ := fun w => Real.log (w (S.regulator_determinant lead x v (b w))) with j_eq_formula
  have hH : logHeight (S.tangent_determinant v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    logHeight_formula (S.tangent_determinant v) ⟨Sum.inl, rfl⟩ fiber_product_construction T fun w hw i hi => iterated_tower_bounds_2 w (not_in_iterated_tower w hw) i hi
  have hB : ∀ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    logHeight_formula (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => analytic_approx w (not_in_t1 w hw) l hl'
  have hF : height_sum_diophantine_approximation_framework_2_2 (S.regulator_determinant lead x v) (S.frame_ratio lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * index_set_from_subset w + ∑ w ∈ T, log_frame_det w := by
    rw [height_sum_diophantine_approximation_framework_2_2]
    congr 1
    refine (finsum_congr (g := log_frame_det) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.frame_ratio lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      rw [if_neg hn, sub_zero, j_eq_formula]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_w_mem_t
    apply hw
    simp only [j_eq_formula]
    rw [implies_chain_step w (h_not_in_triple w h_w_mem_t) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ index_set_from_subset w + ∑ s, M s w + c0 := by
    intro w
    have h_pos_2 : 0 < w (S.regulator_determinant lead x v (a w)) := w.1.pos (ha w).1
    have m_pos_x : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hq_inv : 0 < ⨆ J, w (S.tangent_determinant v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => m_pos_x s
    have hle : (⨆ J, w (S.tangent_determinant v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.regulator_determinant lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have nonvanishing_log_representation := Real.log_le_log hq_inv hle
    rw [Real.log_mul hK.ne' (mul_pos H_product_rule h_pos_2).ne', Real.log_mul H_product_rule.ne' h_pos_2.ne',
      Real.log_prod (fun s _ => (m_pos_x s).ne'), ← mul_pow, Real.log_pow] at nonvanishing_log_representation
    simp only [hP, h_index_set_def, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ log_frame_det w + ∑ s, M' s w := by
    intro w
    have h_pos_2 : 0 < w (S.regulator_determinant lead x v (b w)) := w.1.pos (hb w).1
    have m_pos_x : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hq_inv : 0 < ⨆ J, w (S.tangent_determinant v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => m_pos_x s
    have hle : (⨆ J, w (S.tangent_determinant v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.regulator_determinant lead x v (b w)) :=
      Real.iSup_le (h_place_height_2 w) (by positivity)
    have nonvanishing_log_representation := Real.log_le_log hq_inv hle
    rw [Real.log_mul H_product_rule.ne' h_pos_2.ne', Real.log_prod (fun s _ => (m_pos_x s).ne')] at nonvanishing_log_representation
    simp only [hP', j_eq_formula, hM']
    linarith
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * index_set_from_subset w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * index_set_from_subset w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, h_nonzero_conductor,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, log_frame_det w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (log_frame_det w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have eval_one_neg_three_sum_twelve : ∑ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, eval_one_neg_three_sum_twelve]
  linarith

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
