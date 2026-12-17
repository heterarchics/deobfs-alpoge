import Proofs.system_transfer_height

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
open Finset NumberField Height Module elimination_height_bounds V V.height_bound_system V.height_bound_system.log_height_formula

theorem combine_infinite_finite_bounds_valuation_height_bounds_10_2 : combine_infinite_finite_bounds_valuation_height_bounds_10_3 := by
  intro h_intro_27 h_finite_set S Λ lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v hΛ h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => h_intro_27 S Λ lead hl F x v h hN hΛ w
  have hfin := fun w : FinitePlace F => h_finite_set S Λ lead hl F x v h hN hΛ w
  choose a ha hab using hinf
  choose b hb hbu h_place_height using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  set m : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} → F :=
    fun p => weighted_minor_determinant Λ x v p.1.1 p.1.2 with hm
  have h_house_bound_m : log_height_of_weighted_minor S Λ x v = logHeight m := rfl
  obtain ⟨T1, analytic_approx⟩ := exists_finite_set_trivial_place x
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := exists_finite_set_trivial_place m
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := exists_finite_set_trivial_place (fun k : S.Frame => S.frame_determinant_system_frame lead x v k)
  set T := T1 ∪ iterated_tower_bounds ∪ approximation_hypotheses_valuation_definitions with hT
  have not_in_t1 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have not_in_iterated_tower : ∀ w ∉ T, w ∉ iterated_tower_bounds := fun w hw h2 => hw (by simp [hT, h2])
  have h_not_in_triple : ∀ w ∉ T, w ∉ approximation_hypotheses_valuation_definitions := fun w hw h3 => hw (by simp [hT, h3])
  have fiber_product_construction : m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ = 1 := by
    have boolean_component_weight := h.2.2.1
    have det_bound_divisibility : (Matrix.of fun s t => v s (Sum.inl t)).det = 1 := by
      convert Matrix.det_one (n := S.σ) (R := F)
      ext s t
      simp [boolean_component_weight, Matrix.one_apply]
    show weighted_minor_determinant Λ x v Sum.inl Sum.inl = 1
    rw [weighted_minor_determinant, det_bound_divisibility, one_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht
    · exact div_self (hΛ _ ht)
    · rfl
  have hnone : ∀ w ∉ T, ¬ ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l') := by
    rintro w hw ⟨l, h_witness_24, l', -, hlt⟩
    rw [analytic_approx w (not_in_t1 w hw) l (hΛ l h_witness_24)] at hlt
    by_cases h0 : x l' = 0
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le_one)
    · rw [analytic_approx w (not_in_t1 w hw) l' h0] at hlt
      exact lt_irrefl _ hlt
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set index_set_from_subset : InfinitePlace F → ℝ := fun w => Real.log (w (S.frame_determinant_system_frame lead x v (a w))) with h_index_set_def
  set log_frame_det : FinitePlace F → ℝ := fun w => Real.log (w (S.frame_determinant_system_frame lead x v (b w))) with j_eq_formula
  set ind : FinitePlace F → ℝ := fun w => @ite _ (∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1) (Classical.propDecidable _)
    (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hind
  set complexity_card_filter : FinitePlace F → ℝ := fun w => @ite _ (∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l'))
    (Classical.propDecidable _) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with fiber_count_indexed
  have hH : logHeight m = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    logHeight_formula m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ fiber_product_construction T fun w hw i hi => iterated_tower_bounds_2 w (not_in_iterated_tower w hw) i hi
  have hB : ∀ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    logHeight_formula (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => analytic_approx w (not_in_t1 w hw) l hl'
  have hF : height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * index_set_from_subset w + ∑ w ∈ T, (log_frame_det w - ind w) := by
    rw [height_sum_diophantine_approximation_framework_2_2]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_w_mem_t
    apply hw
    have hu : ¬ ∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1 := fun hu => hnone w h_w_mem_t (hbu w hu)
    simp only [hu, ↓reduceIte, sub_zero]
    rw [implies_chain_step w (h_not_in_triple w h_w_mem_t) (b w) (hb w).1, Real.log_one]
  have hC : defect_sum_over_finite_places S.β Λ x = ∑ w ∈ T, complexity_card_filter w := by
    rw [defect_sum_over_finite_places]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_w_mem_t
    apply hw
    simp only [hnone w h_w_mem_t, ↓reduceIte]
  have hvb : ∀ w : InfinitePlace F, P w ≤ index_set_from_subset w + ∑ s, M s w + c0 := by
    intro w
    have h_pos : 0 < w (S.frame_determinant_system_frame lead x v (a w)) := w.1.pos (ha w).1
    have m_pos_x : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hq_inv : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => m_pos_x s
    have hle : (⨆ J, w (m J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v (a w))) :=
      Real.iSup_le (fun J => hab w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have nonvanishing_log_representation := Real.log_le_log hq_inv hle
    rw [Real.log_mul hK.ne' (mul_pos H_product_rule h_pos).ne', Real.log_mul H_product_rule.ne' h_pos.ne',
      Real.log_prod (fun s _ => (m_pos_x s).ne'), ← mul_pow, Real.log_pow] at nonvanishing_log_representation
    simp only [hP, h_index_set_def, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ log_frame_det w + ∑ s, M' s w := by
    intro w
    have h_pos : 0 < w (S.frame_determinant_system_frame lead x v (b w)) := w.1.pos (hb w).1
    have m_pos_x : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hq_inv : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => m_pos_x s
    have hle : (⨆ J, w (m J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v (b w)) :=
      Real.iSup_le (fun J => h_place_height w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have nonvanishing_log_representation := Real.log_le_log hq_inv hle
    rw [Real.log_mul H_product_rule.ne' h_pos.ne', Real.log_prod (fun s _ => (m_pos_x s).ne')] at nonvanishing_log_representation
    simp only [hP', j_eq_formula, hM']
    linarith
  have hic : ∀ w, ind w ≤ complexity_card_filter w := by
    intro w
    simp only [hind, fiber_count_indexed]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hbu w h1) h2
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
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
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (log_frame_det w - ind w) + ∑ s, ∑ w ∈ T, M' s w + ∑ w ∈ T, complexity_card_filter w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, ((log_frame_det w - ind w) + ∑ s, M' s w + complexity_card_filter w) :=
        Finset.sum_le_sum fun w _ => by linarith [hwb w, hic w]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have eval_rename_sum_inr_eq_aeval_map : ∑ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [h_house_bound_m, hH, hF, eval_rename_sum_inr_eq_aeval_map, hC]
  linarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
