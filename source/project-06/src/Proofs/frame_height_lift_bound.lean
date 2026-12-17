module
public import Proofs.height_bound_conjecture_2
public import Proofs.height_bound_frames

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open Finset NumberField Height Module bounded_height_framework.V.height_bound_system System elimination_height_bounds log_height_formula place_height_bound
open Fintype (card)

private theorem existence_of_frames_with_height_bound (S : System) (lead : S.B → S.σ) (hl : S.lead_is_section lead) (F : Type) [Field F]
    [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.wellformedness_conditions x v) (hN : S.is_normalized_x lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frame_determinant_system_frame lead x v (a w) ≠ 0) ∧ (∀ w, S.frame_determinant_system_frame lead x v (b w) ≠ 0) ∧
      logHeight (S.tangent_determinant v) ≤ height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b +
        ∑ s, log_height_by_label S.β x (S.β (.inl s)) +
          Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => infinite_place_height_bound_place_height_bound S h hl hN w
  have hfin := fun w : FinitePlace F => finite_place_height_bound_place_height_bound S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu h_place_height using hfin
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, analytic_approx⟩ := exists_finite_set_trivial_place x
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := exists_finite_set_trivial_place (S.tangent_determinant v)
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := exists_finite_set_trivial_place (fun k : S.Frame => S.frame_determinant_system_frame lead x v k)
  set T := T1 ∪ iterated_tower_bounds ∪ approximation_hypotheses_valuation_definitions with hT
  have not_in_t1 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have not_in_iterated_tower : ∀ w ∉ T, w ∉ iterated_tower_bounds := fun w hw h2 => hw (by simp [hT, h2])
  have h_not_in_triple : ∀ w ∉ T, w ∉ approximation_hypotheses_valuation_definitions := fun w hw h3 => hw (by simp [hT, h3])
  have fiber_product_construction : S.tangent_determinant v ⟨Sum.inl, rfl⟩ = 1 := by
    have boolean_component_weight := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [boolean_component_weight, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.tangent_determinant v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.tangent_determinant v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set index_set_from_subset : InfinitePlace F → ℝ := fun w => Real.log (w (S.frame_determinant_system_frame lead x v (a w))) with h_index_set_def
  set log_frame_det : FinitePlace F → ℝ := fun w => Real.log (w (S.frame_determinant_system_frame lead x v (b w))) with j_eq_formula
  have hH : logHeight (S.tangent_determinant v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    logHeight_formula (S.tangent_determinant v) ⟨Sum.inl, rfl⟩ fiber_product_construction T fun w hw i hi => iterated_tower_bounds_2 w (not_in_iterated_tower w hw) i hi
  have hB : ∀ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    logHeight_formula (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => analytic_approx w (not_in_t1 w hw) l hl'
  have hF : height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * index_set_from_subset w + ∑ w ∈ T, log_frame_det w := by
    rw [height_sum_diophantine_approximation_framework_2_2]
    congr 1
    refine (finsum_congr (g := log_frame_det) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.frame_ratio lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, j_eq_formula]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_w_mem_t
    apply hw
    show Real.log (w (S.frame_determinant_system_frame lead x v (b w))) = 0
    rw [implies_chain_step w (h_not_in_triple w h_w_mem_t) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ index_set_from_subset w + ∑ s, M s w + c0 := by
    intro w
    have h_pos : 0 < w (S.frame_determinant_system_frame lead x v (a w)) := w.1.pos (ha w).1
    have m_pos_x : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hq_inv : 0 < ⨆ J, w (S.tangent_determinant v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => m_pos_x s
    have hle : (⨆ J, w (S.tangent_determinant v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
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
    have hq_inv : 0 < ⨆ J, w (S.tangent_determinant v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => m_pos_x s
    have hle : (⨆ J, w (S.tangent_determinant v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v (b w)) :=
      Real.iSup_le (h_place_height w) (by positivity)
    have nonvanishing_log_representation := Real.log_le_log hq_inv hle
    rw [Real.log_mul H_product_rule.ne' h_pos.ne', Real.log_prod (fun s _ => (m_pos_x s).ne')] at nonvanishing_log_representation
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
  have eval_rename_sum_inr_eq_aeval_map : ∑ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, eval_rename_sum_inr_eq_aeval_map]
  linarith

private theorem k_times_k_plus_one_times_three_le_n_plus_two_pow {k n : ℕ} (hk : k ≤ n) : k * ((k + 1) * 3) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hk]
  have h3 : n + 2 ≤ (n + 2) ^ n := Nat.le_self_pow hn.ne' _
  have hp : (n + 2) ^ (n + 2) = (n + 2) ^ n * (n + 2) ^ 2 := pow_add _ _ _
  have degree_le_x : k * ((k + 1) * 3) ≤ n * ((n + 1) * 3) := Nat.mul_le_mul hk (Nat.mul_le_mul_right _ (by omega))
  rw [hp]
  nlinarith

private theorem k_log_bound_by_lift {G G' : ℕ → ℕ} (hG : Lift G G') (k n : ℕ) (hk : k ≤ n) :
    (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ G' n := by
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  have is_match_at : G n ≤ G^[99] n := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 98 (G n)
  have logHeight_nat_bound : k * ((k + 1) * 3) ≤ G' n := ((k_times_k_plus_one_times_three_le_n_plus_two_pow hk).trans (hG.1.2 n)).trans (is_match_at.trans (hG.2 n))
  have nonvanishing_log_representation : Real.log (((k : ℝ) + 1) * 3) ≤ ((k : ℝ) + 1) * 3 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ (k : ℝ) * (((k : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
    _ ≤ G' n := by exact_mod_cast logHeight_nat_bound

theorem lift_implication_chain_step_three : implication_chain_step_3 := by
  intro G G' hG S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := existence_of_frames_with_height_bound S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  have hc := k_log_bound_by_lift hG (card S.σ) (card (S.σ ⊕ S.ν)) (by rw [Fintype.card_sum]; omega)
  gcongr

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
