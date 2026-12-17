module
public import Proofs.derivative_height_bound
public import Proofs.height_bound_frames

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open Finset NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain bounded_height_framework.V.height_bound_system elimination_height_bounds System
  log_height_formula place_height_bound

private theorem height_bound_with_frames_number_field_approximation_and_witt_vectors (S : System) (lead : S.B → S.σ) (hl : S.lead_is_section lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.wellformedness_conditions x v) (hN : S.is_normalized_x lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frame_determinant_system_frame lead x v (a w) ≠ 0) ∧ (∀ w, S.frame_determinant_system_frame lead x v (b w) ≠ 0) ∧
      logHeight (S.tangent_determinant v) ≤ height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b +
        ∑ s, log_height_by_label S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => infinite_place_height_bound_place_height_bound S h hl hN w
  choose b hb hbu h_place_height using fun w : FinitePlace F => finite_place_height_bound_place_height_bound S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, analytic_approx⟩ := exists_finite_set_trivial_place x
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := exists_finite_set_trivial_place (S.tangent_determinant v)
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := exists_finite_set_trivial_place (fun k : S.Frame => S.frame_determinant_system_frame lead x v k)
  set T := T1 ∪ iterated_tower_bounds ∪ approximation_hypotheses_valuation_definitions with hT
  have not_in_t1 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have not_in_iterated_tower : ∀ w ∉ T, w ∉ iterated_tower_bounds := fun w hw h2 => hw (by simp [hT, h2])
  have h_not_in_triple : ∀ w ∉ T, w ∉ approximation_hypotheses_valuation_definitions := fun w hw h3 => hw (by simp [hT, h3])
  have fiber_product_construction : S.tangent_determinant v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.tangent_determinant v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.tangent_determinant v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set index_set_from_subset : InfinitePlace F → ℝ := fun w => Real.log (w (S.frame_determinant_system_frame lead x v (a w))) with h_index_set_def
  set log_frame_det : FinitePlace F → ℝ := fun w => Real.log (w (S.frame_determinant_system_frame lead x v (b w))) with j_eq_formula
  have hH : logHeight (S.tangent_determinant v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    logHeight_formula (S.tangent_determinant v) ⟨Sum.inl, rfl⟩ fiber_product_construction T fun w hw i hi => iterated_tower_bounds_2 w (not_in_iterated_tower w hw) i hi
  have hB : ∀ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    logHeight_formula (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => analytic_approx w (not_in_t1 w hw) l hl'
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
    dsimp only
    rw [implies_chain_step w (h_not_in_triple w h_w_mem_t) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ index_set_from_subset w + ∑ s, M s w + c0 := by
    intro w
    have h_pos : 0 < w (S.frame_determinant_system_frame lead x v (a w)) := w.1.pos (ha w).1
    have h_sup_w_pos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have sup_tangent_det_pos : 0 < ⨆ J, w (S.tangent_determinant v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_sup_w_pos s
    have hle : (⨆ J, w (S.tangent_determinant v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have nonvanishing_log_representation := Real.log_le_log sup_tangent_det_pos hle
    rw [Real.log_mul hK.ne' (mul_pos H_product_rule h_pos).ne', Real.log_mul H_product_rule.ne' h_pos.ne',
      Real.log_prod (fun s _ => (h_sup_w_pos s).ne'), ← mul_pow, Real.log_pow] at nonvanishing_log_representation
    simp only [hP, h_index_set_def, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ log_frame_det w + ∑ s, M' s w := by
    intro w
    have h_pos : 0 < w (S.frame_determinant_system_frame lead x v (b w)) := w.1.pos (hb w).1
    have h_sup_w_pos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have sup_tangent_det_pos : 0 < ⨆ J, w (S.tangent_determinant v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [fiber_product_construction, map_one]))
    have H_product_rule : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_sup_w_pos s
    have hle : (⨆ J, w (S.tangent_determinant v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v (b w)) :=
      Real.iSup_le (h_place_height w) (by positivity)
    have nonvanishing_log_representation := Real.log_le_log sup_tangent_det_pos hle
    rw [Real.log_mul H_product_rule.ne' h_pos.ne', Real.log_prod (fun s _ => (h_sup_w_pos s).ne')] at nonvanishing_log_representation
    simp only [hP', j_eq_formula, hM']
    linarith
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * index_set_from_subset w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * index_set_from_subset w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          h_nonzero_conductor, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, log_frame_det w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (log_frame_det w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have eval_rename_sum_inr_eq_aeval_map : ∑ s, log_height_by_label S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, eval_rename_sum_inr_eq_aeval_map]
  linarith

private theorem card_log_bound_number_field_approximation_and_witt_vectors {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have fiber_product_construction : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have h_sub_ne_zero : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le fiber_product_construction 8 (G m)).trans (h_sub_ne_zero ▸ hS.2 m)
  have house_pow_le_pow_house : n * ((n + 1) * 3) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have reduction_coordinate_height_dichotomy : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans reduction_coordinate_height_dichotomy))
  have nonvanishing_log_representation : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (house_pow_le_pow_house.trans (hS.1.2 m)).trans hG

theorem auxiliary_polynomial_vanishing_from_height_bound : induction_scheme_wrapper_number_field_approximation_and_witt_vectors system_height_bound_height_bound_implication_chain := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := height_bound_with_frames_number_field_approximation_and_witt_vectors S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact card_log_bound_number_field_approximation_and_witt_vectors hS S.σ S.ν

end bounded_height_framework.V.four_distinct_indices
