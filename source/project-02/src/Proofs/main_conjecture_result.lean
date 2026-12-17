import Proofs.par_subring_membership

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem main_result_130 : prop_j_implication := by
  intro G h_cond_3 h_analytic_on_ball main_result_instance_witt_vector_weight_filtration L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  let A := M.ring hC β
  have hx : M.par β ∈ A := (hM.par β).1
  have hy : M.par (S.H_dominates_image β) ∈ A := (M.mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation hC β).mpr (M.module_map_invariance β ▸ (hM.par _).1)
  have card_le_pow_self : ∀ e, b.1 e ≤ 1 → algebraMap Ω F e ∈ A := fun e => M.alg_map_mem_valuation_ideal hC hV β
  obtain ⟨is_match_at, val⟩ := main_result_instance_witt_vector_weight_filtration L Ω F t hB X b S M hM β
  have le : ∀ x, M.Over x β → ∀ f ∈ A, b.1 (x.val f) ≤ 1 := fun x hx f hf => by
    simpa using b.1.map_add_le ((val f hf).2 x hx).le (b.b_algebraMap_le_one (β.2.val (M.red β.1 f)))
  have step : ∀ x, M.Over x β → ∀ (N : ℕ), ∀ a ∈ A, ∃ e, b.1 e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, ∃ d, ∃ u ∈ A,
      b.1 d ≤ max (b.1 (x.val (M.par β))) (b.1 (x.val (M.par (S.H_dominates_image β)))) ^ N ∧
      a = algebraMap Ω F e + M.par β * a' + M.par (S.H_dominates_image β) * a'' + algebraMap Ω F d * u := by
    intro x h N a ha
    have vec_mul_matrix_col_expansion := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hf.1 x h) (hg.1 x h)
    have va := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hf.1 x h) (hg.1 x h)
    have pi_coding := x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
    induction N with
    | zero => exact ⟨0, by simp, 0, A.zero_mem, 0, A.zero_mem, 1, a, ha, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨e, he, a', h1, a'', h2, d, v, frame_derivative_formula, hd, rfl⟩ := ih
      have d1 := hd.trans (pow_le_one' (max_le (le x h _ hx) (le x h _ hy)) N)
      have c1 := card_le_pow_self _ (le x h v frame_derivative_formula)
      obtain ⟨n, r, c, c', u, hr, hc, hu, e1⟩ := h_analytic_on_ball L Ω F t hB X b S M hM β _ (A.sub_mem frame_derivative_formula c1)
      obtain ⟨p, hp, q, hq, e2⟩ := par_subring_membership hC hM β n hc A hx hy card_le_pow_self
      rw [e2, ← Algebra.algebraMap_eq_smul_one] at e1
      have s1 := A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)
      have eval_one_neg_three_sum_twelve := congrArg x.val e1
      rw [x.val_subtraction hC (frame_derivative_formula.1 x h) (c1.1 x h), pi_coding, sub_self, vec_mul_matrix_col_expansion _ (A.add_mem (card_le_pow_self r hr) s1) _ hu.one_relation_implies_mem,
        va _ (card_le_pow_self r hr) _ s1, va _ (A.mul_mem hx hp) _ (A.mul_mem hy hq), vec_mul_matrix_col_expansion _ hx _ hp, vec_mul_matrix_col_expansion _ hy _ hq, pi_coding,
        zero_eq_mul, add_eq_zero_iff_eq_neg] at eval_one_neg_three_sum_twelve
      refine ⟨e + d * x.val v, b.1.map_add_le he (map_mul b.1 _ _ ▸ mul_le_one' d1 (le x h v frame_derivative_formula)), _,
        A.add_mem h1 (A.mul_mem (card_le_pow_self d d1) (A.mul_mem hp hu.one_relation_implies_mem)), _,
        A.add_mem h2 (A.mul_mem (card_le_pow_self d d1) (A.mul_mem hq hu.one_relation_implies_mem)), d * r, u, hu.one_relation_implies_mem, ?_, ?_⟩
      · rw [map_mul, pow_succ, eval_one_neg_three_sum_twelve.resolve_right fun h0 => by simpa [h0] using (hu.1 x h).2, Valuation.map_neg]
        exact mul_le_mul' hd (b.1.map_add_le
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h p hp)).trans (le_max_left _ _))
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h q hq)).trans (le_max_right _ _)))
      · rw [map_add, map_mul, map_mul]
        linear_combination algebraMap Ω F d * e1
  refine ⟨⟨A, rfl⟩, fun a ha => ?_⟩
  by_cases hβ : β ∈ S.count_in_N
  · obtain ⟨x, h⟩ := is_match_at
    obtain ⟨c, c0, -, hxy⟩ := (hM.par β).2.2 hβ
    have cp : 0 < b.1 c := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one cp (max_lt ((h_cond_3 L Ω F t hB X b S M hM β).1 x h).1.1
      ((h_cond_3 L Ω F t hB X b S M hM _).1 x (M.over_iff_conjugation_over.mpr h)).1.1)
    obtain ⟨e, he, a', h1, a'', h2, d, u, hu, hd, rfl⟩ := step x h N a ha
    refine ⟨e, he, a', h1, _, A.add_mem h2 (A.mul_mem hx (A.mul_mem (card_le_pow_self (d / c) ?_) hu)), ?_⟩
    · rw [map_div₀, div_le_one₀ cp]
      exact hd.trans hN.le
    · rw [← mul_div_cancel₀ d c0, map_mul, mul_div_cancel₀ d c0, ← hxy]
      ring
  · obtain ⟨x, ⟨h, h0⟩, -⟩ := (h_cond_3 L Ω F t hB X b S M hM β).2.1 0 ⟨by simp, fun h => (hβ h).elim⟩
    obtain ⟨e, he, a', h1, a'', h2, d, u, -, hd, rfl⟩ := step x h 1 a ha
    rw [S.not_mem_ramification_iff_fixed.mp hβ, h0] at hd
    exact ⟨e, he, a', h1, a'', h2, by simp [show d = 0 by simpa using hd]⟩

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
