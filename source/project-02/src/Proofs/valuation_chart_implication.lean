import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem main_implication_chain_instance_valuation_chart_existence : valuation_implication_chain_f := by
  intro G K W hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS β hβ η hη
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  have n1 := (Finset.mem_filter.mp hβ).1
  obtain ⟨S', M', h', β', shift_two_2, frame_derivative_formula, ho, l1, q_times_H1_times_exp_le_H1_pi⟩ := hL L Ω F t hB X b S M hM.pre hS β hβ η hη
  obtain ⟨mem_valuation_subring_2, x1, C0prime_lower_bound⟩ := h'.par β'
  obtain ⟨c0, g_leq_g_g, indicator_divisor_bounds, hxy⟩ := C0prime_lower_bound shift_two_2
  obtain ⟨c, rfl⟩ := hB.exists_rational_root c0 two_pos
  have hc : c ≠ 0 := fun h => g_leq_g_g (by simp [h])
  have tuple_x : b.1 c ≠ 0 := (map_ne_zero _).mpr hc
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have v1 := (K.coord L Ω F t hB X b S' M' h' β').2.2.1
  have v2 : M'.v (S'.H_dominates_image β').1 (M'.par β') = b.1 c ^ 2 := by
    rw [← map_pow, ← h'.ext (S'.H_dominates_image β').1, ← hxy, map_mul, (K.coord L Ω F t hB X b S' M' h' _).2.2.1, mul_one]
  have c1 : b.1 c < 1 := by rwa [map_pow, pow_lt_one_iff two_ne_zero] at indicator_divisor_bounds
  have len : M'.edge_length β' = 2 * neg_log (b.1 c) := by rw [reduction_problem_data.edge_length, v2, log_pow_nonneg, Nat.cast_two]
  have mid : M'.approx_condition_D b.1 β' c := ⟨c1, fun _ => by
    rw [v2, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr tuple_x) c1⟩
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S' M' h' β' c hc mid
  have gen : M'.gen X β' = M'.par β' / X.D (M'.par β') := by rw [reduction_problem_data.gen, if_pos shift_two_2]
  refine ⟨m, _, _, c, M'.ring hC β', ⟨hc, c1, len ▸ l1, len ▸ q_times_H1_times_exp_le_H1_pi⟩, hxy, hm.1, hm.2,
    (K.split L Ω F t hB X b S' M' h' β').2, fun f => ?_, (G.val_ev_dominated_by_const L Ω F t hB b m _ hm.1).2.2.1, fun n hn q hq h1 => ?_⟩
  · have h := ((K.valuation_implication L Ω F t hB X b).1 m _ hm.1).2 f
    have e : X.D (M'.par β' / algebraMap Ω F c) = X.D (M'.par β') / algebraMap Ω F c := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, ← Algebra.smul_def, X.D.map_smul]
    rw [← one_mul (m (_ / _)), ← hm.1.unit_determinant, ← map_mul, e] at h
    convert h using 2
    field_simp
  obtain ⟨r1, r2, real_inequality_convexity, -⟩ := W.gen_val_props L Ω F t hB X b S' M' h' β' n q
  have le : ∀ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), good_model b.1 M → ∀ i, M.minimal_bound_implies_main X n i q ≤ 1 := fun S M h i =>
    (Finset.le_sup (f := fun i => M.minimal_bound_implies_main X n i q) (Finset.mem_univ i)).trans
      ((W.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M h n (by omega) q hq).2.ge.trans h1)
  rw [gen] at r1 r2 real_inequality_convexity
  have unit_submodule : q * (M'.par β' / X.D (M'.par β')) ^ n ∈ M'.computable_with_exp_bound β' := by
    refine ⟨fun x hx => ?_, r1 ▸ le S' M' h' _, r2 ▸ le S' M' h' _⟩
    by_cases h0 : q = 0
    · exact .inl (by rw [h0, zero_mul])
    · have := ((hC.valuation_ring_membership _ _ _ q).mp hq x).resolve_left h0
      refine .inr ?_
      rw [real_inequality_convexity h0 x hx]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at this
      omega
  refine ⟨unit_submodule, fun h0 => ?_⟩
  rw [frame_derivative_formula] at v1
  rw [ho] at x1
  have q_bracket_bound : M.v β.1 (q / X.D (M.z β.1) ^ n) = 1 := (hV.red_ne_zero_iff_val_eq_one (le S M hM.pre β.1)).mpr h0
  obtain ⟨t1, -, z0⟩ := K.vertex L Ω F t hB X b S M hM.pre β.1
  have d1 : M.v β.1 (X.D (M'.par β') / X.D (M.z β.1)) = 1 := by
    rw [map_div₀, (t1 _ v1.le fun l h => ?_).2, div_self ((map_ne_zero _).mpr z0)]
    by_cases hl : l = 0
    · exact (hV.red_ne_zero_iff_val_eq_one v1.le).mp v1 (by rw [h, hl, map_zero])
    · rw [h, hC.trivial_on_base _ _ _ l hl] at x1
      exact zero_ne_one x1
  have d2 := K.derivative_reduction L Ω F t hB X b S M hM.pre β.1 _ v1.le
  rw [reduction_problem_data.scaled_reduction, zpow_one] at d2
  have g1 : M.v β.1 (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) = 1 := by rw [map_div₀, v1, d1, div_one]
  have e : q * (M'.par β' / X.D (M'.par β')) ^ n =
      q / X.D (M.z β.1) ^ n * (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_zpow]
    field_simp
  have g2 : M.v β.1 ((M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n) = 1 := by rw [map_zpow₀, g1, one_zpow]
  have a1 : M'.v β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n) = 1 := by rw [frame_derivative_formula, e, map_mul, q_bracket_bound, g2, one_mul]
  have a2 := (K.slope_bound_cond L Ω F t hB X b S' M' h' β' shift_two_2 _ unit_submodule.1 a1).2 c m mid hm
  have a3 := ((K.fill L Ω F t hB X b S' M' h').value β' _ unit_submodule).1.resolve_left ((h'.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one a1.le).mp a1)
  obtain ⟨s1, s2⟩ := (K.skel L S).2.2.1 β
  have a_le_t_minus_invR_times_J_with_Q : β'.2.to_fin_conversion (M'.red β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n)) =
      β.2.to_fin_conversion (M.scaled_reduction X n q β.1 * S.gen β ^ n) := by
    have u := (hV.red_ne_zero_iff_val_eq_one g1.le).mp g1
    rw [ho, e, hV.cast_zmod_mul _ _ _ q_bracket_bound.le g2.le, hV.valuation_pow_unit g1, hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ h0 (zpow_ne_zero _ s1),
      hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ (M.red β.1 _) _ h0 (zpow_ne_zero _ u), β.2.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio u, β.2.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio s1,
      hV.red_div v1.le d1, β.2.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one v1.le).mp v1) ((hV.red_ne_zero_iff_val_eq_one d1.le).mp d1), d2,
      s2, (K.skel L S).2.1, if_pos n1, hC.frame_k_formula _ _ _ _ _ x1, x1, reduction_problem_data.scaled_reduction]
    ring
  rw [a_le_t_minus_invR_times_J_with_Q] at a2 a3
  exact a2.trans (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast a3))

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
