import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem germ_decomposition_main_result : germ_decomposition_implication := by
  intro hC hK hD L Ω F _ _ _ _ _ _ b S V hb hV β hβ C g g' a ha a' ha' one_le_I1 s2 three_le_two_pow_I1 s1 r hr
  have k := hK L Ω F b S V hb hV
  have valuation_subalgebra_aeval : V.red β.1 a ≠ 0 := fun h0 => by rw [h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at one_le_I1; exact zero_ne_one one_le_I1
  have ra' : V.red (S.H_dominates_image β).1 a' ≠ 0 := fun h0 => by rw [h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at three_le_two_pow_I1; exact zero_ne_one three_le_two_pow_I1
  have hu : a + a' ∈ V.Loc β C := (loc_is_subring V hC β C).add_mem ha ha'
  have e1 : V.red β.1 (a + a') = V.red β.1 a := by
    rw [hV.cast_zmod_add _ _ _ ha.2.1 ha'.2.1, (hV.extend_valuation_zero _ _ s1.le).2 s1, add_zero]
  have e2 : V.red (S.H_dominates_image β).1 (a + a') = V.red (S.H_dominates_image β).1 a' := by
    rw [hV.cast_zmod_add _ _ _ ha.2.2 ha'.2.2, (hV.extend_valuation_zero _ _ s2.le).2 s2, zero_add]
  have u1 := (hV.red_ne_zero_iff_val_eq_one hu.2.1).2 (e1 ▸ valuation_subalgebra_aeval)
  have primrec_snd_unpair := (hV.red_ne_zero_iff_val_eq_one hu.2.2).2 (e2 ▸ ra')
  have u0 : a + a' ≠ 0 := fun h => by simp [h] at u1
  have hs := g.slope _ u0
  rw [if_pos hβ, k.eq_adjoined_ideal_of_homogeneous_agreement β _ 1 (by simpa using u1), k.eq_adjoined_ideal_of_homogeneous_agreement (S.H_dominates_image β) _ 1 (by simpa using primrec_snd_unpair), one_smul, e1, e2, one_le_I1,
    three_le_two_pow_I1] at hs
  obtain ⟨c, c0, hc⟩ := hD Ω F C (a + a') 2 ![r, 1, a] u0 (fun x hx => ⟨hu.1 x hx, fun j => by
    fin_cases j
    exacts [hr.1 x hx, (loc_is_subring V hC β C).one_mem.1 x hx, ha.1 x hx]⟩) hs
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => b (c j)) Finset.univ_nonempty
  have multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : 0 < b (c j) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (hj i (Finset.mem_univ _))
  have le : ∀ i, b (c i / c j) ≤ 1 := fun i => by rw [map_div₀]; exact (div_le_one₀ multilinear_expansion_multilinear_expansion_and_weighted_bounds_2).2 (hj i (Finset.mem_univ _))
  have one : ∃ i, b (c i / c j) = 1 := ⟨j, by rw [map_div₀, div_self multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.ne']⟩
  have hc' : ∀ x, C x → x.upper_tail_sup 0 ((algebraMap Ω F (c 0 / c j) * r + algebraMap Ω F (c 1 / c j) +
      algebraMap Ω F (c 2 / c j) * a) / (a + a')) := fun x hx => by
    have := x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base (c j)⁻¹) (hc x hx)
    rw [add_zero] at this
    convert this using 1
    rw [Fin.sum_univ_three]
    simp only [Algebra.smul_def, map_div₀, map_inv₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have cm := fun i => algebraMap_mem_2 V hC hV β C (le i)
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → Ω, ∀ i, c i / c j = d i := ⟨_, fun _ => rfl⟩
  simp only [hd] at le one hc' cm
  set N := algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) + algebraMap Ω F (d 2) * a with hN
  let R := loc_is_subring V hC β C
  have mem_adjoin_inverse_eval : N ∈ V.Loc β C := R.add_mem (R.add_mem (R.mul_mem (cm 0) hr) (cm 1)) (R.mul_mem (cm 2) ha)
  have hr' : N / (a + a') ∈ V.Loc β C :=
    ⟨hc', by rw [map_div₀, u1, div_one]; exact mem_adjoin_inverse_eval.2.1, by rw [map_div₀, primrec_snd_unpair, div_one]; exact mem_adjoin_inverse_eval.2.2⟩
  have hq : (a + a') * (N / (a + a')) = N := mul_div_cancel₀ _ u0
  generalize N / (a + a') = q at hr' hq
  rcases (le 0).lt_or_eq with h | h
  · exfalso
    have smul_2 : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    have l1 := smul_2 β.1 _ r (by rwa [hV.ext]) hr.2.1
    have q_times_H1_times_exp_le_H1_pi := smul_2 (S.H_dominates_image β).1 _ r (by rwa [hV.ext]) hr.2.2
    have shift_two_2 := smul_2 _ _ _ s2 (cm 2).2.2
    have infinite_place_nat_eq_id := integral_point_mul hC hV (β := S.H_dominates_image β) ⟨hu.2.2, Or.inr (e2 ▸ three_le_two_pow_I1.ge)⟩ hr'.2.2 (g'.value q (by rwa [loc_invariance_under_shift])).1
    have m : b (d 1) < 1 := (algebra_map_integral_iff (β := S.H_dominates_image β) hC hb hV).1 (by
      convert integral_point_sub hC hV (integral_point_sub hC hV infinite_place_nat_eq_id (integral_lt_one_implies_integral_point hV q_times_H1_times_exp_le_H1_pi)) (integral_lt_one_implies_integral_point hV shift_two_2) using 1
      rw [hq, hN]; ring)
    have pm_identity : V.v (S.H_dominates_image β).1 q < 1 := by
      have := Valuation.map_add_lt _ (Valuation.map_add_lt _ q_times_H1_times_exp_le_H1_pi ((hV.ext _ _).trans_lt m)) shift_two_2
      rwa [mul_comm a, ← hN, ← hq, map_mul, primrec_snd_unpair, one_mul] at this
    have theta_term_vanishing_ideal_cone_geometry : V.divisibility_at_point β q := (relation_iff_vanishing hC).2 ⟨hr'.2.1, (g.value q hr').1, by
      rw [ev_agree_on_loc hb g g' hr']; exact ((relation_iff_vanishing hC).1 (integral_lt_one_implies_integral_point hV pm_identity)).2.2⟩
    have q_bracket_bound : V.v β.1 (q - algebraMap Ω F (d 2)) < 1 := by
      have := Valuation.map_sub_lt _ (Valuation.map_add_lt _ l1 ((hV.ext _ _).trans_lt m)) (smul_2 _ _ _ s1 (cm 2).2.1)
      have eval_one_neg_three_sum_twelve : algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) - a' * algebraMap Ω F (d 2) =
          (a + a') * (q - algebraMap Ω F (d 2)) := by rw [mul_sub, hq, hN]; ring
      rwa [eval_one_neg_three_sum_twelve, map_mul, u1, one_mul] at this
    have n : b (d 2) < 1 := (algebra_map_integral_iff (β := β) hC hb hV).1 (by simpa using integral_point_sub hC hV theta_term_vanishing_ideal_cone_geometry (integral_lt_one_implies_integral_point hV q_bracket_bound))
    obtain ⟨i, hi⟩ := one
    fin_cases i
    exacts [h.ne hi, m.ne hi, n.ne hi]
  · have d0 : algebraMap Ω F (d 0) ≠ 0 := (_root_.map_ne_zero _).2 fun h0 => by simp [h0] at h
    have im := algebraMap_mem_2 V hC hV β C (c := (d 0)⁻¹) (by simp [h])
    refine ⟨-(d 1) / d 0, by simpa [h] using le 1, _, R.mul_mem (R.sub_mem hr' (cm 2)) im, _, R.mul_mem hr' im, ?_⟩
    simp only [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -hq - hN

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
