import Proofs.eigenvalue_decomposition
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem prop_implication_i_lattice_reduction_main_2 : prop_implication_i_lattice_reduction_main_3 := by
  intro hA g_analytic_at normalized_cross_term norm_quotient_ge_one hC hP hD L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs h_det_norm_lower_bound e he b
  obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := (hA.mean L Ω t hb).pair_AD_satisfies C.N b
  obtain ⟨q, c, hq⟩ := normalized_cross_term L Ω F t hb hg C b (r + 1) (by have := hs.card; omega)
  obtain ⟨p0, hδ, ht, ht_result⟩ := g_analytic_at L Ω F t hb hg C h_det_norm_lower_bound b _ q c hq
  have hdr := norm_quotient_ge_one L Ω F t hb hg C b _ q c hq
  have det_bound_divisibility := hD L Ω F t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨moller_character_formula, diagonal_neg_x, -⟩ := hC L Ω t hb C.N b d₀ hs.edge_point.1 hs.edge_point.2 w hw hwu
  have h_poly_coeff_nonneg : 0 ≤ ∑ j, neg_log (b.1 (c j)) := sum_nonneg fun j _ => (hq.size j).1
  have exp_nilpotent_intertiner : ∀ x : Ω, x ≠ 0 → (b.1 x : ℝ) = Real.exp (-neg_log (b.1 x)) := fun x hx => by
    rw [neg_log, neg_neg, Real.exp_log]
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, valuation_zero_eq_zero_reduced_basis_valuation] at hwu
    exact hu.ne hwu
  have key : ∀ (x : Ω) (s : ℝ), x ≠ 0 → neg_log (b.1 x) ≤ s → ∀ y (n : ℝ≥0), b.1 (x / d₀ w * y) ≤ n →
      (b.1 y : ℝ) ≤ Real.exp (defect_bound_expression C.N b + s) * n := fun x s hx hxs y n h => by
    have e1 : y = d₀ w / x * (x / d₀ w * y) := by field_simp
    rw [e1, map_mul, NNReal.coe_mul]
    refine mul_le_mul ?_ (by exact_mod_cast h) (by positivity) (by positivity)
    rw [map_div₀, NNReal.coe_div, exp_nilpotent_intertiner _ moller_character_formula, exp_nilpotent_intertiner _ hx, ← Real.exp_sub, diagonal_neg_x]
    exact Real.exp_le_exp.2 (by linarith)
  by_cases hG : C.good_function_structure_probabilistic_independence_bounds b
  · rw [if_pos hG] at det_bound_divisibility
    refine ⟨p0 _ (by linarith), by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_pos hG] at this
    rw [add_sub_assoc]
    exact key 1 _ one_ne_zero (by rw [map_one, valuation_one_eq_zero_reduced_basis_valuation]; linarith) _ _ this
  · rw [if_neg hG] at det_bound_divisibility
    obtain ⟨p1, h2⟩ := ht_result hG
    refine ⟨p1 _ det_bound_divisibility, by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_neg hG] at this
    rw [add_sub_assoc]
    exact key w _ hw0 (by linarith) _ _ this

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
