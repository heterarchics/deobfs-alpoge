module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

private theorem iterate_growth_lower_bound_algebraic_height_bounds_2 {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    2 ^ g * (2 * (g + 1) * g + 2) ≤ G^[5] g := by
  have h₁ : g + 2 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact h.grows_at_least_b_plus_two g
  have ha : 2 * (g + 1) ≤ G^[2] g := h.entropy_subadditive (by omega) (by omega)
  have hb : 2 * (g + 1) * g ≤ G^[3] g := h.entropy_subadditive ha (h.up (h.le_iterate_self 1 g) (by norm_num))
  have hc : 2 * (g + 1) * g + 2 ≤ G^[4] g :=
    h.c_plus_8_le_C hb (h.up (show 2 ≤ G^[1] g by omega) (by norm_num))
  exact h.entropy_subadditive (h.up (h.two_pow_leq_growth (h.le_iterate_self 1 g)) (by norm_num)) hc

theorem lift_implies_height_bounded_factor_alias : lift_implies_height_bounded_factor := by
  intro G G' hG bounded_integral_power_and_root H_product_rule g F _ _ P Q hP hPb hQ hQP
  have total_coeff_degree : Q.natDegree ≤ g := (natDegree_le_of_dvd hQP hP).trans hPb.1
  refine ⟨total_coeff_degree.trans (hG.le (i := 0) le_rfl (by norm_num)), fun k ↦ ?_⟩
  let L := Q.SplittingField
  have : NumberField L := NumberField.of_module_finite F L
  have hsplit := SplittingField.splits Q
  have h_nat_degree_bound : (Q.map (algebraMap F L)).Monic := hQ.map _
  have hroots : ∀ r ∈ (Q.map (algebraMap F L)).roots, ht r ≤ 2 * ((g : ℝ) + 1) * g + 1 := by
    intro r hr
    have h_one_le_gr : aeval r Q = 0 := by
      rw [mem_roots h_nat_degree_bound.ne_zero, IsRoot.def] at hr
      rwa [aeval_def, eval₂_eq_eval_map]
    have h_t_3 : aeval r P = 0 := by
      obtain ⟨c, rfl⟩ := hQP
      simp [h_one_le_gr]
    exact bounded_integral_power_and_root F L P g g r hP hPb.1 hPb.2 h_t_3
  have hcoeff := H_product_rule L _ _ (by positivity) hroots k
  rw [← hsplit.eq_prod_roots_of_monic h_nat_degree_bound, coeff_map, height_invariant_under_extension] at hcoeff
  have hcard : (Q.map (algebraMap F L)).roots.card ≤ g := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
    exact total_coeff_degree
  have logHeight_nat_bound : 2 ^ g * (2 * (g + 1) * g + 2) ≤ G' g :=
    hG.le (iterate_growth_lower_bound_algebraic_height_bounds_2 hG.1 g) (by norm_num)
  calc ht (Q.coeff k)
      ≤ 2 ^ (Q.map (algebraMap F L)).roots.card * (2 * ((g : ℝ) + 1) * g + 1 + 1) := hcoeff
    _ ≤ 2 ^ g * (2 * ((g : ℝ) + 1) * g + 2) := by
      rw [add_assoc, one_add_one_eq_two]
      gcongr
      norm_num
    _ ≤ G' g := by exact_mod_cast logHeight_nat_bound

end valuation_height_bounds_4.algebraic_height_bounds
