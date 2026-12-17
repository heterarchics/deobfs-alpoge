module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace valuation_height_bounds_3.derivation_height_main.torsion_annihilator_degree_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem lower_bound_on_prime_function {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) :
    g * (16 * g ^ 3) ≤ G' g ∧ 2 ^ (g * (16 * g ^ 3) + g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) ≤ G' g := by
  obtain ⟨-, -, -, hmono, h_growth_4, h_sub_ne_zero, -, -, h_pos_zero_two, -⟩ := growth_hierarchy_axioms_holds G left_kernel_of_one_minus_eps.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (h_sub_ne_zero g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (h_growth_4 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (h_growth_4 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have reduction_coordinate_height_dichotomy := h_growth_4 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have a6_ne_zero := h_growth_4 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := h_growth_4 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) a6_ne_zero.2.1
  have z_sub_x_ne_zero := h_growth_4 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have quad_form_nonneg := h_growth_4 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up reduction_coordinate_height_dichotomy.2.1 (by norm_num)) z_sub_x_ne_zero.2.1
  have eval_sum_result_2 := (h_growth_4 9 g _ _ quad_form_nonneg.1 quad_form_nonneg.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (h_pos_zero_two 1 (by norm_num) g).trans (by simpa using left_kernel_of_one_minus_eps.2 g)
  exact ⟨(up reduction_coordinate_height_dichotomy.2.1 (by norm_num)).trans hJ', (up eval_sum_result_2 (by norm_num)).trans hJ'⟩

end valuation_height_bounds_3.derivation_height_main.torsion_annihilator_degree_bounds
