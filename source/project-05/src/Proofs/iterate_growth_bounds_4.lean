module
public import Proofs.double_exponential_growth_bounds
public import Proofs.power_bound_function
public import Proofs.algebraic_independence_bounding_2
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence

section step_finite_decomposition
variable {G : ℕ → ℕ}

private theorem le_zero_iterate {x b : ℕ} (h : x ≤ b) : x ≤ G^[0] b := h

private theorem le_three_iterate_bound (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {c : ℕ} (hc : c ≤ 10 ^ 9) (b : ℕ) :
    c ≤ G^[3] b :=
  hc.trans (hG.billion_le_triple_iterate b)

private theorem sum_bounded_by_iterate_derivations_and_power_series_independence (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  hG.c_plus_8_le_C (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem product_bounded_by_iterate_derivations_and_power_series_independence (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  hG.entropy_subadditive (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem pow_bound_iterate_max_succ (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  hG.two_pow_q_le_C (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem max_bound_iterate_max (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : max x y ≤ G^[max i j] b :=
  max_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

variable (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {m S : ℕ} (hm : m ≤ S)
include hG hm

private theorem grows_at_least_b_plus_two : m + 2 ≤ G^[4] S :=
  hG.up (sum_bounded_by_iterate_derivations_and_power_series_independence hG (le_zero_iterate hm)
    (le_three_iterate_bound hG (by norm_num) S)) (by norm_num)

private theorem tower_double_exponential_bounded_by_iter6 : algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m ≤ G^[6] S :=
  have h := grows_at_least_b_plus_two hG hm
  hG.up (pow_bound_iterate_max_succ hG h (pow_bound_iterate_max_succ hG h h)) (by norm_num)

private theorem iterated_triple_apply_le_iter9_S : algebraic_independence_bounding.iterated_triple_apply G m ≤ G^[9] S :=
  hG.iterate_bound_apply_g (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g (tower_double_exponential_bounded_by_iter6 hG hm)))

private theorem iterated_triple_apply_plus_one_le_iter10_S : algebraic_independence_bounding.iterated_triple_apply G m + 1 ≤ G^[10] S :=
  hG.up (sum_bounded_by_iterate_derivations_and_power_series_independence hG (iterated_triple_apply_le_iter9_S hG hm) (le_three_iterate_bound hG (by norm_num) S))
    (by norm_num)

private theorem polynomial_times_triple_apply_le_iter11_S {c : ℕ} (hc : c ≤ 10 ^ 9) :
    c * (m + 1) ^ 3 * (algebraic_independence_bounding.iterated_triple_apply G m + 1) ≤ G^[11] S :=
  hG.up (product_bounded_by_iterate_derivations_and_power_series_independence hG (product_bounded_by_iterate_derivations_and_power_series_independence hG (le_three_iterate_bound hG hc S)
    (pow_bound_iterate_max_succ hG ((grows_at_least_b_plus_two hG hm).trans' (by omega))
      (le_three_iterate_bound hG (by norm_num) S))) (iterated_triple_apply_plus_one_le_iter10_S hG hm)) (by norm_num)

private theorem scaled_triple_apply_le_iter11_S : algebraic_independence_bounding.scaled_triple_apply G m ≤ G^[11] S :=
  polynomial_times_triple_apply_le_iter11_S hG hm (by norm_num)

private theorem sum_of_iterated_terms_le_iter13_S : algebraic_independence_bounding.sum_of_iterated_terms G m ≤ G^[13] S :=
  hG.up (sum_bounded_by_iterate_derivations_and_power_series_independence hG (hG.iterate_bound_apply_g (scaled_triple_apply_le_iter11_S hG hm))
    (hG.iterate_bound_apply_g (max_bound_iterate_max hG (tower_double_exponential_bounded_by_iter6 hG hm) (hG.iterate_bound_apply_g (tower_double_exponential_bounded_by_iter6 hG hm)))))
    (by norm_num)

private theorem nested_bound_via_function_le_iter15_S : algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G) m ≤ G^[15] S := by
  have h : algebraic_independence_bounding.sum_of_iterated_terms G m + 1 ≤ G^[14] S :=
    hG.up (sum_bounded_by_iterate_derivations_and_power_series_independence hG (sum_of_iterated_terms_le_iter13_S hG hm) (le_three_iterate_bound hG (by norm_num) S))
      (by norm_num)
  exact hG.up (max_bound_iterate_max hG (le_zero_iterate hm) (pow_bound_iterate_max_succ hG h h))
    (by norm_num)

private theorem multi_arg_combined_bound_le_iter99_S {d : ℕ} (hd : d ≤ S) :
    algebraic_independence_bounding.combined_bound_extension_existence_and_growth_bounds G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G) m d ≤ G^[99] S := by
  have hc : bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G (algebraic_independence_bounding.scaled_triple_apply G m) d ≤ G^[13] S :=
    hG.up (hG.iterate_bound_apply_g (sum_bounded_by_iterate_derivations_and_power_series_independence hG (scaled_triple_apply_le_iter11_S hG hm) (le_zero_iterate hd)))
      (by norm_num)
  have hq : (algebraic_independence_bounding.iterated_triple_apply G m + m + 2) ^ 2 ≤ G^[12] S :=
    hG.up (pow_bound_iterate_max_succ hG (sum_bounded_by_iterate_derivations_and_power_series_independence hG
      (sum_bounded_by_iterate_derivations_and_power_series_independence hG (iterated_triple_apply_le_iter9_S hG hm) (le_zero_iterate hm))
      (le_three_iterate_bound hG (by norm_num) S)) (le_three_iterate_bound hG (by norm_num) S))
      (by norm_num)
  have he : (algebraic_independence_bounding.iterated_triple_apply G m + m + 2) ^ 2 * (d + 1) ≤ G^[13] S :=
    hG.up (product_bounded_by_iterate_derivations_and_power_series_independence hG hq (sum_bounded_by_iterate_derivations_and_power_series_independence hG (le_zero_iterate hd)
      (le_three_iterate_bound hG (by norm_num) S))) (by norm_num)
  exact hG.up (product_bounded_by_iterate_derivations_and_power_series_independence hG (polynomial_times_triple_apply_le_iter11_S hG hm (by norm_num))
    (sum_bounded_by_iterate_derivations_and_power_series_independence hG hc he)) (by norm_num)

private theorem product_bound_le_iter99_S {g d : ℕ} (hg : g ≤ S) (hd : d ≤ S) :
    (g + 2) * G m * d ≤ G^[99] S :=
  hG.up (product_bounded_by_iterate_derivations_and_power_series_independence hG (product_bounded_by_iterate_derivations_and_power_series_independence hG (sum_bounded_by_iterate_derivations_and_power_series_independence hG
    (le_zero_iterate hg) (le_three_iterate_bound hG (by norm_num) S))
    (hG.iterate_bound_apply_g (le_zero_iterate hm))) (le_zero_iterate hd)) (by norm_num)

end step_finite_decomposition

private theorem nested_func_plus_B_le_iter99 {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (m B : ℕ) :
    algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G) m + B ≤ G^[99] (m + B) :=
  hG.up (sum_bounded_by_iterate_derivations_and_power_series_independence hG (nested_bound_via_function_le_iter15_S hG (Nat.le_add_right m B))
    (le_zero_iterate (Nat.le_add_left B m))) (by norm_num)

theorem dominance_pair_under_four_step_domination {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G') (g d j : ℕ) (hj : j ≤ g + 1) :
    algebraic_independence_bounding.combined_bound_extension_existence_and_growth_bounds G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G) ((algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G))^[j] (algebraic_independence_bounding.square_plus_two g))
        d ≤ bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G' g d ∧
      (g + 2) * G ((algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G))^[j] (algebraic_independence_bounding.square_plus_two g)) * d ≤
        bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G' g d := by
  have hG := left_kernel_of_one_minus_eps.1
  set m := (algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G))^[j] (algebraic_independence_bounding.square_plus_two g)
  have key : G^[99] (m + (g + d)) ≤ bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G' g d := by
    refine (hG.iterate_bound_to_lift (n := j)
      (x := fun i => (algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G))^[i] (algebraic_independence_bounding.square_plus_two g) + (g + d)) ?_ ?_ ?_
      ).trans ((hG.iterate_f_omega_monotone 1 3 (g + d)).trans (left_kernel_of_one_minus_eps.2 (g + d)))
    · exact (by omega : j ≤ g + d + 97).trans (hG.iterate_growth_bound_growing_function_iteration_bounds 97 (g + d))
    · change (g + 2) ^ 2 + (g + d) ≤ G^[99] (g + d)
      exact hG.up (sum_bounded_by_iterate_derivations_and_power_series_independence hG (pow_bound_iterate_max_succ hG (sum_bounded_by_iterate_derivations_and_power_series_independence hG
        (le_zero_iterate (Nat.le_add_right g d)) (le_three_iterate_bound hG (by norm_num) _))
        (le_three_iterate_bound hG (by norm_num) _)) (le_zero_iterate le_rfl)) (by norm_num)
    · intro i _
      simp only [Function.iterate_succ_apply']
      exact nested_func_plus_B_le_iter99 hG _ _
  have hS : ∀ x ≤ g + d, x ≤ m + (g + d) := fun x hx => by omega
  exact ⟨(multi_arg_combined_bound_le_iter99_S hG (Nat.le_add_right _ _) (hS d (Nat.le_add_left d g))).trans key,
    (product_bound_le_iter99_S hG (Nat.le_add_right _ _) (hS g (Nat.le_add_right g d))
      (hS d (Nat.le_add_left d g))).trans key⟩

end valuation_height_bounds_4.derivations_and_power_series_independence
