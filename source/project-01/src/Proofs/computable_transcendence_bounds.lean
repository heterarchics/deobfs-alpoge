import Proofs.height_proportionality_relation
import Proofs.height_bound_computability_2

namespace matrix_quadratic_forms_2.height_approximation_main.approximation_condition_weighted_triple_approximation

open Finset schmidt_evertse_ferretti_toolkit number_field_discriminant_height_bounds.prime_ideal_containment_set

open private bound_computable from Proofs.roots_unity_height_bound

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k t : α → ℕ}

theorem computable_double_sum_bounded {f : α → ℕ → ℕ → ℕ} (ht : Computable t)
    (hf : Computable fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Computable fun x => ∑ g ∈ range (t x + 1), ∑ k ∈ range (t x + 1), f x g k :=
  show Computable fun x => ((List.range (t x + 1)).map fun g => ((List.range (t x + 1)).map (f x g)).sum).sum from
    computable_nat_list_sum (map (computable_list_range_computable_function_closure_5 (computable_succ_computable_function_closure_5 ht)) (computable_nat_list_sum (map (computable_list_range_computable_function_closure_5 (computable_succ_computable_function_closure_5 (ht.comp .fst)))
      (hf.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))))))

variable (he : Computable₂ e) (hC : Computable₂ C) (hg : Computable g) (hN : Computable N) (hd : Computable d)
include he hC hg hN hd

theorem computable_computable_transcendence_bounds_3_2 : Computable fun x => main_expression_g_N_d e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, scaled_lambda⟩ : ∃ r, Computable r ∧ ∀ x, threshold_g_N_d (g x) (N x) (d x) = r x :=
    ⟨_, computable_of_computable_d_matrix_quadratic_forms_3 hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, aeval_tower_composition_algebra_tower_analytic_eval⟩ : ∃ c, Computable c ∧ ∀ x, auxiliary_nat_function_g_N_def (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := auxiliary_nat_function_g_N_def) (multivariable_power_series_bounds.computability_instance.comp bound_computable) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, scaled_product_param⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, extended_bound_e_g_n_r (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_of_computable_e_k_r (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (auxiliary_natural_number_bound (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computable_bound_of_computable_e he).comp .snd ((computable_of_computable_r hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      vanishing_bound_threshold (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computable_of_computable_k_matrix_quadratic_forms_2 hg hN (computable_nat_list_sum (map (computable_list_range_computable_function_closure_5 (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, C_times_plus_T_pow⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, computable_nat_list_sum (map (h := fun x n => C x.2 n) (computable_list_range_computable_function_closure_5 (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [main_expression_g_N_d, scaled_lambda, aeval_tower_composition_algebra_tower_analytic_eval, scaled_product_param, eT, em, C_times_plus_T_pow]
  fun_prop

theorem computable_computable_transcendence_bounds_3_3 : Computable fun x => sum_bound_gNd e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, scaled_lambda⟩ : ∃ r, Computable r ∧ ∀ x, threshold_g_N_d (g x) (N x) (d x) = r x :=
    ⟨_, computable_of_computable_d_matrix_quadratic_forms_3 hg hN hd, fun _ => rfl⟩
  obtain ⟨D, hD, scaled_product_param⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, extended_bound_e_g_n_r (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_of_computable_e_k_r (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨S, hS, C_times_plus_T_pow⟩ : ∃ S, Computable S ∧ ∀ x, main_expression_g_N_d e C (g x) (N x) (d x) = S x :=
    ⟨_, computable_computable_transcendence_bounds_3_2 he hC hg hN hd, fun _ => rfl⟩
  obtain ⟨Z, morphism_evaluation_at_points, eZ⟩ : ∃ Z, Computable Z ∧ ∀ x, bound_sum_length (3 ^ (1 + S x * 2 + 4 ^ g x * d x + d x)) = Z x :=
    ⟨_, finite_height_computability.comp (by fun_prop), fun _ => rfl⟩
  simp only [sum_bound_gNd, scaled_lambda, scaled_product_param, C_times_plus_T_pow, eZ]
  exact add (computable_nat_list_sum (map (computable_list_range_computable_function_closure_5 (add hd (.const 1))) hD)) (add (.const 1) morphism_evaluation_at_points)

omit he hC hN in
theorem computable_computable_transcendence_bounds_3_4 (hk : Computable k) : Computable fun x => factorial_bound_gkd (g x) (k x) (d x) := by
  unfold factorial_bound_gkd factorial_bound_gkn def_factorial_power_bound
  fun_prop

attribute [local irreducible] Computable

omit hg hN in
theorem computable_computable_transcendence_bounds_3_5 (ht : Computable t) : Computable fun x => double_sum_factorial_bound e C (d x) (t x) := by
  unfold double_sum_factorial_bound
  refine mul (.const 2) (computable_factorial_computable_function_closure_5 (computable_double_sum_bounded (f := fun x g k =>
    (sum_bound_gNd e C g (2 * def_factorial_power_bound g) (factorial_bound_gkd g k (d x)) + 2) * (2 * def_factorial_power_bound g) ^ 2) ht ?_))
  have hN : Computable fun x : α × ℕ × ℕ => 2 * def_factorial_power_bound x.2.1 := by
    unfold def_factorial_power_bound
    fun_prop
  have hD := computable_computable_transcendence_bounds_3_4 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  have hT := computable_computable_transcendence_bounds_3_3 he hC (Computable.fst.comp .snd) hN hD
  exact mul (add hT (.const 2)) (pow hN (.const 2))

omit hg hN in
theorem computable_computable_transcendence_bounds_3_6 (ht : Computable t) : Computable fun x => auxiliary_double_sum_bound e C (d x) (t x) := by
  unfold auxiliary_double_sum_bound
  refine computable_double_sum_bounded (f := fun x g k => (poly_d_explicit (factorial_bound_gkd g k (d x)) + 2 * 64 ^ g + 2) *
    (((16 * (2 * def_factorial_power_bound g * k) ^ 2) ^ g) ^ 2 + (4 ^ g * factorial_bound_gkd g k (d x) + 2) *
      final_bound_matrix_quadratic_forms e C g (2 * def_factorial_power_bound g) (factorial_bound_gkd g k (d x))) *
    (factorial_bound_gkd g k (d x) * (2 * def_factorial_power_bound g) ^ 2) + factorial_bound_gkd g k (d x)) ht ?_
  have hN : Computable fun x : α × ℕ × ℕ => 2 * def_factorial_power_bound x.2.1 := by
    unfold def_factorial_power_bound
    fun_prop
  have hD := computable_computable_transcendence_bounds_3_4 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  obtain ⟨M, hM, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ : ∃ M, Computable M ∧ ∀ x : α × ℕ × ℕ,
      final_bound_matrix_quadratic_forms e C x.2.1 (2 * def_factorial_power_bound x.2.1) (factorial_bound_gkd x.2.1 x.2.2 (d x.1)) = M x :=
    ⟨_, computable_of_computable_e_C_d_matrix_quadratic_forms_2 (Computable.fst.comp .snd) hN he hC hD, fun _ => rfl⟩
  obtain ⟨S, hS, C_times_plus_T_pow⟩ : ∃ S, Computable S ∧ ∀ x : α × ℕ × ℕ,
      poly_d_explicit (factorial_bound_gkd x.2.1 x.2.2 (d x.1)) = S x :=
    ⟨_, poly_d_explicit_computability.comp hD, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ x : α × ℕ × ℕ, factorial_bound_gkd x.2.1 x.2.2 (d x.1) = L x := ⟨_, hD, fun _ => rfl⟩
  obtain ⟨V, hV, eval_at_point_derivation_wronskian_galois_invariance⟩ : ∃ V, Computable V ∧ ∀ x : α × ℕ × ℕ, 2 * def_factorial_power_bound x.2.1 = V x := ⟨_, hN, fun _ => rfl⟩
  simp only [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, C_times_plus_T_pow]
  simp only [eL, eval_at_point_derivation_wronskian_galois_invariance]
  fun_prop

omit hg hN hd in
theorem computable_computable_transcendence_bounds_3_7 : Computable₂ (scaled_iterated_value e C) := by
  have hT := computable_computable_transcendence_bounds_3_5 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  have hL := computable_computable_transcendence_bounds_3_6 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  obtain ⟨T, hT, eT⟩ : ∃ T, Computable T ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, double_sum_factorial_bound e C q.1.2 (8 * q.1.1 + q.2.1) = T q :=
    ⟨_, hT, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, auxiliary_double_sum_bound e C q.1.2 (8 * q.1.1 + q.2.1) = L q :=
    ⟨_, hL, fun _ => rfl⟩
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ => triple_step_function e C q.1.2 (8 * q.1.1) q.2 := by
    simp only [triple_step_function, eT, eL, auxiliary_nat_function_t_def, tower_exponent_bound_matrix_quadratic_forms]
    fun_prop
  have it : Computable fun a : ℕ × ℕ => (triple_step_function e C a.2 (8 * a.1))^[8 * a.1 + 1] (1, 1, 1) :=
    iterate step (by fun_prop) (.const _)
  unfold Computable₂ scaled_iterated_value iterate_triple_third_component
  exact mul (mul (.const 128) (add .snd (.const 1))) (snd (snd it))

end matrix_quadratic_forms_2.height_approximation_main.approximation_condition_weighted_triple_approximation
