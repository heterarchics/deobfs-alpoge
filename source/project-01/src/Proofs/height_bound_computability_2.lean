import Proofs.langlands_t_sequence_bounds

namespace matrix_quadratic_forms_2

open schmidt_evertse_ferretti_toolkit number_field_discriminant_height_bounds.prime_ideal_containment_set

open private bound_computable from Proofs.roots_unity_height_bound

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k r : α → ℕ}

theorem computable_bound_of_computable_e (he : Computable₂ e) : Computable₂ fun k n => bound (e k) n := by
  have hs : Computable₂ fun k n => hensel_derivative_val_one_factorization (e k) n := by
    obtain ⟨f, hf, integer_valued_index_function⟩ : ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ k n, e k n = f (k, n) := ⟨_, he, fun _ _ => rfl⟩
    simp only [Computable₂, hensel_derivative_val_one_factorization, integer_valued_index_function]
    fun_prop
  exact iterate (h := fun (x : ℕ × ℕ) n => hensel_derivative_val_one_factorization (e x.1) n) (n := fun x => x.2 + 1) (g := fun x => x.2)
    (hs.comp (Computable.fst.comp .fst) .snd) (Computable.succ.comp .snd) .snd

theorem finite_height_computability : Computable bound_sum_length := computable_nat_list_sum (map computability_bounded_lists_params (computable_list_length_computable_function_closure_5 .snd))

theorem poly_d_explicit_computability : Computable poly_d_explicit := by
  unfold poly_d_explicit
  fun_prop

variable (hg : Computable g) (hN : Computable N)
include hg hN

theorem computable_of_computable_k_matrix_quadratic_forms_2 (hk : Computable k) : Computable fun x => vanishing_bound_threshold (g x) (N x) (k x) := by
  unfold vanishing_bound_threshold
  fun_prop

theorem computable_of_computable_k_matrix_quadratic_forms_3 (hk : Computable k) : Computable fun x => base_count_bound (k x) (g x) (N x) := by
  unfold base_count_bound
  fun_prop

theorem computable_of_computable_d_matrix_quadratic_forms_2 (hd : Computable d) : Computable fun x => factorial_bound_g_N_d (g x) (N x) (d x) := by
  unfold factorial_bound_g_N_d
  fun_prop

theorem computable_of_computable_d_matrix_quadratic_forms_3 (hd : Computable d) : Computable fun x => threshold_g_N_d (g x) (N x) (d x) := by
  have hk := tower_degree_bound_computable.comp hg hN
  unfold threshold_g_N_d coefficient_bound_g_n
  exact add (mul hd (add (add (mul (add (computable_of_computable_k_matrix_quadratic_forms_3 hg hN hk) (.const 1)) hk) (.const 1))
    (poly_d_explicit_computability.comp hd))) (.const 1)

theorem computable_of_computable_r (hr : Computable r) : Computable fun x => auxiliary_natural_number_bound (g x) (N x) (r x) := by
  have hk := tower_degree_bound_computable.comp hg hN
  unfold auxiliary_natural_number_bound
  exact add (add (add (add (computable_of_computable_k_matrix_quadratic_forms_3 hg hN hk) (mul hr (pow hN (mul (.const 2) hg)))) hr) hk) (.const 1)

theorem computable_of_computable_e_k_r (he : Computable₂ e) (hk : Computable k) (hr : Computable r) :
    Computable fun x => extended_bound_e_g_n_r (e (k x)) (g x) (N x) (r x) := by
  have : Computable fun x => (N x ^ (2 * g x) + 1) * tower_exponent_bound_matrix_quadratic_forms (g x) (N x) := by
    unfold tower_exponent_bound_matrix_quadratic_forms
    fun_prop
  unfold extended_bound_e_g_n_r
  exact add ((computable_bound_of_computable_e he).comp hk (computable_of_computable_r hg hN hr)) this

theorem computable_of_computable_d_k (hd : Computable d) (hk : Computable k) :
    Computable fun x => composite_bound_g_N_d_c (g x) (N x) (d x) (k x) := by
  have : Computable fun x => 3 ^ (1 + k x * 2 + 4 ^ g x * d x + d x) := by fun_prop
  unfold composite_bound_g_N_d_c
  exact add hk (mul (add (.const 1) hk)
    (pow (computable_of_computable_k_matrix_quadratic_forms_2 hg hN (add (.const 1) (finite_height_computability.comp this))) (.const 2)))

theorem computable_of_computable_e_C_d_matrix_quadratic_forms_2 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => final_bound_matrix_quadratic_forms e C (g x) (N x) (d x) := by
  refine computable_of_computable_d_k hg hN hd ?_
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

theorem computable_of_computable_e_C_d_matrix_quadratic_forms_3 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => combined_factorial_bound e C (g x) (N x) (d x) := by
  have level := computable_of_computable_d_matrix_quadratic_forms_2 hg hN hd
  unfold combined_factorial_bound
  exact add (computable_of_computable_e_C_d_matrix_quadratic_forms_2 hg hN he hC level) level

end matrix_quadratic_forms_2
