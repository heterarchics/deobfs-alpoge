import Proofs.auxiliary_growth_bounds

namespace matrix_quadratic_forms_2

open Finset multivariable_power_series_bounds number_field_discriminant_height_bounds

private theorem computable_exponential_pair :
    Computable fun p : ℕ × ℕ => exponential_bound_multivariable_power_series_bounds (complexity_bound_gN p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable explicit_nonzero_constant := by
    unfold explicit_nonzero_constant
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => complexity_bound_gN (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (ratio_le_sum_cross : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold complexity_bound_gN
    generalize explicit_nonzero_constant = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => exponential_bound_multivariable_power_series_bounds (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold exponential_bound_multivariable_power_series_bounds
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

private theorem computable_double_sum_range {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map (f g)).sum).sum from
    prime_ideal_containment_set.computable_nat_list_sum (prime_ideal_containment_set.map (by fun_prop) (prime_ideal_containment_set.computable_nat_list_sum (prime_ideal_containment_set.map (by fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_e_and_c_functions (he : Computable e) (hC : Computable₂ C) :
    Computable (auxiliary_double_sum_factorial_def e) ∧ Computable (auxiliary_double_sum_power_def e C) := by
  obtain ⟨N, hN, denominator_bound_bound_expression_positivity⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * def_factorial_power_bound x.1 :=
    ⟨_, by unfold def_factorial_power_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, finset_product_norm_ratio⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = factorial_bound_gkn x.1 x.2 (N x) :=
    ⟨_, by unfold factorial_bound_gkn; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = effective_bound_formula x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold effective_bound_formula tower_exponent_bound_matrix_quadratic_forms; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, e_operator_linear_combination⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = polynomial_n_r_bound (n x) :=
    ⟨_, by unfold polynomial_n_r_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, b_prime_decomposition⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = effective_bound_composition e (n x) (s x * d x + 1) :=
    ⟨_, (schmidt_evertse_ferretti_toolkit.bound_computable he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, exists_derivative_operator⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      prime_ideal_containment_set.computable_nat_list_sum (prime_ideal_containment_set.map (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, embed_torsion⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = auxiliary_nat_function_g_N_def x.1 (N x) :=
    ⟨_, Computable₂.comp (f := auxiliary_nat_function_g_N_def) (computability_instance.comp computable_exponential_pair) .fst hN, fun _ => rfl⟩
  refine ⟨prime_ideal_containment_set.mul (.const 2) (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (computable_double_sum_range ?_)), computable_double_sum_range ?_⟩
  · simp only [← denominator_bound_bound_expression_positivity, ← finset_product_norm_ratio, ← en, secondary_bound_formula, ← e_operator_linear_combination, ← b_prime_decomposition]
    fun_prop
  · simp only [← denominator_bound_bound_expression_positivity, ← finset_product_norm_ratio, ← en, tertiary_bound_formula, degree_bound_formula_matrix_quadratic_forms_2, ← e_operator_linear_combination, ← b_prime_decomposition, ← exists_derivative_operator, ← embed_torsion]
    fun_prop

attribute [local irreducible] Computable auxiliary_double_sum_factorial_def auxiliary_double_sum_power_def in
theorem computable_binary_operation (he : Computable e) (hC : Computable₂ C) : Computable₂ (iterated_pair_second_component e C) := by
  obtain ⟨hr, hB⟩ := computable_e_and_c_functions he hC
  have hz : Computable auxiliary_nat_function_t_def := by
    unfold auxiliary_nat_function_t_def tower_exponent_bound_matrix_quadratic_forms
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := prime_ideal_containment_set.add .fst k
  have a := prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (hz.comp (prime_ideal_containment_set.add t (hr.comp t)))
  have p := prime_ideal_containment_set.pow (prime_ideal_containment_set.mul a k) .fst
  have step : Computable fun G => ((blowup_square_main_step e C G)^[G + 1] (1, 1)).2 := prime_ideal_containment_set.snd (prime_ideal_containment_set.iterate (h := blowup_square_main_step e C)
    ((prime_ideal_containment_set.mul (prime_ideal_containment_set.mul k k) a).pair (prime_ideal_containment_set.mul (prime_ideal_containment_set.snd .snd) (prime_ideal_containment_set.add (prime_ideal_containment_set.add (hB.comp t) (prime_ideal_containment_set.mul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * auxiliary_factorial_power (x.1 + x.2)) (by unfold auxiliary_factorial_power; fun_prop)

end matrix_quadratic_forms_2
