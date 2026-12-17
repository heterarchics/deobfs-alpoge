module
public import Proofs.computable_height_bounds_4
public import Proofs.scaled_linear_height_bound
public import Proofs.triple_step_computability
public import Proofs.bound_expr_growth
public import Proofs.weighted_sum_valuation_bounds
public import Proofs.bounding_expression_bounds
public import Proofs.elliptic_curve_height_bound
public import Proofs.log_height_discriminant
public import Proofs.height_valuation_bounds
public import Proofs.valuation_bound_computable
public import Proofs.bezout_height_bound
public import Proofs.valuation_height_bounds
public import Proofs.egyptian_fraction_bounds

@[expose] public section

namespace computable_height_bounds_2

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def offset_a_d0 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def scaled_a_d3 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 20 * A d 3 + 100

def scaled_a_d49 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 1000 * A d 49 + 5000

def composed_offset_a_bound (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  bound_expr_2 (triple_step_composition (scaled_linear_bound_computable_height_bounds_2 (offset_a_d0 A))) d k

def composed_scaled_a_bound (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  weighted_partial_sum_computable_height_bounds_2 (scaled_a_d3 A) d k

def iterated_composition_a_bound (A : ℕ → ℕ → ℕ) : ℕ := six_times (composed_offset_a_bound A 1 3)

def bounded_search_a_bound (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := auxiliary_sequence_def (fun n => bounding_expression_definition A 1 n 0) n

def unbounded_search_a_bound (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  four_plus_c_times_n_plus_three (fun n => bounding_expression_definition A 1 n 0) n

def composed_scaled_a_binary_bound (A : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  bound_expr (scaled_a_d3 A) k H

private theorem epsilon_approximation_from_n {A : ℕ → ℕ → ℕ} (hA : diophantine_approximation_bound_computable_height_bounds_2 A) (d n : ℕ) {ε : ℝ}
    (h : 1 / ((n : ℝ) + 1) = ε) : extended_graph_type d ε (A d n) :=
  h ▸ hA d n

theorem shift_by_five_preserves {a : ℕ → ℕ} (ha : ∀ d, extended_graph_type d 1 (a d)) : uniform_bound_predicate (fun d => a d + 5) := by
  intro d
  have h := main_result_115 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem scale_by_twenty_preserves {a : ℕ → ℕ} (ha : ∀ d, extended_graph_type d (1 / 4) (a d)) :
    uniform_bound_property_b_def (fun d => 20 * a d + 100) := by
  intro d
  have h := quarter_valuation_implies_two_power_height_bound d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem scale_by_thousand_preserves {a : ℕ → ℕ} (ha : ∀ d, extended_graph_type d (1 / 50) (a d)) :
    uniform_bound_property_e_def (fun d => 1000 * a d + 5000) := by
  intro d
  have h := divisor_bound d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

variable {A : ℕ → ℕ → ℕ}

theorem satisfies_computable_height_bounds_2_2 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) : uniform_bound_predicate (offset_a_d0 A) :=
  shift_by_five_preserves (a := fun d => A d 0) fun d => epsilon_approximation_from_n hA d 0 (by norm_num)

theorem satisfies_computable_height_bounds_2_3 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) : uniform_bound_property_b_def (scaled_a_d3 A) :=
  scale_by_twenty_preserves (a := fun d => A d 3) fun d => epsilon_approximation_from_n hA d 3 (by norm_num)

theorem satisfies_computable_height_bounds_2_4 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) : uniform_bound_property_e_def (scaled_a_d49 A) :=
  scale_by_thousand_preserves (a := fun d => A d 49) fun d => epsilon_approximation_from_n hA d 49 (by norm_num)

theorem satisfies_computable_height_bounds_2_5 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) :
    uniform_bound_property_c_def (composed_offset_a_bound A) :=
  bound_expr_growth
    (height_bound_main_theorem_computable_height_bounds_2 (scaled_bound_satisfies_property_instance (satisfies_computable_height_bounds_2_2 hA)))

theorem satisfies_computable_height_bounds_2_6 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) :
    uniform_bound_property_d_def (composed_scaled_a_bound A) :=
  computable_pair_from_strong_computable (satisfies_computable_height_bounds_2_3 hA)

theorem satisfies_computable_height_bounds_2_7 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) : elliptic_curve_height_bound_property (iterated_composition_a_bound A) :=
  six_times_preserves_elliptic_curve_height_bound (satisfies_computable_height_bounds_2_5 hA 1 3 le_rfl)

theorem satisfies_computable_height_bounds_2_8 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) :
    asymptotic_bound_property_def (bounding_expression_definition A) := bounding_expression_satisfies_asymptotic_bound hA

private theorem satisfies_computable_height_bounds_2_9 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) (n : ℕ) (hn : 3 ≤ n) :
    rat_approximation_height_bound_valuation_height_bounds_5 1 n 1 (bounding_expression_definition A 1 n 0) :=
  bounding_expression_satisfies_asymptotic_bound hA 1 n 0 1 hn (by norm_num)

theorem satisfies_computable_height_bounds_2_10 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) : uniform_hyperelliptic_height_bound_function (bounded_search_a_bound A) :=
  transform_satisfies_uniform_bound (c := fun n => bounding_expression_definition A 1 n 0) (satisfies_computable_height_bounds_2_9 hA)

theorem satisfies_computable_height_bounds_2_11 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) : uniform_hyperelliptic_height_bound_with_prime_factors_function (unbounded_search_a_bound A) :=
  four_plus_c_times_n_plus_three_satisfies_property (c := fun n => bounding_expression_definition A 1 n 0) (satisfies_computable_height_bounds_2_9 hA)

theorem satisfies_computable_height_bounds_2_12 (hA : diophantine_approximation_bound_computable_height_bounds_2 A) :
    uniform_polynomial_power_bound_function (composed_scaled_a_binary_bound A) :=
  transformed_sequence_satisfies_property (satisfies_computable_height_bounds_2_3 hA)

private theorem computable_slice_of_computable_pair (hA : Computable₂ A) (n : ℕ) : Computable fun d => A d n :=
  hA.comp Computable.id (Computable.const n)

theorem computable_offset_derived_from_binary (hA : Computable₂ A) : Computable (offset_a_d0 A) :=
  Primrec.nat_add.to_comp.comp (computable_slice_of_computable_pair hA 0) (Computable.const 5)

theorem computable_scaled_derived_from_binary (hA : Computable₂ A) : Computable (scaled_a_d3 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) (computable_slice_of_computable_pair hA 3)) (Computable.const 100)

theorem computable_scaled_d49_derived_from_binary (hA : Computable₂ A) : Computable (scaled_a_d49 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000) (computable_slice_of_computable_pair hA 49))
    (Computable.const 5000)

theorem computable2_composed_offset_from_binary (hA : Computable₂ A) :
    Computable₂ (composed_offset_a_bound A) :=
  bound_expr_computable_2
    (triple_step_preserves_computability (computable_scaled_linear_bound (computable_offset_derived_from_binary hA)))

theorem computable2_composed_scaled_from_binary (hA : Computable₂ A) :
    Computable₂ (composed_scaled_a_bound A) :=
  computable_pair_from_computable_nat (computable_scaled_derived_from_binary hA)

theorem computable_partial_eval_bounding_expression (hA : Computable₂ A) :
    Computable fun n => bounding_expression_definition A 1 n 0 := by
  have h : Computable fun n : ℕ => (fun p : ℕ × ℕ × ℕ => bounding_expression_definition A p.1 p.2.1 p.2.2)
      ((1 : ℕ), n, (0 : ℕ)) :=
    (bounding_expression_computable hA).comp
      ((Computable.const (1 : ℕ)).pair (Computable.id.pair (Computable.const (0 : ℕ))))
  exact h

theorem computable_bounded_search_from_binary (hA : Computable₂ A) : Computable (bounded_search_a_bound A) :=
  computable_transform_preserves_computability (computable_partial_eval_bounding_expression hA)

theorem computable_unbounded_search_from_binary (hA : Computable₂ A) : Computable (unbounded_search_a_bound A) :=
  four_plus_c_times_n_plus_three_computable (computable_partial_eval_bounding_expression hA)

theorem computability_of_derived_binary_op (hA : Computable₂ A) :
    Computable₂ (composed_scaled_a_binary_bound A) :=
  bound_expr_computable (computable_scaled_derived_from_binary hA)

theorem bezout_bound_from_uniform_height : conjecture_bezout_from_uniform_height := fun h d => by
  obtain ⟨a, ha⟩ := exists_bound_function_computable_height_bounds_2 h
  exact ⟨_, shift_by_five_preserves ha d⟩

theorem power_bound_from_parametrization : conjecture_power_bound_from_parametrization := fun hU => by
  obtain ⟨A, hA⟩ := exists_two_var_bound hU
  exact ⟨fun d k hk => ⟨_, satisfies_computable_height_bounds_2_6 hA d k hk⟩,
    fun d k hk => ⟨_, satisfies_computable_height_bounds_2_5 hA d k hk⟩⟩

theorem elliptic_height_bound_from_parametrization : implies_elliptic_height_bound := fun hU => by
  obtain ⟨A, hA⟩ := exists_two_var_bound hU
  exact ⟨_, satisfies_computable_height_bounds_2_7 hA⟩

theorem uniform_height_bound_from_parametrization : parametrization_bound_implies_uniform_height_bound := fun hU d n ε hn hε => by
  obtain ⟨A, hA⟩ := exists_two_var_bound hU
  refine ⟨_, bounding_expression_satisfies_asymptotic_bound hA d n ⌈1 / ε⌉₊ ε hn ?_⟩
  have hN : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hN hε.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem binary_form_height_bound_from_parametrization : conjecture_a_implies_b_valuation_height_bounds_5_2 := fun hU n hn => by
  obtain ⟨A, hA⟩ := exists_two_var_bound hU
  exact ⟨_, satisfies_computable_height_bounds_2_10 hA n hn⟩

theorem binary_form_s_unit_height_bound_from_parametrization : conjecture_a_implies_c := fun hU n hn => by
  obtain ⟨A, hA⟩ := exists_two_var_bound hU
  exact ⟨_, satisfies_computable_height_bounds_2_11 hA n hn⟩

theorem power_value_exponent_bound_from_parametrization : conjecture_a_implies_d := fun hU => by
  obtain ⟨A, hA⟩ := exists_two_var_bound hU
  exact implies_property_computable_height_bounds_2 (satisfies_computable_height_bounds_2_12 hA)

theorem uniform_height_implies_three_term_bound : bounded_height_one_fiftieth_implies_three_term_bound := fun h d => by
  obtain ⟨a, ha⟩ := exists_bound_function_computable_height_bounds_2 h
  exact ⟨_, scale_by_thousand_preserves ha d⟩

end computable_height_bounds_2
