import Proofs.height_degree_bounds
import Proofs.degree_monotone_predicates
import Proofs.combinatorial_config_cardinality
import Proofs.witt_vector_ideal_weight
import Proofs.valuation_filtration_chain

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

namespace iterated_growth_contradiction

theorem vector_height_nonneg {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤
    conductor_sum c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i =>
      div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold conductor_sum
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith

theorem tower_at_least_one (hG : tower_self_le_proposition) (d n : ℕ) : ∀ s L, 1 ≤ main_product d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [main_product]
    have h₁ : 1 ≤ 2 ^ 2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (tower_level_definition d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂)
          (tower_at_least_one hG d n s (L + step_increment_witt_vector_valuation_filtration_3 d))

theorem main_composite_result_iterated_growth_contradiction (hS : height_bound_monotonicity_number_field_height_approximation) (hG : tower_self_le_proposition) (hO : flat_witt_coefficient_bounds)
    (morphism_evaluation_at_points : ∀ d, height_sum_bound_field_jacobian_criterion_main_3 d (step_three d 3))
    (hC : height_bound_power_basis_field_jacobian_criterion_main_2) : contradiction_statement_witt_vector_valuation_filtration_3 := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs log_height_upper_bound_height_bounds_and_monotonicity hst _ _ left_kernel_of_one_minus_eps
    have z := morphism_evaluation_at_points d k d (2 ^ 2 ^ L) 𝓛 c (charpoly_coeff_vector k d x₀) le_rfl log_height_upper_bound_height_bounds_and_monotonicity hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (max_exponent d n 0 L)).1
    have hc0 := vector_height_nonneg c
    have : (step_three d 3 (2 ^ 2 ^ L) : ℝ) * conductor_sum c ≤
        (main_product d n 0 L : ℝ) * (conductor_sum c + height_bound_function_number_field_height_approximation (max_exponent d n 0 L) k) := by
      rw [main_product]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs log_height_upper_bound_height_bounds_and_monotonicity hst hL hX left_kernel_of_one_minus_eps
    have max_exponent_bound := ((hS k).2 (max_exponent d n (s + 1) L)).1
    have m₁ : height_bound_function_number_field_height_approximation (2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L) k ≤ height_bound_function_number_field_height_approximation (max_exponent d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [max_exponent]; exact le_max_left _ _)
    have m₂ : height_bound_function_number_field_height_approximation (max_exponent d n s (L + step_increment_witt_vector_valuation_filtration_3 d)) k ≤
        height_bound_function_number_field_height_approximation (max_exponent d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [max_exponent]; exact le_max_right _ _)
    have hc0 := vector_height_nonneg c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have sl2_triple_module_conversion : (1 : ℝ) ≤ (((tower_level_definition d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have weighted_summable_submodule : (1 : ℝ) ≤ (main_product d n s (L + step_increment_witt_vector_valuation_filtration_3 d) : ℝ) := by
      exact_mod_cast tower_at_least_one hG d n s (L + step_increment_witt_vector_valuation_filtration_3 d)
    rw [main_product, Nat.cast_mul, Nat.cast_mul] at left_kernel_of_one_minus_eps
    set A : ℝ := ((2 ^ 2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L : ℕ) : ℝ)
    set B : ℝ := (((tower_level_definition d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (main_product d n s (L + step_increment_witt_vector_valuation_filtration_3 d) : ℝ)
    set X : ℝ := conductor_sum c + height_bound_function_number_field_height_approximation (max_exponent d n (s + 1) L) k
    have schwarz_form_and_metric_smoothness : 0 ≤ X := by linarith
    have bounded_equivalence_extension : 1 ≤ B * Fs := by nlinarith
    have step : A * (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L) k) ≤ ht x₀ :=
      calc A * (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) schwarz_form_and_metric_smoothness) bounded_equivalence_extension
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := left_kernel_of_one_minus_eps
    obtain ⟨witness_and_props, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs log_height_upper_bound_height_bounds_and_monotonicity hst hL hX step
    refine ih (L + step_increment_witt_vector_valuation_filtration_3 d) x₀ witness_and_props c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : conductor_sum c' + height_bound_function_number_field_height_approximation (max_exponent d n s (L + step_increment_witt_vector_valuation_filtration_3 d)) k ≤ B * X := by
      have e : B * X = B * conductor_sum c + B * height_bound_function_number_field_height_approximation (max_exponent d n (s + 1) L) k := by ring
      have : height_bound_function_number_field_height_approximation (max_exponent d n (s + 1) L) k ≤ B * height_bound_function_number_field_height_approximation (max_exponent d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) sl2_triple_module_conversion
      linarith
    calc Fs * (conductor_sum c' + height_bound_function_number_field_height_approximation (max_exponent d n s (L + step_increment_witt_vector_valuation_filtration_3 d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) schwarz_form_and_metric_smoothness)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := left_kernel_of_one_minus_eps

theorem witness_condition_from_contradiction (hS : height_bound_monotonicity_number_field_height_approximation) (derivation_coefficient_uniqueness : contradiction_statement_witt_vector_valuation_filtration_3) : witness_condition_proposition := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := main_product r n r (r + n + 2)
  set E := max_exponent r n r (r + n + 2)
  have group_action_jet_smoothness : 1 ≤ height_bound_function_number_field_height_approximation E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * height_bound_function_number_field_height_approximation E k := by positivity
  obtain ⟨h_extra_11, h_height_lower⟩ := height_lower_bound_witt_vector_valuation_filtration_3_2 F n x _ hY hlt
  obtain ⟨𝓛, c, hs, lattice_bound, hc, h_jacobian_nonvanishing⟩ := lattice_existence_holds k r
  have hsize : 𝓛.size_parameter_class (2 ^ 2 ^ (r + n + 2)) := lattice_index_monotonicity _ 0 𝓛 0 _ (Nat.zero_le _) lattice_bound
  refine derivation_coefficient_uniqueness k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (h_jacobian_nonvanishing _) le_rfl h_extra_11 ?_
  rw [hc]
  push_cast at h_height_lower ⊢
  have norm_quotient_bound : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem tower_monotone_in_L {d n L L' : ℕ} (h : L ≤ L') : iterated_growth_bound_witt_vector_valuation_filtration_3 d n L ≤
    iterated_growth_bound_witt_vector_valuation_filtration_3 d n L' := by
  unfold iterated_growth_bound_witt_vector_valuation_filtration_3 explicit_constant_formula_witt_vector_valuation_filtration_3
  gcongr

theorem multi_term_inequality_bound (hF : product_upper_bound_witt_vector_valuation_filtration_3) {r n : ℕ} (hr : 0 < r) :
    2 * main_product r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      max_exponent r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := factorial_power_growth_bound r n hr
  set A := iterated_growth_bound_witt_vector_valuation_filtration_3 r n (r + n + 2 + (r + 1) * step_increment_witt_vector_valuation_filtration_3 r)
  constructor
  · calc 2 * main_product r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by
          gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc max_exponent r n r (r + n + 2) ≤ 2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 r n (r + n + 2 + r * step_increment_witt_vector_valuation_filtration_3 r) :=
          bound_on_opaque_function_main _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (tower_monotone_in_L (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end iterated_growth_contradiction

open iterated_growth_contradiction in
theorem chain_hypotheses_module_instance : iterated_growth_contradiction := by
  intro hS hF hN morphism_evaluation_at_points hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have h_growth_tower_le := growth_hierarchy_implies_tower_self_le hF
  have sizes := growth_hierarchy_implies_tower_bound hF
  have derivation_coefficient_uniqueness := main_composite_result_iterated_growth_contradiction hS h_growth_tower_le (power_bound_module_instance hS hN hD h_growth_tower_le sizes lattice_index_monotonicity) morphism_evaluation_at_points hC
  obtain ⟨hC', hB'⟩ := multi_term_inequality_bound (main_result_chain_implies_product_upper_bound (growth_hierarchy_implies_tower_monotone hF) sizes) (n := n) hr
  have h := witness_condition_from_contradiction hS derivation_coefficient_uniqueness r n k F hd x h0 h1
  have l1 := ((hS k).2 (max_exponent r n r (r + n + 2))).1
  have q_times_H1_times_exp_le_H1_pi := ((hS k).2 (max_exponent r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * main_product r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * main_product r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : height_bound_function_number_field_height_approximation (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k +
          (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [height_bound_function_number_field_height_approximation, normalized_log_discriminant_algebraic_number_theory_minkowski]; ring
  refine h.trans ?_
  rw [← e]
  gcongr

end bounded_height_framework.witt_vector_valuation_filtration
