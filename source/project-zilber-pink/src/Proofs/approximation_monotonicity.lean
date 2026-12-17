import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (good_polynomial_condition_approximation_framework)
open bounded_height_framework.G (seminorm_structure)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count size_is_at_least_one_unitary_approximation_setup)

namespace finite_evaluation_and_pair_bound
variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : main_data_bundle K dep τ}

theorem mono_right_2 (ops : lattice_operations_closure) (hN : K.parameter_constraints_scaled_element_existence) (hS : CoefficientData K dep τ) {T : A.M.Sub Unit}
    {U : uniform_submodule_family K dep} {ϱ bound_3 : ℝ} {c c' : ℕ} (h : a.growth_bounds_and_global_properties T U ϱ c) (h_kernel_cond : ϱ ≤ bound_3) (hc : c ≤ c') :
    a.growth_bounds_and_global_properties T U bound_3 c' :=
  (ops a hN hS T T U U ϱ bound_3 c c' h).1 h_kernel_cond hc

theorem approximation_of_evaluation_polynomial_approximation_monotonicity (ops : lattice_operations_closure) (hN : K.parameter_constraints_scaled_element_existence) (hS : CoefficientData K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → uniform_submodule_family K dep) (ϱ : ℝ) (c : ℕ) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation fun i => a.growth_bounds_and_global_properties (f i) (U i) ϱ c) (hc : expression_node_count x * (c + 1) ≤ K.Q ^ 9) :
    a.growth_bounds_and_global_properties (x.eval f) (fun P E => x.eval fun i => U i P E)
      (expression_node_count x * ϱ + ((expression_node_count x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (expression_node_count x * (c + 1) - 1) := by
  induction x with
  | atom i => exact mono_right_2 ops hN hS hx (by simp [expression_node_count]) (by simp [expression_node_count])
  | sup x y ihx ihy =>
    have hw : expression_node_count (boolean_formula.sup x y) = expression_node_count x + expression_node_count y := rfl
    have hpx : 0 < expression_node_count x * (c + 1) := Nat.mul_pos (size_is_at_least_one_unitary_approximation_setup x) c.succ_pos
    have hpy : 0 < expression_node_count y * (c + 1) := Nat.mul_pos (size_is_at_least_one_unitary_approximation_setup y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine mono_right_2 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : expression_node_count (boolean_formula.inf x y) = expression_node_count x + expression_node_count y := rfl
    have hpx : 0 < expression_node_count x * (c + 1) := Nat.mul_pos (size_is_at_least_one_unitary_approximation_setup x) c.succ_pos
    have hpy : 0 < expression_node_count y * (c + 1) := Nat.mul_pos (size_is_at_least_one_unitary_approximation_setup y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine mono_right_2 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem approximation_distance_bound_auxiliary_construction_conditions (density_zero_filter : is_sieve) (hR : implies_filtration_step_properties) (box : main_approximation_existence_statement) (ops : lattice_operations_closure)
    (hN : K.parameter_constraints_scaled_element_existence) (hS : CoefficientData K dep τ) {T T' : A.M.Sub Unit} {U : uniform_submodule_family K dep} {ϱ bound_3 : ℝ}
    {c c' : ℕ} (hT : a.growth_bounds_and_global_properties T U ϱ c) (hT' : a.growth_bounds_and_global_properties T' U bound_3 c') (hcc : c + c' ≤ K.Q ^ 9) :
    valued_lattice.D1_lt_d T T' ≤ 2 * (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ bound_3 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have weighted_monomial_function : K.S.compatible_family_truncated_gauge_approximation a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.canonical_lift_to_function a.indexed_family_indep (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.sieve_constant.1).trans hN.sieve_constant.2.1
  have h_card_bound_10 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h_sub_ne_zero : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.q_lower_bound; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.q_lower_bound; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_meromorphic_entries, hP₁, hP₂⟩ := (density_zero_filter K.S).sieve_bilinear_field ((density_zero_filter K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right h_card_bound_10 hμ
    push_cast at hm ⊢
    linarith [hN.jacobian_u_bound_exp])
  obtain ⟨E, hE⟩ := weighted_monomial_function P h_meromorphic_entries
  have h_k_exists_3 : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E h_k_exists_3
  have hd₂ := hP₂ E h_k_exists_3
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 (A.truncated_composition_in_kernel P (T ⊔ T')) (U P E)
  have v₂ := valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 (A.truncated_composition_in_kernel P (T ⊓ T')) (U P E)
  have r₁ : valued_lattice.val (A.truncated_composition_in_kernel P (T ⊔ T')) = valued_lattice.val (T ⊔ T') := A.preserves_lattice_configuration_box_element P _
  have r₂ : valued_lattice.val (A.truncated_composition_in_kernel P (T ⊓ T')) = valued_lattice.val (T ⊓ T') := A.preserves_lattice_configuration_box_element P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change valued_lattice.val (T ⊔ T') - valued_lattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end finite_evaluation_and_pair_bound

theorem main_result_41 : implication_chain_f_sieve_bilinear_intersection_axioms := by
  intro density_zero_filter hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ bound_3 c c' hT hT' hcc =>
    finite_evaluation_and_pair_bound.approximation_distance_bound_auxiliary_construction_conditions density_zero_filter hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine finite_evaluation_and_pair_bound.mono_right_2 ops hN hS (finite_evaluation_and_pair_bound.approximation_of_evaluation_polynomial_approximation_monotonicity ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ expression_node_count x := by exact_mod_cast size_is_at_least_one_unitary_approximation_setup x
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
