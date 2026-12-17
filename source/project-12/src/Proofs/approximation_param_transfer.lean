import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block solution_structure_valuation_derivation_core)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_at_least_one)

namespace main_data_bundle
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : main_data_bundle K dep τ}

theorem approximation_monotone_in_params (ops : condition_approx_monotone_and_union) (hN : K.parameter_constraints_scaled_element_existence) (hS : valid_index_config K dep τ) {T : A.M.Sub Unit} {U : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)}
    {ϱ bound_3 : ℝ} {c c' : ℕ} (h : a.growth_bounds_and_global_properties T U ϱ c) (h_kernel_cond : ϱ ≤ bound_3) (hc : c ≤ c') : a.growth_bounds_and_global_properties T U bound_3 c' :=
  (ops a hN hS T T U U ϱ bound_3 c c' h).1 h_kernel_cond hc

theorem approximation_of_linear_combination_auxiliary_construction_conditions (ops : condition_approx_monotone_and_union) (hN : K.parameter_constraints_scaled_element_existence) (hS : valid_index_config K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)) (ϱ : ℝ) (c : ℕ) (x : boolean_formula α) (hx : x.holds_free_lattice_evaluation fun i => a.growth_bounds_and_global_properties (f i) (U i) ϱ c)
    (hc : expression_node_count x * (c + 1) ≤ K.Q ^ 9) :
    a.growth_bounds_and_global_properties (x.eval f) (fun P E => x.eval fun i => U i P E)
      (expression_node_count x * ϱ + ((expression_node_count x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (expression_node_count x * (c + 1) - 1) := by
  induction x with
  | atom i => exact approximation_monotone_in_params ops hN hS hx (by simp [expression_node_count]) (by simp [expression_node_count])
  | sup x y ihx ihy =>
    have hw : expression_node_count (boolean_formula.sup x y) = expression_node_count x + expression_node_count y := rfl
    have hpx : 0 < expression_node_count x * (c + 1) := Nat.mul_pos (node_count_at_least_one x) c.succ_pos
    have hpy : 0 < expression_node_count y * (c + 1) := Nat.mul_pos (node_count_at_least_one y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine approximation_monotone_in_params ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : expression_node_count (boolean_formula.inf x y) = expression_node_count x + expression_node_count y := rfl
    have hpx : 0 < expression_node_count x * (c + 1) := Nat.mul_pos (node_count_at_least_one x) c.succ_pos
    have hpy : 0 < expression_node_count y * (c + 1) := Nat.mul_pos (node_count_at_least_one y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine approximation_monotone_in_params ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem approximation_distance_bound_auxiliary_construction_conditions (trivial_opaque_structure_instance : bundled_ten_property_structure) (hR : dependency_implies_structure) (hF : existence_of_approximation_with_transfer) (ops : condition_approx_monotone_and_union) (hN : K.parameter_constraints_scaled_element_existence)
    (hS : valid_index_config K dep τ) {T T' : A.M.Sub Unit} {U : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)} {ϱ bound_3 : ℝ} {c c' : ℕ}
    (hT : a.growth_bounds_and_global_properties T U ϱ c) (hT' : a.growth_bounds_and_global_properties T' U bound_3 c') (hcc : c + c' ≤ K.Q ^ 9) :
    valued_lattice.join_meet_val_diff T T' ≤ 2 * (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ bound_3 c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, h_b3_exists, h₃⟩ :=
    (hF K hN a.F a.F a.canonical_lift_to_function 1 a.indexed_family_indep (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := trivial_opaque_structure_instance.var
  have hμ : 0 ≤ K.μ := hN.sieve_constant.1.trans hN.sieve_constant.2.1
  have h_card_bound_5 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have lam_ge_hundred := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 9) (j := 60) (by norm_num)
    have h1 := hN.q_pow_ge_one_nat 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_meromorphic_entries, theta_in_nonunits⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra kernel_nonzero_3
    push_neg at kernel_nonzero_3
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => kernel_nonzero_3 P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right h_card_bound_5 hμ
    linarith [hN.lemma_nat_inequality]
  have hP₁ := h₁ P h_meromorphic_entries fun h => theta_in_nonunits (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P h_meromorphic_entries fun h => theta_in_nonunits (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P h_meromorphic_entries fun h => theta_in_nonunits (Finset.mem_union_right _ h)
  have h_k_exists := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.normalized_squared_norm.1])
  have hd₁ := hP₁.2 E h_k_exists
  have hd₂ := hP₂.2 E h_k_exists
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 (A.red P (T ⊔ T')) (U P E)
  have v₂ := valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 (A.red P (T ⊓ T')) (U P E)
  have r₁ : valued_lattice.val (A.red P (T ⊔ T')) = valued_lattice.val (T ⊔ T') := A.preserves_lattice_configuration_box_element P _
  have r₂ : valued_lattice.val (A.red P (T ⊓ T')) = valued_lattice.val (T ⊓ T') := A.preserves_lattice_configuration_box_element P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show valued_lattice.val (T ⊔ T') - valued_lattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end main_data_bundle

theorem main_result_10 : implication_chain_i_main_implication_chain_2 := by
  intro trivial_opaque_structure_instance hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ bound_3 c c' hT hT' hcc =>
    main_data_bundle.approximation_distance_bound_auxiliary_construction_conditions trivial_opaque_structure_instance hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine main_data_bundle.approximation_monotone_in_params ops hN hS (main_data_bundle.approximation_of_linear_combination_auxiliary_construction_conditions ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ expression_node_count x := by exact_mod_cast node_count_at_least_one x
  nlinarith

end bounded_height_framework.E.scale_params
