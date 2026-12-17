module

public import Proofs.truncation_defect_bound
public import Proofs.group_action_lift_module

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (box_sum_membership)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule

open normed_smul_metric_space katet_metric_space Module

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {G : divisibility_structure W j}
  (T : ultrapower_structure (chosen_scalar_action_map W j) (mf_truncation G))

def low_level_map_evaluation_maps_and_complement_decomposition_3 (cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)) : T.N.F := T.low (select_good_mf G cartan_matrix_condition)

def parameterized_level_map (d₀ : ℕ) (cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)) : T.N.F := T.to_onnf_abbrev.to_module_map (select_good_mf G cartan_matrix_condition d₀)

def evaluation_map_with_params (D : dense_data_structure W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.to_onnf_abbrev.to_module_map (shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀)

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d₀ : ℕ}

include h hG

private theorem eventually_relation_at_top (d₀ : ℕ) :
    ∀ᶠ d in atTop, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (canonical_truncated_mf G d₀) (shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) (mf_truncation G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [bottom_equals h hG] using triple_relation_first_form h hG (cartan_matrix_condition := ⊥) bot_le hd

theorem relation_for_canonical_submodule (d₀ : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (parameterized_level_map T d₀ (local_data_structure_p_adic_valuation_galois_2 p d₀)) (evaluation_map_with_params T D η l d₀) :=
  (T.near_standard_preserves_order_and_limit (main_construction_properties_probabilistic_independence_bounds_3 h hG (unit_satisfies_eventually_identity_stabilized d₀)).1 (eventually_relation_at_top h hG d₀)).1

theorem relation_for_sub_le_canonical (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (parameterized_level_map T d₀ (local_data_structure_p_adic_valuation_galois_2 p d₀)) (evaluation_map_with_params T D η l d₀) (parameterized_level_map T d₀ cartan_matrix_condition) :=
  (T.near_standard_preserves_order_and_limit (main_construction_properties_probabilistic_independence_bounds_3 h hG (unit_satisfies_eventually_identity_stabilized d₀)).1 (eventually_relation_at_top h hG d₀)).2.1 _ (triple_relation_first_form h hG hB le_rfl)

theorem relation_for_low_level_sub_le_canonical (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (parameterized_level_map T d₀ (local_data_structure_p_adic_valuation_galois_2 p d₀)) (evaluation_map_with_params T D η l d₀) (low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition) := by
  refine (T.near_standard_preserves_order_and_limit (main_construction_properties_probabilistic_independence_bounds_3 h hG (unit_satisfies_eventually_identity_stabilized d₀)).1 (eventually_relation_at_top h hG d₀)).2.2 _ (monotone_submodule_construction h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact triple_relation_first_form h hG hB hd

theorem projection_decomposition_with_complement (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) :
    T.to_onnf_abbrev.to_module_map (select_good_mf G cartan_matrix_condition d₀ ⊞₂ shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) = parameterized_level_map T d₀ cartan_matrix_condition ⊞₂ evaluation_map_with_params T D η l d₀ := by
  refine (T.additive_inner_product_preserves_metric_and_group ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [bottom_equals h hG] using evaluation_additive_with_unit_shift h hG (cartan_matrix_condition := ⊥) bot_le hB hd

theorem projection_decomposition_via_kernel {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.to_onnf_abbrev.to_module_map (eventually_vanishing_lift D η l G φ) = parameterized_level_map T d₀ (LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d₀) ⊞₂ evaluation_map_with_params T D η l d₀ := by
  rw [vanishing_single_implies_eq h hG hφ hd]
  exact projection_decomposition_with_complement T h hG inf_le_right

theorem projection_of_bottom_is_zero_evaluation_maps_and_complement_decomposition_3 : low_level_map_evaluation_maps_and_complement_decomposition_3 T ⊥ = 0 := by
  rw [low_level_map_evaluation_maps_and_complement_decomposition_3, show select_good_mf G ⊥ = mf_truncation G from funext fun _ => bottom_equals h hG]
  exact T.limit_of_reference_is_zero

theorem projection_of_small_subspace_has_zero_component (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) : (low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition).step_mean = 0 := by
  refine T.preserved_under_asymptotic (monotone_submodule_construction h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (independence_support_nonneg h hG (cartan_matrix_condition := ⊥) (d := d) bot_le).1; rw [bottom_equals h hG] at h0
  rw [(independence_support_nonneg h hG (hB.trans (trunc_monotone hd))).1.step_mean, h0.step_mean, sub_zero]

theorem distance_formula_for_projections (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) :
    dist (low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition) (low_level_map_evaluation_maps_and_complement_decomposition_3 T h_cartan_matrix) ^ 2 = defect_log cartan_matrix_condition h_cartan_matrix := by
  rw [low_level_map_evaluation_maps_and_complement_decomposition_3, low_level_map_evaluation_maps_and_complement_decomposition_3, T.dist_low_squared_formula (monotone_submodule_construction h hG hB) (monotone_submodule_construction h hG hB') (r := √(defect_log cartan_matrix_condition h_cartan_matrix)) ?_,
    Real.sq_sqrt (distance_squared_nonnegative hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := trunc_monotone (p := p) hd
  exact ⟨measure_additivity_submodules h hG (hB.trans hm) (hB'.trans hm), distance_formula_via_sqrt h hG (hB.trans hm) (hB'.trans hm)⟩

theorem orthogonal_projections_are_orthogonal (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (leading_coeff_det : cartan_matrix_condition ⊓ h_cartan_matrix = ⊥) :
    fin_sum_inclusion (low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition) (low_level_map_evaluation_maps_and_complement_decomposition_3 T h_cartan_matrix) = 0 := by
  have hn : ∀ {B}, B ≤ local_data_structure_p_adic_valuation_galois_2 p d₀ → p_adic_norm_formula (low_level_map_evaluation_maps_and_complement_decomposition_3 T B) ^ 2 = defect_log B ⊥ := fun hB => by
    rw [p_adic_norm_formula, ← projection_of_bottom_is_zero_evaluation_maps_and_complement_decomposition_3 T h hG]; exact distance_formula_for_projections T h hG hB bot_le
  unfold fin_sum_inclusion
  rw [hn hB, hn hB', distance_formula_for_projections T h hG hB hB']
  simp only [defect_log]
  rw [inf_bot_eq, inf_bot_eq, leading_coeff_det, finrank_bot]
  push_cast; ring

theorem projection_preserves_direct_sum (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (leading_coeff_det : cartan_matrix_condition ⊓ h_cartan_matrix = ⊥) :
    low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition ⊞₂ low_level_map_evaluation_maps_and_complement_decomposition_3 T h_cartan_matrix = low_level_map_evaluation_maps_and_complement_decomposition_3 T (cartan_matrix_condition ⊔ h_cartan_matrix) := by
  refine T.double_quotient_identity (monotone_submodule_construction h hG hB) (monotone_submodule_construction h hG hB') (monotone_submodule_construction h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := trunc_monotone (p := p) hd
  exact ⟨measure_additivity_submodules h hG (hB.trans hm) (hB'.trans hm),
    (join_decomposition_and_evaluation_additivity h hG (hB.trans hm) (hB'.trans hm) leading_coeff_det le_rfl).1⟩

theorem complement_projection_additivity (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (leading_coeff_det : cartan_matrix_condition ⊓ h_cartan_matrix = ⊥) :
    low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition ⊞₂ parameterized_level_map T d₀ h_cartan_matrix = parameterized_level_map T d₀ (cartan_matrix_condition ⊔ h_cartan_matrix) := by
  have e : ∀ᶠ d in atTop, select_good_mf G cartan_matrix_condition d ⊞₂ select_good_mf G h_cartan_matrix d₀ = select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d₀ ⊞₂ mf_truncation G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (join_decomposition_and_evaluation_additivity h hG hB hB' leading_coeff_det hd).1
  have ha := (box_sum_membership (mf_truncation G) (select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d₀)).congr (e.mono fun _ h => h.symm)
  rw [low_level_map_evaluation_maps_and_complement_decomposition_3, parameterized_level_map, T.low_add_eq_add_low (monotone_submodule_construction h hG hB) ha ?_, T.limit_respects_eventual_equality ha e, ← T.nonzero_determinant_implies_nonzero_low_vector]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (join_decomposition_and_evaluation_additivity h hG hB hB' leading_coeff_det hd).2

theorem orthogonality_of_complement_projection_and_fixed (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (leading_coeff_det : cartan_matrix_condition ⊓ h_cartan_matrix = ⊥)
    (sup : cartan_matrix_condition ⊔ h_cartan_matrix = local_data_structure_p_adic_valuation_galois_2 p d₀) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition) (parameterized_level_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) := by
  have o := relation_for_canonical_submodule T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.smooth_add_assoc (relation_for_low_level_sub_le_canonical T h hG hB).symm (relation_for_sub_le_canonical T h hG hB').symm,
    complement_projection_additivity T h hG hB hB' leading_coeff_det, sup]
  exact o

theorem nonnegativity_of_pairing_evaluation_maps_and_complement_decomposition (hB : cartan_matrix_condition ≤ h_cartan_matrix) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) :
    0 ≤ fin_sum_inclusion (low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition) (parameterized_level_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) := by
  rw [← projection_decomposition_with_complement T h hG hB']
  refine T.inner_product_inequality_limit_limit_map_properties_3 (monotone_submodule_construction h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [height_zero_under_degree_bound h hG hB hB' hd, ← bottom_equals h hG, height_zero_under_degree_bound h hG bot_le hB' hd, sub_zero]

theorem distance_formula_for_complement_projections (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) :
    dist (parameterized_level_map T d₀ cartan_matrix_condition ⊞₂ evaluation_map_with_params T D η l d₀) (parameterized_level_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) ^ 2 = defect_log cartan_matrix_condition h_cartan_matrix := by
  rw [(relation_for_canonical_submodule T h hG d₀).symm.shift_preserves_distance_orthogonal_shift_algebra (relation_for_sub_le_canonical T h hG hB).symm (relation_for_sub_le_canonical T h hG hB').symm,
    parameterized_level_map, parameterized_level_map, (T.additive_inner_product_preserves_metric_and_group (u := select_good_mf G cartan_matrix_condition d₀) (u' := select_good_mf G h_cartan_matrix d₀) ?_).1, distance_formula_via_sqrt h hG hB hB',
    Real.sq_sqrt (distance_squared_nonnegative hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact evaluation_additive_on_two_filtration_elements h hG hB hB' hd

theorem complementary_pairing_vanishes (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (sup : cartan_matrix_condition ⊔ h_cartan_matrix = local_data_structure_p_adic_valuation_galois_2 p d₀) :
    fin_sum_inclusion (parameterized_level_map T d₀ cartan_matrix_condition ⊞₂ evaluation_map_with_params T D η l d₀) (parameterized_level_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) = 0 := by
  have o := relation_for_canonical_submodule T h hG d₀
  have hn : ∀ {B}, B ≤ local_data_structure_p_adic_valuation_galois_2 p d₀ → p_adic_norm_formula (parameterized_level_map T d₀ B ⊞₂ evaluation_map_with_params T D η l d₀) ^ 2 = defect_log B (local_data_structure_p_adic_valuation_galois_2 p d₀) :=
    fun hB => by
      rw [p_adic_norm_formula, ← show parameterized_level_map T d₀ (local_data_structure_p_adic_valuation_galois_2 p d₀) ⊞₂ evaluation_map_with_params T D η l d₀ = 0 from o]
      exact distance_formula_for_complement_projections T h hG hB le_rfl
  unfold fin_sum_inclusion
  rw [hn hB, hn hB', distance_formula_for_complement_projections T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq cartan_matrix_condition h_cartan_matrix
  rw [sup] at e
  simp only [defect_log]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (local_data_structure_p_adic_valuation_galois_2 p d₀) : ℝ) +
      finrank (ZMod p) (cartan_matrix_condition ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) =
    finrank (ZMod p) cartan_matrix_condition + finrank (ZMod p) h_cartan_matrix := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem parallelogram_law_for_projections (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) :
    (parameterized_level_map T d₀ cartan_matrix_condition ⊞₂ evaluation_map_with_params T D η l d₀) ⊞₂ (parameterized_level_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) =
      T.to_onnf_abbrev.to_module_map (select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d₀ ⊞₂ select_good_mf G (cartan_matrix_condition ⊓ h_cartan_matrix) d₀) ⊞₂ evaluation_map_with_params T D η l d₀ ⊞₂
        evaluation_map_with_params T D η l d₀ := by
  have o := (relation_for_canonical_submodule T h hG d₀).symm
  have kX := (relation_for_sub_le_canonical T h hG hB).symm; have kY := (relation_for_sub_le_canonical T h hG hB').symm
  have e : parameterized_level_map T d₀ h_cartan_matrix ⊞₂ parameterized_level_map T d₀ cartan_matrix_condition = T.to_onnf_abbrev.to_module_map (select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d₀ ⊞₂ select_good_mf G (cartan_matrix_condition ⊓ h_cartan_matrix) d₀) := by
    rw [op_commutativity, ← (pairing_and_lattice_formula h hG hB hB').2]
    refine ((T.additive_inner_product_preserves_metric_and_group ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact evaluation_additive_on_two_filtration_elements h hG hB hB' hd
  rw [← o.smooth_add_assoc (o.between_add_closed kX o.mirror_point_n) kY,
    op_commutativity (parameterized_level_map T d₀ cartan_matrix_condition ⊞₂ evaluation_map_with_params T D η l d₀) (parameterized_level_map T d₀ h_cartan_matrix), ← o.smooth_add_assoc kY kX, e]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
