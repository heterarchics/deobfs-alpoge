module

public import Proofs.module_element_vanishing_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space Module

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem trunc_monotone {d d' : ℕ} (h : d ≤ d') : local_data_structure_p_adic_valuation_galois_2 p d ≤ local_data_structure_p_adic_valuation_galois_2 p d' := conditional_lift_independence.trunc_monotone h

theorem mem_trunc_iff_support_subset {d : ℕ} {v : finsupp_zmod_p p} : v ∈ local_data_structure_p_adic_valuation_galois_2 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem single_mem_trunc {i d : ℕ} (h : i < d) : e p i ∈ local_data_structure_p_adic_valuation_galois_2 p d :=
  mem_trunc_iff_support_subset.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem eventually_in_trunc (v : finsupp_zmod_p p) : ∀ᶠ d in atTop, v ∈ local_data_structure_p_adic_valuation_galois_2 p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => mem_trunc_iff_support_subset.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance trunc_module_finite (d : ℕ) : Module.Finite (ZMod p) (local_data_structure_p_adic_valuation_galois_2 p d) := by
  rw [local_data_structure_p_adic_valuation_galois_2, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem sup_ker_eq_trunc {d : ℕ} {cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)} (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) {φ : complex_structure_matrix p}
    {v : finsupp_zmod_p p} (boolean_component_weight : v ∈ cartan_matrix_condition) (hφ : φ v ≠ 0) : cartan_matrix_condition ⊔ LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d = local_data_structure_p_adic_valuation_galois_2 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (cartan_matrix_condition.smul_mem _ boolean_component_weight)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB boolean_component_weight))⟩)
  simp [LinearMap.mem_ker, hφ]

def defect_log (cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) : ℝ :=
  (finrank (ZMod p) cartan_matrix_condition + finrank (ZMod p) h_cartan_matrix -
    2 * finrank (ZMod p) (cartan_matrix_condition ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p))) * Real.log p

abbrev box_condition_evaluation_maps_and_complement_decomposition (j d : ℕ) (u : W.M.F) : Prop := stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) u

theorem box_condition_evaluation_maps_and_complement_decomposition.mono {d d' : ℕ} {u : W.M.F} (h : box_condition_evaluation_maps_and_complement_decomposition j d u) (hd : d ≤ d') : box_condition_evaluation_maps_and_complement_decomposition j d' u :=
  stabilizer_of_coloring.mono h <| conditional_lift_independence.depends_on_implies_membership fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem box_condition_evaluation_maps_and_complement_decomposition.box {d : ℕ} {u u' : W.M.F} (h : box_condition_evaluation_maps_and_complement_decomposition j d u) (h' : box_condition_evaluation_maps_and_complement_decomposition j d u') :
    box_condition_evaluation_maps_and_complement_decomposition j d (u ⊞₂ u') := fun g hg => by rw [smul_add_distributive, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem indep_construction_elements (d : ℕ) : Indep (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p j)) (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) :=
  indep_of_disjoint_index_sets (conditional_lift_independence.depends_on_support_subset even_embedding Finsupp.support_single_subset)
    (conditional_lift_independence.depends_on_projection _)
    (conditional_lift_independence.disjoint_image_under_shift (s := {d}) (t := Finset.range d) (by simp))

theorem teichmuller_nonzero (d : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p j) ≠ 0 := by
  rw [conditional_lift_independence.coeff_of_single]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d₀ d : ℕ}

include h hG

theorem membership_in_filtered_submodule (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) : box_condition_evaluation_maps_and_complement_decomposition j d (select_good_mf G cartan_matrix_condition d) := (independence_support_nonneg h hG hB).2.1

private theorem successor_step_filtration_and_decomposition (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) {u : W.M.F} (hu : box_condition_evaluation_maps_and_complement_decomposition j d u) :
    fin_sum_inclusion (select_good_mf G cartan_matrix_condition (d + 1)) u = fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) u ∧
      select_good_mf G cartan_matrix_condition (d + 1) ⊞₂ u = G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d)) ⊞₂ (select_good_mf G cartan_matrix_condition d ⊞₂ u) := by
  have read := (hG.G_up_properties h j.le_succ).1
  have hN : is_nonpositive_on_special_set (G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d))) := read.valid_implies_well_formed _ (conditional_lift_independence.composed_map_independence 1 d)
  have := pythagorean_indep_families (indep_construction_elements d) hN (fun q _ => (zero_cone_shift_subtraction_properties q).le) (by rwa [op_zero_right])
    (read.eqv.span_implies (conditional_lift_independence.composed_map_independence 1 d)) (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) (membership_in_filtered_submodule h hG hB) hu
  rw [midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add, op_zero_right] at this
  rw [recursive_step_probabilistic_independence_bounds h hG hB, op_commutativity (select_good_mf G cartan_matrix_condition d)]
  exact this.2

theorem filtration_value_stable_above_d0 (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) {u : W.M.F} (hu : box_condition_evaluation_maps_and_complement_decomposition j d₀ u) (hd : d₀ ≤ d) :
    fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) u = fin_sum_inclusion (select_good_mf G cartan_matrix_condition d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(successor_step_filtration_and_decomposition h hG (hB.trans (trunc_monotone hd)) (box_condition_evaluation_maps_and_complement_decomposition.mono hu hd)).1, ih]

theorem equality_preserved_across_filtration_levels (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) {u u' : W.M.F} (hu : box_condition_evaluation_maps_and_complement_decomposition j d₀ u)
    (hu' : box_condition_evaluation_maps_and_complement_decomposition j d₀ u') (e : select_good_mf G cartan_matrix_condition d₀ ⊞₂ u = select_good_mf G h_cartan_matrix d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    select_good_mf G cartan_matrix_condition d ⊞₂ u = select_good_mf G h_cartan_matrix d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(successor_step_filtration_and_decomposition h hG (hB.trans (trunc_monotone hd)) (box_condition_evaluation_maps_and_complement_decomposition.mono hu hd)).2,
      (successor_step_filtration_and_decomposition h hG (hB'.trans (trunc_monotone hd)) (box_condition_evaluation_maps_and_complement_decomposition.mono hu' hd)).2, ih]

theorem distance_formula_via_sqrt (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    dist (select_good_mf G cartan_matrix_condition d) (select_good_mf G h_cartan_matrix d) = √(defect_log cartan_matrix_condition h_cartan_matrix) := by
  have h1 := (pairing_and_lattice_formula h hG hB hB').1
  have h2 := (pairing_and_lattice_formula h hG hB hB).1
  have h3 := (pairing_and_lattice_formula h hG hB' hB').1
  rw [entropy_decomposition_determinant.normed_smul_metric_space.norm_sq_eq_sq_norm, inf_idem] at h2 h3
  rw [fin_sum_inclusion] at h1
  have e : dist (select_good_mf G cartan_matrix_condition d) (select_good_mf G h_cartan_matrix d) ^ 2 = defect_log cartan_matrix_condition h_cartan_matrix := by
    rw [defect_log]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem distance_squared_nonnegative (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d) : 0 ≤ defect_log cartan_matrix_condition h_cartan_matrix := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : cartan_matrix_condition ⊓ h_cartan_matrix ≤ cartan_matrix_condition))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : cartan_matrix_condition ⊓ h_cartan_matrix ≤ h_cartan_matrix))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem submodule_evaluation_formula (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hd : d₀ ≤ d) :
    fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d₀) = d₀ * (j * log_ratio_expr η) := by
  rw [← bottom_equals h hG, filtration_value_stable_above_d0 h hG bot_le (membership_in_filtered_submodule h hG hB) hd, (pairing_and_lattice_formula h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem evaluation_additive_on_two_filtration_elements (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hd : d₀ ≤ d) :
    fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d₀ ⊞₂ select_good_mf G h_cartan_matrix d₀) =
      fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d₀) + fin_sum_inclusion (mf_truncation G d) (select_good_mf G h_cartan_matrix d₀) := by
  rw [← bottom_equals h hG, filtration_value_stable_above_d0 h hG bot_le (box_condition_evaluation_maps_and_complement_decomposition.box (membership_in_filtered_submodule h hG hB) (membership_in_filtered_submodule h hG hB')) hd,
    filtration_value_stable_above_d0 h hG bot_le (membership_in_filtered_submodule h hG hB) hd, filtration_value_stable_above_d0 h hG bot_le (membership_in_filtered_submodule h hG hB') hd, bottom_equals h hG]
  exact measure_additivity_submodules h hG hB hB'

theorem join_decomposition_and_evaluation_additivity (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (leading_coeff_det : cartan_matrix_condition ⊓ h_cartan_matrix = ⊥)
    (hd : d₀ ≤ d) : select_good_mf G cartan_matrix_condition d ⊞₂ select_good_mf G h_cartan_matrix d₀ = select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d₀ ⊞₂ mf_truncation G d ∧
    fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d ⊞₂ select_good_mf G h_cartan_matrix d₀) =
      fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d) + fin_sum_inclusion (mf_truncation G d) (select_good_mf G h_cartan_matrix d₀) := by
  have one : select_good_mf G cartan_matrix_condition d ⊞₂ select_good_mf G h_cartan_matrix d₀ = select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d₀ ⊞₂ mf_truncation G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(pairing_and_lattice_formula h hG hB hB').2, leading_coeff_det, bottom_equals h hG]
    | succ d hd ih =>
      rw [← bottom_equals h hG] at ih ⊢
      rw [(successor_step_filtration_and_decomposition h hG (hB.trans (trunc_monotone hd)) (box_condition_evaluation_maps_and_complement_decomposition.mono (membership_in_filtered_submodule h hG hB') hd)).2, ih,
        op_commutativity (select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d₀) (select_good_mf G ⊥ (d + 1)),
        (successor_step_filtration_and_decomposition h hG bot_le (box_condition_evaluation_maps_and_complement_decomposition.mono (membership_in_filtered_submodule h hG (sup_le hB hB')) hd)).2,
        op_commutativity (select_good_mf G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, fin_sum_inclusion x (x ⊞₂ y) = p_adic_norm_formula x ^ 2 + fin_sum_inclusion x y := fun x y => by
    rw [fin_sum_inclusion, dist_op_right, norm_sq_expansion]; ring
  rw [one, op_commutativity, bs, ← entropy_decomposition_determinant.normed_smul_metric_space.norm_sq_eq_sq_norm, ← bottom_equals h hG,
    (pairing_and_lattice_formula h hG bot_le bot_le).1, (pairing_and_lattice_formula h hG bot_le (hB.trans (trunc_monotone hd))).1, bottom_equals h hG,
    submodule_evaluation_formula h hG (sup_le hB hB') hd, submodule_evaluation_formula h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem unit_satisfies_eventually_identity_stabilized (d : ℕ) : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (1 : transfer_structure_congruence p j) d := conditional_lift_independence.is_rational_identity d

theorem unit_plus_shift_is_zero (d₀ : ℕ) : shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀ ⊞₂ canonical_truncated_mf G d₀ = 0 :=
  (op_commutativity _ _).trans (main_construction_properties_probabilistic_independence_bounds_3 h hG (conditional_lift_independence.is_rational_identity d₀)).1

theorem triple_relation_first_form (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hd : d₀ ≤ d) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (canonical_truncated_mf G d₀) (shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) (select_good_mf G cartan_matrix_condition d) :=
  (main_construction_properties_probabilistic_independence_bounds_3 h hG (conditional_lift_independence.is_rational_identity d₀)).2.2.2.1 cartan_matrix_condition d hB hd

theorem triple_relation_second_form (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hd : d₀ ≤ d) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) (canonical_truncated_mf G d₀) (select_good_mf G cartan_matrix_condition d) :=
  ((main_construction_properties_probabilistic_independence_bounds_3 h hG (conditional_lift_independence.is_rational_identity d₀)).1.witness_equivalence_under_condition.1 (triple_relation_first_form h hG hB hd)).symm

theorem evaluation_additive_with_unit_shift (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hd : d₀ ≤ d) :
    fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (select_good_mf G h_cartan_matrix d₀ ⊞₂ shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) =
      fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (select_good_mf G h_cartan_matrix d₀) + fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) :=
  (main_construction_properties_probabilistic_independence_bounds_3 h hG (conditional_lift_independence.is_rational_identity d₀)).1.symm.additive_pairing (triple_relation_first_form h hG hB' le_rfl).symm
    (triple_relation_first_form h hG hB hd).symm

theorem height_zero_under_degree_bound (hB : cartan_matrix_condition ≤ h_cartan_matrix) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hd : d₀ ≤ d) :
    fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (select_good_mf G h_cartan_matrix d₀ ⊞₂ shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (shifted_mf_with_correction D η l (1 : transfer_structure_congruence p j) d₀) + fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (canonical_truncated_mf G d₀) = 0 :=
    triple_relation_second_form h hG hB₀ hd
  rw [evaluation_additive_with_unit_shift h hG hB₀ hB' hd, filtration_value_stable_above_d0 h hG hB₀ (membership_in_filtered_submodule h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, canonical_truncated_mf, filtration_value_stable_above_d0 h hG hB₀ (membership_in_filtered_submodule h hG le_rfl) hd,
    (pairing_and_lattice_formula h hG hB₀ hB').1, (pairing_and_lattice_formula h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
