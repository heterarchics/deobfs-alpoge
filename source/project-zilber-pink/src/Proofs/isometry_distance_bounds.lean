module

public import Proofs.teichmuller_lift_properties_2

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (add_top_eq_zero)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (predicate_monotone_in_radius_v2 eq_G_minus)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ} {D : dense_data_structure W} {G : divisibility_structure W j}

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem distance_lower_bound_for_partial_sum (h : ∀ i, c ≤ fin_sum_inclusion (u i) z) (N : ℕ) : c ≤ fin_sum_inclusion (conjugate_tau u N) z := by
  refine le_trans ?_ ((weighted_average_properties u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  calc c * (N + 1) = ∑ _i ∈ Finset.range (N + 1), c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
omit [katet_metric_space X] in
theorem distance_lower_bound_for_limit (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ fin_sum_inclusion (u i) z) : c ≤ fin_sum_inclusion x z := by
  have hc : Continuous fun y : X => fin_sum_inclusion y z := by unfold fin_sum_inclusion p_adic_norm_formula; fun_prop
  exact ge_of_tendsto ((hc.tendsto x).comp lim) (Eventually.of_forall h)
end Cone

def operator_T_N_F_good_function_structure (O : valuation_lift_structure D η l G) (a b : localization_at_prime_derivation_existence_localization p j) : O.T.N.F :=
  eigendecomposition_data η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (min_gap_nnreal η l) (reduce_mod_p_probabilistic_independence_bounds_3 a)
def W_M_F_construction_good_function_structure (D : dense_data_structure W) (η l : ℝ) (j : ℕ) : W.M.F :=
  digit_weighted_with_piecewise_gamma D η l j (eigendecomposition_data η l) (min_gap_nnreal η l) (modular_function_lifted_from_index p j 0) ⊞₂ digit_weighted_with_piecewise_gamma D η l j (eigendecomposition_data η l) 0 (modular_function_lifted_from_index p j 1)

theorem bilinear_form_monotone_under_O (O : valuation_lift_structure D η l G) (u u' : W.M.F) : fin_sum_inclusion u u' ≤ fin_sum_inclusion (O.to_onnf_abbrev u) (O.to_onnf_abbrev u') :=
  O.T.to_onnf_abbrev.determinant_increases_distance u u'
theorem quadratic_form_invariant_under_O (O : valuation_lift_structure D η l G) (u : W.M.F) : p_adic_norm_formula (O.to_onnf_abbrev u) = p_adic_norm_formula u :=
  O.T.to_onnf_abbrev.determinant_preserves_norm u
variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem group_up_property : eqv_and_measurable_structure (G.up (j + 1)) :=
  (hG.G_up_properties h j.le_succ).1
theorem commutator_decomposition_under_isometry {a b : ℕ} (hab : a ≠ b) :
    O.G' (single_finsupp_probabilistic_independence_bounds a) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds b) = O.to_onnf_abbrev (G.up (j + 1) (modular_function_lifted_from_index p j a) ⊞₂ G.up (j + 1) (modular_function_lifted_from_index p j b)) := by
  have e := growth_of_distinct_indices O h hG 1 hab
  rw [lift_to_module_element, finsum_pair_eq_add hab] at e
  exact e
theorem commutator_in_subgroup {a b : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) (hb : reduce_mod_p_probabilistic_independence_bounds_3 b ≠ 0) : O.Z.is_orthogonal_to_span
    (O.G' a ⊞₂ O.G' b) := by
  exact O.Z.orthogonal_set_is_nonempty.cone.box _ (O.Z_property_of_G_prime h hG ha) _ (O.Z_property_of_G_prime h hG hb)
theorem up_embedded_norm_squared {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) : p_adic_norm_formula (G.up (j + 1) L) ^ 2 = j * log_ratio_expr η :=
    by
  rw [divisibility_structure.up]
  exact hG.norm_sq_of_G_eq_j_times_v h (hL.comp (reduction_injective_probabilistic_independence_bounds j.le_succ))
theorem orthogonality_of_lifted_group_elements {L L' : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data (pair_height_add L L')) :
    fin_sum_inclusion (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  obtain ⟨u₁, sum_problem_instance_parameters, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hL
  have n := group_up_property h hG
  exact inner_indep_families_zero ind (n.valid_implies_well_formed _ u₁) (n.eqv.span_implies u₁) (n.eqv.span_implies sum_problem_instance_parameters)
theorem norm_squared_of_commutator : p_adic_norm_formula (O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 = 2 * (j * log_ratio_expr η) := by
  have u := (distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one).equiv_extension_preserves_injectivity
  rw [commutator_decomposition_under_isometry O h hG zero_ne_one, quadratic_form_invariant_under_O, norm_sq_expansion, up_embedded_norm_squared h hG (indep_pair_iff_probabilistic_independence_bounds_3.1 u).1,
      up_embedded_norm_squared h hG (indep_pair_iff_probabilistic_independence_bounds_3.1 u).2.1,
    orthogonality_of_lifted_group_elements h hG u]
  ring
theorem norm_squared_of_pair_with_integral : p_adic_norm_formula (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 =
    eigendecomposition_data η l ^ 2 * (2 * (j * log_ratio_expr η)) + ∫ μ, (min_gap_nnreal η l μ * min_gap_nnreal η l μ : ℝ) ∂inverse_measure_on_Ico p := by
  have hψ := min_gap_measure_property (p := p) η l
  have k := ((O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η l) _
    (commutator_in_subgroup O h hG (teichmuller_nonzero (p := p) (j := j) 0) (teichmuller_nonzero (p := p) (j :=
        j) 1))).is_orthogonal_to_span_generalized hψ).1 _ (teichmuller_nonzero (p := p) (j := j) 0)
  rw [operator_T_N_F_good_function_structure, norm_sq_expansion, k, norm_smul_nnreal, mul_pow, norm_squared_of_commutator O h hG, ← norm_sq_eq_sq_norm,
      O.Z.f_f_inner_product hψ hψ (teichmuller_nonzero (p := p) (j := j) 0), O.measure_m_equals_opaque_constant h hG]
  ring
omit hG in
theorem squared_norm_identity_variant : p_adic_norm_formula (W_M_F_construction_good_function_structure D η l j) ^ 2 =
    eigendecomposition_data η l ^ 2 * (2 * (j * log_ratio_expr η)) + ∫ μ, (min_gap_nnreal η l μ * min_gap_nnreal η l μ : ℝ) ∂inverse_measure_on_Ico p := by
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one).equiv_extension_preserves_injectivity
  have hψ := min_gap_measure_property (p := p) η l
  have h0 : measurable_bdd_above_on_Ico p (0 : ℝ → ℝ≥0) := measurable_bdd_above_on_Ico.const 0
  have bound_chain_for : eqv_and_measurable_structure (digit_weighted_with_piecewise_gamma D η l j (eigendecomposition_data η l) (min_gap_nnreal η l)) := weight_family_is_admissible fun i => weighted_function_satisfies_condition hψ i
  have exponential_growth_bounds_4 : eqv_and_measurable_structure (digit_weighted_with_piecewise_gamma D η l j (eigendecomposition_data η l) 0) := weight_family_is_admissible fun i => weighted_function_satisfies_condition h0 i
  rw [W_M_F_construction_good_function_structure, norm_sq_expansion, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, bilinear_form_formula_probabilistic_independence_bounds_3 h hψ hψ u₀, bilinear_form_formula_probabilistic_independence_bounds_3 h h0 h0 u₁,
    inner_indep_families_zero ind (bound_chain_for.valid_implies_well_formed _ u₀) (bound_chain_for.eqv.span_implies u₀) (exponential_growth_bounds_4.eqv.span_implies u₁)]
  simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, MeasureTheory.integral_zero]
  ring
theorem group_action_on_finsupp (g : transfer_structure_congruence p j) (a : ℕ) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single a (-1)) ((mk_pair_via_embedding even_embedding g a).neg_2 W) := by
  have e := canonical_lift_is_in_box h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rw [single_neg_theta_equals_scalar_valuation, one_smul] at e
  simpa using e
omit [Fact p.Prime] [W.IsDense] h hG in
theorem evaluation_invariance_on_set (i : ℕ) : multiplicative_submultiplicative (transvection_even_odd_pair p j i) {0, 1} = multiplicative_submultiplicative 1 {0, 1} := by
  have e := (eval_swap_adds_at_two_indices (p := p) (j := j) i).2.2
  exact span_pair_independent_of_indices (e 0 (by omega) (by omega)) (e 1 (by omega) (by omega))
theorem group_action_on_finsupp_pair (i : ℕ) : eventually_approximation_probabilistic_independence_bounds G (transvection_even_odd_pair p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (filter_element_from_zmod_pair W j (2 * i + 2) (2 * i + 3)) := by
  rw [← pair_element_valuation_equals_target, pair_element_valuation_decomposes _ zero_ne_one]
  exact (group_action_on_finsupp h hG _ 0).box h hG (group_action_on_finsupp h hG _ 1)
variable {O} {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem shift_preserves_approximate_property (hu : eventually_approximation_probabilistic_independence_bounds G 1 (sum_single_finsupp {0, 1} (scaled_cardinality p l)) u) (i : ℕ) :
    eventually_approximation_probabilistic_independence_bounds G 1 (sum_single_finsupp {0, 1} (eigendecomposition_data η l)) (shifted_filter_element j (scaled_length η l) u i) := by
  have hb := (relation_transfer_across_spans h hG (evaluation_invariance_on_set i).symm hu).box h hG ((group_action_on_finsupp_pair h hG i).smul h hG (scaled_length η l))
  unfold shifted_filter_element
  refine relation_transfer_across_spans h hG (evaluation_invariance_on_set i) ?_
  convert hb using 1
  rw [finset_pair_indicator_decomposition zero_ne_one, finset_pair_indicator_decomposition zero_ne_one, scaled_card_decomposition h]
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      NNReal.coe_add]
  split_ifs <;> ring
theorem indicator_energy_bound (hb : main_structural_condition p η l modular_pair_construction h_pair_function) (hS : MeasurableSet S) (hA : holds_for_small_eta η l ⊆ S)
    (hu : step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l) (S.indicator modular_pair_construction) (S.indicator h_pair_function) u) (i : ℕ) :
    p_adic_norm_formula (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 ≤ fin_sum_inclusion (O.to_onnf_abbrev (shifted_filter_element j (scaled_length η l) u i)) (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) := by
  set g := transvection_even_odd_pair p j i
  set n : ℕ → W.M.F := fun k => (mk_pair_via_embedding even_embedding g k).neg_2 W
  set θ := scaled_length η l
  have hψ := min_gap_measure_property (p := p) η l
  have ha := hb.hp.pred_dom_indicator hS
  have ha' := hb.hm.pred_dom_indicator hS
  have e0 := teichmuller_nonzero (p := p) (j := j) 0
  have e1 := teichmuller_nonzero (p := p) (j := j) 1
  have sup : ∀ x y z : O.T.N.F, fin_sum_inclusion x z + fin_sum_inclusion y z ≤ fin_sum_inclusion (x ⊞₂ y) z := fun x y z => by
    simpa only [hermitian_trace_form_symmetric _ z] using additive_pairing z x y
  have nilpotent_part_in_domain : ∀ k, n k ∈ closure_approximable_set G g := fun k => relation_implies_membership_modular_pair_constructions (group_action_on_finsupp h hG g k)
  have shift_preserves_span_pair : O.to_onnf_abbrev (shifted_filter_element j θ u i) = O.to_onnf_abbrev u ⊞₂ θ • (O.to_onnf_abbrev (n 0) ⊞₂ O.to_onnf_abbrev (n 1)) := by
    have a : O.to_onnf_abbrev (shifted_filter_element j θ u i) = O.to_onnf_abbrev u ⊞₂ O.to_onnf_abbrev (θ • filter_element_from_zmod_pair W j (2 * i + 2) (2 * i + 3)) :=
      (box_map_isometry_preserves_structure h hG O.T (relation_implies_membership_modular_pair_constructions (relation_transfer_across_spans h hG (evaluation_invariance_on_set i).symm hu.lift_eval_on_single))
        (relation_implies_membership_modular_pair_constructions ((group_action_on_finsupp_pair h hG i).smul h hG θ))).2.1
    have b : O.to_onnf_abbrev (filter_element_from_zmod_pair W j (2 * i + 2) (2 * i + 3)) = O.to_onnf_abbrev (n 0) ⊞₂ O.to_onnf_abbrev (n 1) := by
      rw [← pair_element_valuation_equals_target, pair_element_valuation_decomposes _ zero_ne_one]; exact (box_map_isometry_preserves_structure h hG O.T (nilpotent_part_in_domain 0) (nilpotent_part_in_domain 1)).2.1
    rw [a, ← b]; exact congrArg _ (O.T.to_onnf_abbrev.equivariant_map_smul _ _)
  have h_inner_product : ∀ k m, m < 2 → fin_sum_inclusion (O.to_onnf_abbrev (n k)) (O.G' (single_finsupp_probabilistic_independence_bounds m)) = if k = m then -(j * log_ratio_expr η) else 0 := by
    intro k m hm
    have main_result_diagonalization_polynomial_relations := endo_coeff_nonzero g m
    have on : ∀ {x : W.M.F},
        stabilizer_of_coloring (lift_to_zmod_p_pow (apply_group_element_at_index g m)) x → (mk_pair_via_embedding even_embedding g m).is_pull_family x := fun hx => hx.on (is_property_of_construction g m).ge
    have atom_empty_support_2 := on ((group_up_property h hG).eqv.span_implies (nonzero_implies_independent main_result_diagonalization_polynomial_relations))
    rw [← (eval_swap_adds_at_two_indices i).2.2 m (by omega) (by omega), hermitian_trace_form_symmetric]
    refine ((box_map_isometry_preserves_structure h hG O.T (relation_implies_membership_modular_pair_constructions (valuation_lift_structure.G_up_lift h hG g m)) (nilpotent_part_in_domain k)).2.2).trans ?_
    split_ifs with final_assembly_result
    · subst final_assembly_result
      have e := scaled_grid_lattice.valuation_shifted_complement h hG g k
      rw [(scaled_grid_lattice.complement_in_top (on ((hG.modified_gauss_sum_property_global h).eqv.span_implies (nonzero_implies_independent main_result_diagonalization_polynomial_relations)))).additive_pairing (scaled_grid_lattice.lift_sum_eq_zero _)
        (scaled_grid_lattice.complement_in_top atom_empty_support_2), hermitian_trace_form_symmetric _ (has_relatively_compact_range _ _ _ _ _), (hG.gauss_sum_mixed_properties h (nonzero_implies_independent main_result_diagonalization_polynomial_relations)).2.1] at e
      linarith
    refine inner_orthogonal_complement_zero ((group_up_property h hG).valid_implies_well_formed _ (nonzero_implies_independent main_result_diagonalization_polynomial_relations)) atom_empty_support_2 ?_
    simp only [partition_block.bounded_prime_predicate, n, mk_pair_via_embedding, partition_block.neg_2, inv_smul_smul]
    refine (lifted_element_satisfies_predicate (path_x.map_preserves_support_admissible_path_inner_product le_top) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 _ (indexed_module_construction W _)).identity_lift_in_equivalence_class
        (Finset.disjoint_singleton.2 fun e => ?_)
    exact final_assembly_result (even_embedding.injective (congrArg Prod.snd e : even_embedding m = even_embedding k)).symm
  have ms : ∀ k, fin_sum_inclusion (O.to_onnf_abbrev (n k)) (O.Z.F (min_gap_nnreal η l) (reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j))) =
      -(if k = 0 then ∫ μ, (min_gap_nnreal η l μ : ℝ) ∂O.Z.m else 0) := fun k => by
    rw [← (eval_swap_adds_at_two_indices i).2.2 0 (by omega) (by omega)]; exact (O.lift_sum_formula h hG hψ _ k 0).2
  have eventually_relation_at_top := commutator_in_subgroup O h hG e0 e1
  have complex_coeq_id : ∀ {γ}, measurable_bdd_above_on_Ico p γ → ∀ {d : finsupp_zmod_p p},
      d ≠ 0 → fin_sum_inclusion (O.Z.F γ d) (O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1)) = 0 :=
    fun hγ _ hd => (hermitian_trace_form_symmetric _ _).trans ((eventually_relation_at_top.is_orthogonal_to_span_generalized hγ).1 _ hd)
  have unit_determinant_in_group := hu.to_onnf_abbrev
  rw [← coeff_of_single, ← coeff_of_single] at unit_determinant_in_group
  have ind := single_independent (p := p) (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [← coeff_of_single (p := p) (j := j) 0, ← coeff_of_single (p := p) (j := j) 1] at ind
  have bV : scaled_cardinality p l * eigendecomposition_data η l * (2 * (j * log_ratio_expr η)) ≤
      fin_sum_inclusion (O.to_onnf_abbrev u) (eigendecomposition_data η l • (O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1))) := by
    rw [unit_determinant_in_group]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [bracket_group_invariant, norm_sq_eq_sq_norm, norm_squared_of_commutator O h hG, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, complex_coeq_id ha e0, complex_coeq_id ha' e1]
    simp
  have scaled_basis_function : ∫ μ, (S.indicator modular_pair_construction μ * min_gap_nnreal η l μ : ℝ) ∂O.Z.m ≤
      fin_sum_inclusion (O.to_onnf_abbrev u) (O.Z.F (min_gap_nnreal η l) (reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j))) := by
    rw [unit_determinant_in_group]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [inner_smul_left_nnreal, hermitian_trace_form_symmetric _ (O.Z.F (min_gap_nnreal η l) _), complex_coeq_id hψ e0, O.Z.f_f_inner_product ha hψ e0,
        O.Z.f_f_indep_zero ha' hψ ind]
    simp
  have bN : ∀ k, eigendecomposition_data η l * ((if k = 0 then -(j * log_ratio_expr η) else 0) + if k = 1 then -(j * log_ratio_expr η) else 0) -
      (if k = 0 then ∫ μ,
          (min_gap_nnreal η l μ : ℝ) ∂O.Z.m else 0) ≤ fin_sum_inclusion (O.to_onnf_abbrev (n k)) (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) := fun k => by
    refine le_trans ?_ (additive_pairing _ _ _)
    rw [inner_smul_right_normed_cone_structure, ms k, ← h_inner_product k 0 (by norm_num), ← h_inner_product k 1 (by norm_num)]
    have := additive_pairing (O.to_onnf_abbrev (n k)) (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.G' (single_finsupp_probabilistic_independence_bounds 1))
    have := (eigendecomposition_data η l).coe_nonneg
    nlinarith
  have hm : O.Z.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := O.Z.measure_complement_ico_zero
  have hint : ∫ μ, (S.indicator modular_pair_construction μ * min_gap_nnreal η l μ : ℝ) ∂O.Z.m =
      ∫ μ, (min_gap_nnreal η l μ * min_gap_nnreal η l μ : ℝ) ∂O.Z.m + θ * ∫ μ, (min_gap_nnreal η l μ : ℝ) ∂O.Z.m := by
    rw [← integral_const_mul, ← integral_add (by simpa using (hψ.mul hψ).smooth_function_integrable hm)
      ((hψ.smooth_function_integrable hm).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ μ ∂O.Z.m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact hm] with μ hμ
    exact hb.indicator_times_expansion h hA hμ
  have h_norm_sq_3 := norm_squared_of_pair_with_integral O h hG
  rw [← O.measure_m_equals_opaque_constant h hG] at h_norm_sq_3
  have index_three := bN 0
  have bound_iterated := bN 1
  simp only [if_true, if_false, one_ne_zero, zero_ne_one, zero_add, add_zero] at index_three bound_iterated
  have h_convex_comb := mul_le_mul_of_nonneg_left (le_trans (add_le_add index_three bound_iterated) (sup _ _ _)) θ.coe_nonneg
  rw [shift_preserves_span_pair]
  refine le_trans ?_ (sup _ _ _)
  rw [inner_smul_left_nnreal]
  have bu : _ ≤ fin_sum_inclusion (O.to_onnf_abbrev u) (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) := le_trans (add_le_add bV scaled_basis_function) (additive_pairing _ _ _)
  rw [show ((scaled_cardinality p l : ℝ≥0) : ℝ) = eigendecomposition_data η l + θ by rw [scaled_card_decomposition h, NNReal.coe_add], hint] at bu
  rw [h_norm_sq_3]
  ring_nf at bu h_convex_comb ⊢
  linarith
structure structure_good_function (O : valuation_lift_structure D η l G) (u Φ : W.M.F) : Prop where
  wronskian_growth_bound : Φ ∈ closure_weighted_set G 1 {0, 1} (eigendecomposition_data η l)
  to_onnf_abbrev : O.to_onnf_abbrev Φ = operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) Φ
  Z_satisfies_relation : witt_congruence_pair (binary_split_indicator W j) Φ (W_M_F_construction_good_function_structure D η l j)
  cut : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) Φ → predicate_monotone_in_radius_v2 W (scaled_length η l) u = Φ

theorem existence_of_phi_good_function_structure (hb : main_structural_condition p η l modular_pair_construction h_pair_function) (hS : MeasurableSet S) (hA : holds_for_small_eta η l ⊆ S)
    (hu : step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l) (S.indicator modular_pair_construction) (S.indicator h_pair_function) u) : ∃ Φ, structure_good_function O u Φ := by
  have hψ := min_gap_measure_property (p := p) η l
  have ha := hb.hp.pred_dom_indicator hS
  have ha' := hb.hm.pred_dom_indicator hS
  obtain ⟨u₀, u₁, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one).equiv_extension_preserves_injectivity
  obtain ⟨C,
      hC⟩ := approximation_bound_with_error D (by linarith [h.prime_bound_3]) (weighted_function_satisfies_condition ha) (weighted_function_satisfies_condition ha')
          (scaled_length η l) hu.fix
    hu.Z_satisfies_relation (ξ := W_M_F_construction_good_function_structure D η l j) (by
      rw [W_M_F_construction_good_function_structure, digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma]
      congr 1
      · exact product_distribution_equal_weights D (weighted_function_satisfies_condition hψ) (fun i =>
          (weighted_function_satisfies_condition ha i).sub_2 measurable_const)
          (fun i hi μ hμ => (hb.to_nat_primrec h hA hi hμ).1.symm) u₀
      · exact product_distribution_equal_weights D (weighted_function_satisfies_condition (measurable_bdd_above_on_Ico.const 0)) (fun i => (weighted_function_satisfies_condition ha' i).sub_2
          measurable_const) (fun i hi μ hμ => (hb.to_nat_primrec h hA hi hμ).2.symm) u₁)
  set ξ := operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  set v := shifted_filter_element j (scaled_length η l) u with boolean_component_weight
  set b : ℕ → ℕ → W.M.F := fun m N => conjugate_tau (fun i => v (m + i)) N
  set δ : ℕ → ℝ := fun N => √(C / (N + 1))
  have graded_alg_hom_iterated : ∀ m N, eventually_approximation_probabilistic_independence_bounds G 1 (sum_single_finsupp {0, 1} (eigendecomposition_data η l)) (b m N) :=
    fun m N => eventually_approximation_probabilistic_independence_bounds.box_limit h hG (fun i => shift_preserves_approximate_property h hG hu.lift_eval_on_single (m + i)) N
  have e : ∀ {X : Type} [MetricSpace X] [normed_smul_metric_space X] (x y : X),
      dist x y ^ 2 = p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2 - 2 * fin_sum_inclusion x y :=
    fun x y => by unfold fin_sum_inclusion; ring
  have key : ∀ m N, dist (O.to_onnf_abbrev (b m N)) ξ ≤ δ N ∧
      ∀ z, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) z → shifted_distance_infimum (binary_split_indicator W j) z (W_M_F_construction_good_function_structure D η l j) ≤ dist (b m N) z + 2 * δ N :=
          by
    intro m N
    obtain ⟨r, -, hr, hx⟩ := hC m N
    have lo : p_adic_norm_formula ξ ^ 2 ≤ fin_sum_inclusion (O.to_onnf_abbrev (b m N)) ξ := by
      show _ ≤ fin_sum_inclusion (O.T.to_onnf_abbrev.to_module_map (conjugate_tau (fun i => shifted_filter_element j (scaled_length η l) u (m + i)) N)) _
      rw [transform_commutes_with_sequence_map h hG O.T (fun i => relation_implies_membership_modular_pair_constructions (shift_preserves_approximate_property h hG hu.lift_eval_on_single (m + i)))]
      exact distance_lower_bound_for_partial_sum (fun i => indicator_energy_bound h hG hb hS hA hu (m + i)) N
    have c := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 (O.to_onnf_abbrev (b m N)) ξ)
    rw [quadratic_form_invariant_under_O] at c
    have n := squared_norm_identity_variant (D := D) (j := j) h
    rw [← norm_squared_of_pair_with_integral O h hG] at n
    have := norm_nonneg_normed_cone_structure_3 ξ
    have := norm_nonneg_normed_cone_structure_3 (b m N)
    have : p_adic_norm_formula ξ ≤ p_adic_norm_formula (b m N) := by nlinarith
    have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 ξ) this 2
    refine ⟨Real.le_sqrt_of_sq_le (by rw [e, quadratic_form_invariant_under_O]; linarith [sq_nonneg r]),
        fun z hz => (hx z hz).trans ?_⟩
    have : r ≤ δ N := (le_abs_self r).trans (Real.abs_le_sqrt (by linarith))
    rw [dist_comm]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto
        (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0))
    rwa [Real.sqrt_zero] at t
  have tg : ∀ m, Tendsto (fun N => O.to_onnf_abbrev (b m N)) atTop (𝓝 ξ) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (key m N).1) hδ)
  have iso : ∀ m m' N N', dist (b m N) (b m' N') = dist (O.to_onnf_abbrev (b m N)) (O.to_onnf_abbrev (b m' N')) :=
    fun m m' N N' => (box_map_isometry_preserves_structure h hG O.T (relation_implies_membership_modular_pair_constructions (graded_alg_hom_iterated m N)) (relation_implies_membership_modular_pair_constructions (graded_alg_hom_iterated m' N'))).1.symm
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1
        (tg 0).cauchySeq ε hε).imp fun K hK a ha c hc => iso 0 0 a c ▸ hK a ha c hc)
  have all : ∀ m, Tendsto (b m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun N => (dist_triangle _ (b 0 N) _).trans (add_le_add
      ((iso m 0 N N).trans_le ((dist_triangle_right _ _ ξ).trans (add_le_add (key m N).1
          (key 0 N).1))) le_rfl))
      (by have := (hδ.add hδ).add (tendsto_iff_dist_tendsto_zero.1 hΦ); rwa [add_zero,
          add_zero] at this)
  have h_full_step : O.to_onnf_abbrev Φ = ξ :=
      tendsto_nhds_unique ((O.T.to_onnf_abbrev.determinant_lipschitz_one.continuous.tendsto Φ).comp hΦ) (tg 0)
  have stabilizer_indep : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) Φ := by
    intro g I' hg hd
    obtain ⟨m, hm⟩ := eventually_disjoint_from_finite_set (p := p) (j := j) I'
    have cone := common_fixed_set_nonempty_closed (X := W.M.F) {g}
    have fix : ∀ N, b m N = g • b m N := fun N => by
      have e := (weighted_average_properties (fun i => v (m + i)) N).2.2.2 _ (cone.1.closed_convex_cone_implies_closed_convex_nonempty cone.2) fun i _ => by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        exact measure_concentration_on_union hu.fix _ (m + i) g I' hg (Finset.disjoint_union_left.2 ⟨hd,
            hm _ (by omega)⟩)
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq] at e
      exact e.symm
    exact tendsto_nhds_unique (((continuous_const_smul g).tendsto Φ).comp (all m))
        ((all m).congr fix)
  refine ⟨Φ, ⟨mem_closure_of_tendsto hΦ (Eventually.of_forall (graded_alg_hom_iterated 0)), h_full_step, stabilizer_indep,
      le_antisymm (ge_of_tendsto'
    (by have := (tendsto_iff_dist_tendsto_zero.1 hΦ).add (hδ.const_mul 2); rwa [mul_zero,
        add_zero] at this)
      fun N => (key 0 N).2 Φ stabilizer_indep) (busemann_nonneg _ _ _), fun h_aux_in_k => ?_⟩⟩
  have large_bound_formula := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (modular_pair_from_lifted_values p j 0 1)
  have extend_nnreal_function : ∀ i, (mk_pair_element (transvection_even_odd_pair p j i) 0 1).top W = (mk_pair_element (transvection_even_odd_pair p j 0) 0 1).top W := fun i => by
    simp only [partition_block.top]; rw [← pair_element_is_target i, ← pair_element_is_target 0]
  have par : ∀ {y} i, stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) y →
      normed_smul_metric_space.valid_params_probabilistic_independence_bounds ((mk_pair_element (transvection_even_odd_pair p j i) 0 1).top W) ((mk_pair_element (transvection_even_odd_pair p j i) 0 1).neg_2 W) y :=
    fun i hy => top_apply_eq (hy.on (le_of_eq (pair_element_is_target i).symm))
  have element_p_is_regular : ∀ y, stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) y → ∀ i, fin_sum_inclusion (v i) y = fin_sum_inclusion (v 0) y := by
    suffices ∀ y, stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) y → ∀ i,
        fin_sum_inclusion (v i) y = fin_sum_inclusion y u - scaled_length η l * fin_sum_inclusion y ((mk_pair_element (transvection_even_odd_pair p j 0) 0 1).top W)
      from fun y hy i => by rw [this y hy, this y hy]
    intro y hy i
    have one_point_to_pair_snd := par i hy
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at one_point_to_pair_snd
    rw [hermitian_trace_form_symmetric, ← extend_nnreal_function i, boolean_component_weight, shifted_filter_element, ← pair_element_valuation_equals_target, ((par i hu.fix).symm.relation_smul_left (scaled_length η l)).additive_pairing
      (antipodal_smul (add_top_eq_zero _) _) ((par i hy).symm.relation_smul_left _), inner_smul_right_normed_cone_structure]
    linear_combination (scaled_length η l : ℝ) * one_point_to_pair_snd
  have nb : ∀ i, p_adic_norm_formula (v i) ≤ p_adic_norm_formula u + scaled_length η l * p_adic_norm_formula ((mk_pair_element (transvection_even_odd_pair p j 0) 0 1).top W) := fun i => by
    rw [boolean_component_weight, shifted_filter_element, ← pair_element_valuation_equals_target, ← extend_nnreal_function i, (antipodal_properties (add_top_eq_zero _)).1, ← norm_smul_nnreal]
    simpa [p_adic_norm_formula] using shift_preserves_distance_orthogonal_shift_algebra u (scaled_length η l • (mk_pair_element (transvection_even_odd_pair p j i) 0 1).neg_2 W) 0 0
  have pc := projection_properties_probabilistic_independence_bounds_3 large_bound_formula.1 large_bound_formula.2 (v 0)
  set P := proj {y : W.M.F | stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) y} (v 0)
  have h_cont_inner : ∀ z : W.M.F, Continuous fun y => fin_sum_inclusion y z := fun z => by unfold fin_sum_inclusion p_adic_norm_formula; fun_prop
  have conditional_selector : p_adic_norm_formula P ^ 2 ≤ fin_sum_inclusion Φ P :=
    ge_of_tendsto ((h_cont_inner _).continuousAt.tendsto.comp hΦ) (Eventually.of_forall fun N => le_trans
        (le_of_eq (by
      rw [Finset.sum_congr rfl fun i _ => element_p_is_regular P pc.1 (0 + i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        pc.2.1]
      push_cast; field_simp)) ((weighted_average_properties (fun i => v (0 + i)) N).1 _))
  have h_phi_preserved : ∀ N,
      p_adic_norm_formula (b 0 N) ^ 2 ≤ fin_sum_inclusion (v 0) Φ + (p_adic_norm_formula u + scaled_length η l * p_adic_norm_formula ((mk_pair_element (transvection_even_odd_pair p j 0) 0 1).top W)) *
      dist (b 0 N) Φ := by
    intro N
    have s := (weighted_average_properties (fun i => v (0 + i)) N).2.1
    rw [Finset.sum_congr rfl fun i _ => (show dist (b 0 N) (v (0 + i)) ^ 2 =
        p_adic_norm_formula (b 0 N) ^ 2 + p_adic_norm_formula (v (0 + i)) ^ 2 -
      2 * fin_sum_inclusion (v (0 + i)) (b 0 N) by rw [e, hermitian_trace_form_symmetric]), Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s
    have t : ∑ i ∈ Finset.range (N + 1), fin_sum_inclusion (v (0 + i)) (b 0 N) ≤ ∑ i ∈ Finset.range (N + 1),
        (fin_sum_inclusion (v 0) Φ + (p_adic_norm_formula u + scaled_length η l * p_adic_norm_formula ((mk_pair_element (transvection_even_odd_pair p j 0) 0 1).top W)) * dist (b 0 N) Φ) :=
      Finset.sum_le_sum fun i _ => by
        have := inner_lipschitz_in_second_arg (v (0 + i)) (b 0 N) Φ
        rw [element_p_is_regular Φ h_aux_in_k] at this
        nlinarith [nb (0 + i), dist_nonneg (x := b 0 N) (y := Φ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
    push_cast at s t
    have hN : (0 : ℝ) < N + 1 := by positivity
    field_simp at s
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have cn : Continuous (p_adic_norm_formula : W.M.F → ℝ) := by unfold p_adic_norm_formula; fun_prop
  have t := tendsto_const_nhds (x := fin_sum_inclusion (v 0) Φ) |>.add
    ((tendsto_const_nhds (x := p_adic_norm_formula u + scaled_length η l * p_adic_norm_formula ((mk_pair_element (transvection_even_odd_pair p j 0) 0 1).top W))).mul
      (tendsto_iff_dist_tendsto_zero.1 hΦ))
  rw [mul_zero, add_zero] at t
  have := le_of_tendsto_of_tendsto' (((cn.tendsto Φ).comp hΦ).pow 2) t h_phi_preserved
  have := pc.2.2.2.2 Φ h_aux_in_k
  have := e Φ P
  rw [eq_G_minus (pair_element_is_target 0) hu.fix (scaled_length η l), pair_element_valuation_equals_target]
  show P = Φ
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith)
      (sq_nonneg _)))).symm
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
