module
public import Proofs.gamma_bound_majorant
public import Proofs.weighted_sum_generators
public import Proofs.group_action_lift_module
import Proofs.cone_stabilization
import Proofs.zmod_gauss_sum_decomposition
import Proofs.root_multiplicity_span

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D)
  {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : base_change_data p γ lam)
namespace zeta_measure_structure
include ok

theorem cone_image_nonempty_weighted_sum_generators_3 (g : transfer_structure_congruence p m) : convex_hull_like_set {y | Cone (S.modular_filter_def γ lam ι '' {N | matrix_split_data g N}) y} where
  zero := .zero
  smul c _ h := .smul c h
  box _ h _ h' := .box h h'
  add x hx y hy z hz := by
    obtain ⟨d, nilpotent_vector_in_span, hx, hy, hz⟩ := ((stabilization_eventually_holds g).and ((S.cone_point_eventually_in_set ok hx).and
      ((S.cone_point_eventually_in_set ok hy).and (S.cone_point_eventually_in_set ok hz)))).exists
    exact (S.extended_cone_set_satisfies_property ok nilpotent_vector_in_span).add x hx y hy z hz

theorem cone_element_satisfies_property (g : transfer_structure_congruence p m) (y : W.M.F) (h : Cone (S.modular_filter_def γ lam ι '' {N | matrix_split_data g N}) y) :
    sub_equiv_mapped_inductive y := by
  obtain ⟨d, nilpotent_vector_in_span, hy⟩ := ((stabilization_eventually_holds g).and (S.cone_point_eventually_in_set ok h)).exists
  exact S.extended_cone_element_has_target_property ok nilpotent_vector_in_span hy

theorem exists_complement_with_bounds (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ o, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.modular_filter_def γ lam ι (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index (1 : transfer_structure_congruence p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index (1 : transfer_structure_congruence p m) l) j') ∨ condition_at_index 1 l N →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.modular_filter_def γ lam ι (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index (1 : transfer_structure_congruence p m) l) j)) o (S.modular_filter_def γ lam ι N) := by
  have line : ∀ {i}, i ≤ m + 1 → S.modular_filter_def γ lam ι (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index (1 : transfer_structure_congruence p m) l) i) =
      S.G γ (m + 1) i (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := fun hi =>
      (S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _)).trans (S.constructed_object_at_coordinate_equals_G ok.pf single_finsupp_is_initial_value hi)
  obtain ⟨o, weight_inverse_exists, valid_implies_well_formed, on, transitive_via⟩ := S.exists_ordering_with_property ok (ι := ι) l hj
  refine ⟨o, line hj ▸ weight_inverse_exists, fun N hN => line hj ▸ ?_⟩
  rcases hN with ⟨j', hj', rfl⟩ | off
  · exact line (hj'.trans hj) ▸ transitive_via j' hj'
  obtain ⟨d, restrict_theta_to_j⟩ := S.exists_d_for_span_membership (ι := ι) ok off
  have z := (S.limit_has_two_properties (ι := ι) ok (off.imp (·.1) (·.1))).1
  have atom_empty_support_2 := ((S.G_satisfies_property ok.pf hj).eqv.span_implies teichmuller_nat_is_unit).indep_implies_determined 
    (dep_on_indexed_element (Finset.mem_singleton_self (combined_selection p m ι l)))
  rw [weight_inverse_exists.bilinear_form_tau_equivalence, inner_disjoint_support_zero singleton_disjoint_from_punctured.symm z restrict_theta_to_j atom_empty_support_2,
    inner_disjoint_support_zero singleton_disjoint_from_punctured.symm z restrict_theta_to_j on, add_zero]

open Classical in
private theorem eventually_decomposition_formula {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : fg_or_eventually N) : ∀ᶠ d in atTop, S.modular_filter_def γ lam ι N =
    if N.FG then S.canonical_lift_to_function γ ι (N ⊓ low p m d) else S.canonical_lift_to_function γ ι (N ⊓ low p m d) ⊞₂ S.weight_majorant_definition γ lam ι m d := by
  by_cases fg : N.FG
  · obtain ⟨d, hd⟩ := fg_iff_exists_le_low.1 fg
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_left fg, S.fg_case_simplifies fg,
      inf_eq_left (b := low p m e).2 (hd.trans (Finsupp.supported_mono (Set.Iio_subset_Iio he)))]
  · obtain ⟨d, hd⟩ := eventually_atTop.1 (h.resolve_left fg)
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_right fg, S.limit_equals_stabilized_sum ok fun l hl => hd l (he.trans hl)]

open Classical in
theorem elim_tag_construction_is_admissible : filtration_tag_submodule.rank_invariant_under_action (fun N : {N : theta_function_properties_trace_identities_and_valuation_bounds p m // fg_or_eventually N} => S.modular_filter_def γ lam ι N.1)
    fun (g : transfer_structure_congruence p m) N => ⟨map_submodule_by_linear g N.1, N.2.map_submodule_by_linear g⟩ := by
  intro g _ _ _ _ t a α
  obtain ⟨d, ⟨keep, -⟩, hz⟩ := ((eventually_map_low_eq_low_module_map_teichmuller_3 g).and (eventually_all.2 fun i =>
    (S.eventually_decomposition_formula (ι := ι) ok (a i).2).and (S.eventually_decomposition_formula (ι := ι) ok ((a i).2.map_submodule_by_linear g)))).exists
  simp only [fun i => (hz i).1, fun i => (hz i).2, map_fg_iff_fg]
  have move : ∀ N : theta_function_properties_trace_identities_and_valuation_bounds p m, finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom (t_pow_r_eq _ ι g)) (W.log_bound_invariant _ Unit)
      (S.canonical_lift_to_function γ ι (N ⊓ low p m d)) = S.canonical_lift_to_function γ ι (map_submodule_by_linear g N ⊓ low p m d) := fun N => by
    rw [← admissible_structure_entropy_decomposition_determinant.map_submodule_by_linear, ← W.smul_eq_smul_def, S.smul_siegel_transform_eq_transform_of_map ok.pf (submodule_fg_of_le_fg (low_is_finitely_generated d) inf_le_right), map_inf_distributes,
      keep]
  exact filtration_tag_submodule.norm_invariant_under_equiv_evaluation_maps_and_complement_decomposition _ (W.log_bound_invariant _) (S.triple_property_of_approximation ok m d).1
    (by simpa [keep] using move (low p m d)) (fun _ => move _) (fun _ => move _)
    (fun _ => ⟨S.ordering_below_low_bound ok inf_le_right, S.ordering_below_low_bound ok inf_le_right⟩)
    (fun _ => ⟨S.ordering_below_low_bound ok inf_le_right, S.ordering_below_low_bound ok inf_le_right⟩) _ t α

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
