module

public import Proofs.valuation_lift_filtration
import Proofs.module_support_reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

namespace valuation_lift_structure
variable (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ)
open scaled_grid_lattice

omit [W.IsDense] in
theorem operator_preserves_norm (u : W.M.F) : norm_from_origin (O.A_is_normal u) = norm_from_origin u := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ u u).2
omit [W.IsDense] in
theorem operator_distance_non_decreasing (u u' : W.M.F) : inner_product_form u u' ≤ inner_product_form (O.A_is_normal u) (O.A_is_normal u') := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ u u').1

include h hG
theorem nonneg_height_of_limit {d : finsupp_zmod_p p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) u ≤ inner_product_form (choose_good_lift G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ inner_product_form (O.A_is_normal u) (O.Z.F 1 d) := by
  rw [O.valuation_lift d hd, dist_symm_normed_cone_structure]
  exact O.T.inner_product_inequality_limit_limit_map_properties_2 (measurable_or_integrable_span_one_projection h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem height_squared_equals_log_p {d : finsupp_zmod_p p} (hd : d ≠ 0) : norm_from_origin (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.valuation_lift d hd, O.T.shifted_vector_norm_formula (measurable_or_integrable_span_one_projection h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [span_singleton_eventually_le_filtration d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_formula_geodesic_square_embedding, squared_norm_span_one_eq_n_j_eta_plus_log_p h hG hd hn, ← dist_self_eq_norm_sq, inner_product_self_eq_n_times_j_eta h hG, dist_symm_normed_cone_structure, evaluation_of_single_construction h hG hn]
  congr 1
  ring

theorem mass_equals_log_p : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : finsupp_zmod_p p) ≠ 0 := by simp
  have := O.Z.f_f_invariant_under_relation (γ := 1) (γ' := 1) (measurable_bdd_above_condition.const 1) (measurable_bdd_above_condition.const 1) hd
  rw [dist_self_eq_norm_sq, O.height_squared_equals_log_p h hG hd] at this
  simp [this]

theorem nonzero_elem_has_nonzero_measure {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : O.Z.is_invariant (O.G' a) := by
  refine O.Z.nonneg_pairing_implies_invariant (fun d hd => O.nonneg_height_of_limit h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [span_singleton_eventually_le_filtration d, finsupp_support_eventually_bounded_scaled_grid_lattice_2 a, eventually_inner_eq_j_eta_for_up_element h hG ha] with n hn ha' e
    rw [e, single_vector_formula h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((is_nonzero_vanishing_eventually.filtration_functional_vanishes_on_single hφ).and (finsupp_support_eventually_bounded_scaled_grid_lattice_2 a)).exists
    have one : eventually_stabilizing_equiv.stabilized_up_to_n (1 : transfer_structure_congruence p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨H_dominates_image, -, -, -, step_bound_transfer⟩ := main_construction_properties_probabilistic_independence_bounds_2 h hG one
    have e := (H_dominates_image.step_decomposition_iff _).1 (step_bound_transfer a ha ha')
    have e₁ : inner_product_form (G.up (j + 1) (lift_to_zmod_p_pow a)) (canonical_lift G n) = j * eval_option_pl_u η := by rw [dist_symm_normed_cone_structure, canonical_lift, single_vector_formula h hG le_rfl ha ha']
    have e₂ : inner_product_form (G.up (j + 1) (lift_to_zmod_p_pow a)) (choose_good_lift G (LinearMap.ker φ ⊓ transitive_property_def p n) n) = j * eval_option_pl_u η := by
      rw [dist_symm_normed_cone_structure, single_vector_formula h hG inf_le_right ha ha']
    rw [O.h_val_lift_eq φ hφ, full_functional_equals_truncation h hG hφ hn]
    refine le_trans (le_trans ?_ (inner_add_le_right _ _ _)) (O.operator_distance_non_decreasing _ _)
    linarith

theorem mapped_elem_has_nonzero_measure {y : W.M.F} (hy : independent_of_all p j y) : O.Z.is_invariant (O.A_is_normal y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have disjoint_spans_preserved : ∀ s : Finset ℕ, Disjoint (s.image fun i => norm_map_2 (p ^ (j + 1)) (even_embedding i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ term_index_type ≤ transitive_property_def p n, inner_product_form (choose_good_lift G term_index_type n) y = 0 := fun n term_index_type hB =>
    inner_prod_disjoint_supports (disjoint_spans_preserved _) (properties_triple h hG hB).1 ((properties_triple h hG hB).2.1.atom_in_empty_support (reindex_depends_on _)) hI
  refine O.Z.nonneg_pairing_implies_invariant (fun d hd => O.nonneg_height_of_limit h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [span_singleton_eventually_le_filtration d] with n hn
    rw [← bot_eq_x h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (is_nonzero_vanishing_eventually.filtration_functional_vanishes_on_single hφ).exists
    have on := (functional_is_coefficient_and_supported h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.h_val_lift_eq φ hφ, dist_symm_normed_cone_structure]
    exact (inner_prod_disjoint_supports (disjoint_spans_preserved _) (functional_is_coefficient_and_supported h hG hφ).1 on hI).ge.trans (O.operator_distance_non_decreasing _ _)

theorem g_i_relation_holds (g : transfer_structure_congruence p j) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (O.G' (derivation_wronskian_property_transfer g i)) (O.low_on_finite_set g i) := by
  have hG' := up_nonzero_nonvanishing h hG (eval_coeff_nonzero g i)
  have h_good_seq_truncation : good_sequence_properties (mf_truncation G) (mf_truncation G) := (shifted_sequence_vanishing (mf_truncation G) 0).congr (Eventually.of_forall fun _ => midpoint_zero_left _)
  have e : ∀ᶠ n in atTop, mf_truncation G n = mf_from_group_finset G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) :=
    (eventual_decomposition_of_G_n h hG g i).mono fun _ hn => hn.trans (add2_comm _ _)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, add2_comm, low_on_finite_set, O.T.low_adds_constant (erased_index_family_has_property h hG g i) (h_good_seq_truncation.congr e), ← O.T.low_respects_eventual_equality h_good_seq_truncation e,
    O.T.low_of_V_is_zero]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (cone_span_is_submonoid (mf_from_group_finset G g ((Finset.range n).erase i)) (G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem lower_bound_via_limit (g : transfer_structure_congruence p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ inner_product_form (mf_from_group_finset G g ((Finset.range n).erase i)) u - inner_product_form (mf_truncation G n) u) :
    r ≤ inner_product_form (O.A_is_normal u) (O.low_on_finite_set g i) := by
  rw [dist_symm_normed_cone_structure]
  exact O.T.inner_product_inequality_limit_limit_map_properties_2 (erased_index_family_has_property h hG g i) u hu

theorem g_i_relation_and_vanishing (g : transfer_structure_congruence p j) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (O.G' (derivation_wronskian_property_transfer g i)) (O.low_on_finite_set g i) ∧
    ∀ u, (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W u → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (O.G' (derivation_wronskian_property_transfer g i)) (O.low_on_finite_set g i) (O.A_is_normal u) ∧ inner_product_form (O.G' (derivation_wronskian_property_transfer g i)) (O.A_is_normal u) = 0 := by
  have H_dominates_image := O.g_i_relation_holds h hG g i
  refine ⟨H_dominates_image, fun u hu => ?_⟩
  have hG' := up_nonzero_nonvanishing h hG (eval_coeff_nonzero g i)
  have h₁ : 0 ≤ inner_product_form (O.G' (derivation_wronskian_property_transfer g i)) (O.A_is_normal u) := (inner_prod_orthogonal_ball hG'.1 (membership_implies_support hG'.2) hu).ge.trans (O.operator_distance_non_decreasing _ _)
  have h₂ := O.lower_bound_via_limit h hG g i ((eventual_pairing_equality h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := H_dominates_image.mirror_inner_product_nonpos (O.A_is_normal u)
  rw [H_dominates_image.step_decomposition_iff, dist_symm_normed_cone_structure (O.G' _)] at *
  constructor <;> linarith

theorem decomposition_of_mapped_elem {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : O.A_is_normal (lift_one_plus G (lift_to_zmod_p_pow a)) = O.G' a ⊞₂ O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_2 a) := by
  have e : ∀ᶠ n in atTop, lift_one_plus G (lift_to_zmod_p_pow a) ⊞₂ mf_truncation G n =
      choose_good_lift G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 a}) n ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow a) :=
    (finsupp_support_eventually_bounded_scaled_grid_lattice_2 a).mono fun _ => meet_join_span_decomposition h hG ha
  rw [add2_comm, O.valuation_lift _ ha, O.T.low_adds_constant (measurable_or_integrable_span_one_projection h hG _) ((shifted_sequence_vanishing _ _).congr e), ← O.T.low_respects_eventual_equality (shifted_sequence_vanishing _ _) e,
    ← O.T.homogeneous_system_logHeight_bound]
  filter_upwards [e, eventually_inner_eq_j_eta_for_special_element h hG ha, eventually_inner_eq_j_eta_for_up_element h hG ha, span_singleton_eventually_le_filtration (reduce_mod_p_probabilistic_independence_bounds_2 a)] with n hn hf hG' hB
  rw [← hn, hG', evaluation_of_single_construction h hG hB, (cone_span_is_submonoid (lift_one_plus G (lift_to_zmod_p_pow a)) (mf_truncation G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, inner_product_self_eq_n_times_j_eta h hG, add_comm]
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
