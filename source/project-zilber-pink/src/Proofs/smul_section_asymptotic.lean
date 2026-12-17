import Proofs.asymptotic_prop_conditions
import Proofs.conditional_majorant
import Proofs.fixed_point_outside_finite
import Proofs.dense_subring_extension

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace smul_limit_convergence
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem g_smul_identity (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : localization_at_prime_derivation_existence_localization p m}
    (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two a i) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (probabilistic_independence_bounds.loc_action g (theta_specialization ι a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 a i), S.constructed_object_at_coordinate_equals_G ok.pf ha hi, (S.G_satisfies_property ok.pf hi).eqv g _ (coordinate_of_element_is_polynomial ha)]

theorem exists_limit_constant (hU : IsOpen U) (hI : U ⊆ support_interval p) (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : localization_at_prime_derivation_existence_localization p o}
    (ha : a 0 = 1) (N' : filtration_pair W.M) (hu : N'.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)))
    (hd : N'.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.bounded_lattice_approximation p D c (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.extension_homomorphism_existence hU hI ok o ι
  have hN : N' = (X.coordinate_cell 0).map hφ := filtration_pair.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.coordinate_cell_up_is_zeta]; rfl)
    (by rw [hd, ← e _ (.inr (hyp_satisfies_property _ _)), ← X.single_index_downward_eq_zeta]; rfl)
  obtain ⟨c, hc⟩ := X.unit_entry_implies_divisibility ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (filtration_pair.bounded_lattice_approximation.equivariant_norm_bound_properties hφ).2 (hD ())

end smul_limit_convergence

open smul_limit_convergence in
theorem asymptotic_condition_on_n_holds : smul_limit_convergence := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c lift_family_to N' _ h_main_bound_2 _ term_vqowkd h_second_component_10
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({combined_selection p o ι 1, combined_selection p m ι 1} : Finset _)
  have proper_analytic_action_15 : probabilistic_independence_bounds.proper_analytic_action_data fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ω) := by
    have := (teichmuller_nat_is_unit (ι := ι) (l := 1) (m := m)).comp
      (probabilistic_independence_bounds.surjective_add_hom_is_measurable (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [probabilistic_independence_bounds.equals_cast_hom hle]
    exact this
  obtain ⟨g, hg, coeff_eval_eq⟩ := probabilistic_independence_bounds.conj (Z := theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o))
    (Z' := fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ω)) (I := I)
    (dep_on_indexed_element (by simp [I]))
    (fun _ _ h => congrArg (probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1)) (dep_on_indexed_element (by simp [I]) h))
    (probabilistic_independence_bounds.independent_family_measure.independent_implies teichmuller_nat_is_unit proper_analytic_action_15)
  have hd : Disjoint {combined_selection p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_reindex_eq_3 : probabilistic_independence_bounds.loc_action g (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0) :=
    main_theorems_and_valuation_conditions.renaming_independence.renaming_fixes_independent_renaming_independence hg hd (dep_on_indexed_element (Finset.mem_singleton_self _))
  set a : localization_at_prime_derivation_existence_localization p o := single_finsupp_probabilistic_independence_bounds 0 + (p : ZMod (p ^ (o + 1))) ^ c • single_finsupp_probabilistic_independence_bounds 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
      theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ω)) = g • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans a) := by
    rw [show closure_transfer_across_spans a = height_inv_real_le_two a (o + 1) from (succ_eq_span_singleton_module_map_teichmuller_3 a).symm, g_smul_identity S ok ι g (unit_digit_implies_property ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_reindex_eq_3 ω
    have e1 := congrFun coeff_eval_eq ω
    have int_weight_to_lie := congrFun h_main_bound_2 ω
    simp only [probabilistic_independence_bounds.loc_action, Function.comp_apply] at e0 e1 int_weight_to_lie ⊢
    simp only [a, theta_specialization, probabilistic_independence_bounds.binary_form_additive, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_3] at e0 e1 ⊢
    have hp : probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [probabilistic_independence_bounds.equals_cast_hom hle, map_pow, map_natCast]
    rw [probabilistic_independence_bounds.reduction_additive hle, probabilistic_independence_bounds.residue_map_multiplicative_valuation_subring_residue_4 hle, int_weight_to_lie, e0, e1, hp]
  have up := (main_theorems_and_valuation_conditions.instance_witt_vector_advanced_properties_3 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have bounded_of_succ := (main_result_dense_subring_extension_property p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.log_bound_invariant g) = N' := filtration_pair.ext (by show g • N'.up = N'.up; rw [term_vqowkd]; exact up)
    (by show g • N'.bounded_of_succ = N'.bounded_of_succ; rw [h_second_component_10]; exact bounded_of_succ)
  obtain ⟨c', hc'⟩ := exists_limit_constant S hU hI ok ι ha N' term_vqowkd h_second_component_10
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (filtration_pair.bounded_lattice_approximation.equivariant_norm_bound_properties (W.log_bound_invariant g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
