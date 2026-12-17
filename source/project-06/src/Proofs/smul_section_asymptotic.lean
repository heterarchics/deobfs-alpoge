import Proofs.asymptotic_prop_conditions
import Proofs.conditional_majorant
import Proofs.fixed_point_outside_finite
import Proofs.dense_subring_extension

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace smul_limit_convergence
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem g_smul_identity (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : finsupp_zmod_p_pow p m}
    (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a i) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (probabilistic_independence_bounds.loc_rename g (teichmuller_rep_eval ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

theorem exists_limit_constant (hU : IsOpen U) (hI : U ⊆ support_interval p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : finsupp_zmod_p_pow p o}
    (ha : a 0 = 1) (N' : filtration_pair W.M) (hu : N'.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)))
    (hd : N'.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.bounded_lattice_approximation p D c (S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.sweep_map_factorization hU hI ok o ι
  have hN : N' = (X.coordinate_cell 0).map hφ := filtration_pair.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.coordinate_cell_up_is_zeta]; rfl)
    (by rw [hd, ← e _ (.inr (hyp_preserves_fg _ _)), ← X.single_index_downward_eq_zeta]; rfl)
  obtain ⟨c, hc⟩ := X.finsupp_single_eval_eq_one_module_map_teichmuller ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (filtration_pair.bounded_lattice_approximation.norm_bound_map_equiv hφ).2 (hD ())

end smul_limit_convergence

open smul_limit_convergence in
theorem asymptotic_condition_on_n_holds : smul_limit_convergence := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c lift_family_to N' _ h_main_bound_3 _ term_dtouxi h_second_component_6
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({combined_selection p o ι 1, combined_selection p m ι 1} : Finset _)
  have proper_analytic_action : probabilistic_independence_bounds.uniform_random_variable fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω) := by
    have := (zmod_nat_indep (ι := ι) (l := 1) (m := m)).comp
      (probabilistic_independence_bounds.surj_hom_preserves_independence (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [probabilistic_independence_bounds.cast_zmod_eq_cast_hom hle]
    exact this
  obtain ⟨g, hg, coeff_eval_eq⟩ := probabilistic_independence_bounds.conj (Z := teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o))
    (Z' := fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)) (I := I)
    (depends_on_special_element (by simp [I]))
    (fun _ _ h => congrArg (probabilistic_independence_bounds.subgroup_map p (o + 1)) (depends_on_special_element (by simp [I]) h))
    (probabilistic_independence_bounds.independent_family_measure.sigma_finite_independence_unique zmod_nat_indep proper_analytic_action)
  have hd : Disjoint {combined_selection p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_reindex_eq_2 : probabilistic_independence_bounds.loc_rename g (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0) :=
    main_theorems_and_valuation_conditions.renaming_independence.renaming_fixes_independent_renaming_independence hg hd (depends_on_special_element (Finset.mem_singleton_self _))
  set a : finsupp_zmod_p_pow p o := single_finsupp_probabilistic_independence_bounds 0 + (p : ZMod (p ^ (o + 1))) ^ c • single_finsupp_probabilistic_independence_bounds 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
      teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)) = g • S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family a) := by
    rw [show to_subspace_family a = span_scaled_element a (o + 1) from (succ_eq_span_singleton_module_map_teichmuller_2 a).symm, g_smul_identity S ok ι g (unit_entry_implies_initial_value ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_reindex_eq_2 ω
    have e1 := congrFun coeff_eval_eq ω
    have int_mv_polynomial_eval := congrFun h_main_bound_3 ω
    simp only [probabilistic_independence_bounds.loc_rename, Function.comp_apply] at e0 e1 int_mv_polynomial_eval ⊢
    simp only [a, teichmuller_rep_eval, probabilistic_independence_bounds.eval_poly_add_gl2_transform_polynomials, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_2] at e0 e1 ⊢
    have hp : probabilistic_independence_bounds.subgroup_map p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [probabilistic_independence_bounds.cast_zmod_eq_cast_hom hle, map_pow, map_natCast]
    rw [probabilistic_independence_bounds.cast_zmod_add hle, probabilistic_independence_bounds.cast_zmod_mul hle, int_mv_polynomial_eval, e0, e1, hp]
  have up := (main_theorems_and_valuation_conditions.instance_witt_vector_advanced_properties_3 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have eval_composed_with_w_nonzero := (main_result_dense_subring_extension_property p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.log_bound_invariant g) = N' := filtration_pair.ext (by show g • N'.up = N'.up; rw [term_dtouxi]; exact up)
    (by show g • N'.eval_composed_with_w_nonzero = N'.eval_composed_with_w_nonzero; rw [h_second_component_6]; exact eval_composed_with_w_nonzero)
  obtain ⟨c', hc'⟩ := exists_limit_constant S hU hI ok ι ha N' term_dtouxi h_second_component_6
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (filtration_pair.bounded_lattice_approximation.norm_bound_map_equiv (W.log_bound_invariant g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
