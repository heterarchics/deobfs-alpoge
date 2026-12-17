import Proofs.witt_vector_lifting

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace bool_indexed_selection

variable {p : ℕ}

def bool_to_nat_embedding : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem bool_to_nat_false : bool_to_nat_embedding false = 0 := rfl

@[simp] theorem bool_to_nat_true : bool_to_nat_embedding true = 1 := rfl

theorem finsum_single_element {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding k) : localization_at_prime_derivation_existence_localization p m) = single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding l) := by
  cases l <;> simp

theorem update_eq_pair_eval {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => theta_specialization ι (single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding k) : localization_at_prime_derivation_existence_localization p m)) l
      (theta_specialization ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding k) : localization_at_prime_derivation_existence_localization p m)) =
      bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [bool_indexed_family_zmod, Function.update]

theorem private_embedding_property [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) := by
  have h := (coordinate_expansion_is_polynomial (ι := ι) (1 : transfer_structure_congruence p m) 2).comp
    (probabilistic_independence_bounds.equiv_is_measurable (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, probabilistic_independence_bounds.apply_group_element_at_index, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem equals_G (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0} (hγ : polynomial_function_family p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : localization_at_prime_derivation_existence_localization p m}
    (hu : is_initial_value u) : S.modular_filter_def γ lam ι (closure_transfer_across_spans u) = S.G γ (m + 1) (m + 1) (theta_specialization ι u) := by
  rw [show closure_transfer_across_spans u = height_inv_real_le_two u (m + 1) from (succ_eq_span_singleton_module_map_teichmuller_3 u).symm, S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _), S.constructed_object_at_coordinate_equals_G hγ hu le_rfl]

end bool_indexed_selection

open bool_indexed_selection in
theorem is_witt_vector_fundamentals : bool_indexed_selection := by
  intro h_lift_4 hz p _ _ W _ D S U lam m hU hI ok o ho ξ index_map_2 ι lift_family_to hξ neg_varpi_le_xi h_main_bound_2 not_indep_x hunif
  classical
  have kernel_nonzero : ∀ a b, combined_selection p a ι 1 ≠ combined_selection p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)
  have h_nonneg_product_26 : probabilistic_independence_bounds.proper_analytic_action_data lift_family_to := by
    have := (probabilistic_independence_bounds.indep_pi_iff.1 hunif).1 false
    convert this using 1
    funext ω
    simp [bool_indexed_family_zmod]
  obtain ⟨I, hI1, h_ideal_2⟩ := not_indep_x
  obtain ⟨h, h_aeval_eq_13, hh⟩ := probabilistic_independence_bounds.conj (Z := theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (Z' := lift_family_to) (I := insert (combined_selection p m ι 0) I)
    (dep_on_indexed_element (Finset.mem_insert_self _ _)) (h_ideal_2.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (probabilistic_independence_bounds.independent_family_measure.independent_implies (coordinate_of_element_is_polynomial single_finsupp_is_initial_value) h_nonneg_product_26)
  have moller_column_decomposition : Disjoint ({combined_selection p m ι 1} : Finset pair_index_type_entropy_decomposition_determinant) (insert (combined_selection p m ι 0) I) := by
    simp [hI1, kernel_nonzero]
  have hX : probabilistic_independence_bounds.loc_action h X = X :=
    probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds h_aeval_eq_13 moller_column_decomposition.symm (dep_on_indexed_element (Finset.mem_singleton_self _))
  obtain ⟨N, hN, bound_monotone_exponent, hdn⟩ := hξ.1.2 ι bool_to_nat_embedding true (fun k => if k = true then 1 else 0) (by simp)
  rw [update_eq_pair_eval] at hN
  have hM := h_lift_4 p W (m + 1) (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ _ true N h (private_embedding_property ι)
    (fun a => (S.property_row_ops_weighted_comb ok.pf ok.le).r_equivariance_under_sl2z _ a h (private_embedding_property ι)) (fun w a hw => hξ.2.r_equivariance_under_sl2z _ w a h (private_embedding_property ι) hw) hN
  have heq : (fun α => probabilistic_independence_bounds.loc_action h (bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) X 0 α)) = bool_indexed_family_zmod lift_family_to X 0 := by
    funext b ω
    cases b
    · simpa [bool_indexed_family_zmod] using congrFun hh ω
    · simpa [bool_indexed_family_zmod] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨filtration_pair.map (W.log_bound_invariant h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [bound_monotone_exponent, finsum_single_element, bool_to_nat_true, equals_G S ok.pf lam ι single_finsupp_is_initial_value,
      (S.G_satisfies_property ok.pf le_rfl).eqv h _ (coordinate_of_element_is_polynomial single_finsupp_is_initial_value)]
    exact congrArg _ hX
  · change h • N.bounded_of_succ = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_aeval_eq_13 moller_column_decomposition
  have h_proper_analytic_action_8 : probabilistic_independence_bounds.proper_analytic_action_data fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (X ω) := by
    have := (probabilistic_independence_bounds.indep_pi_iff.1 (truncation_preserves_property_module_map_teichmuller hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [bool_indexed_family_zmod] using this
  obtain ⟨h', h_conj_witness, hh'⟩ := probabilistic_independence_bounds.conj (Z := theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) (Z' := fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (X ω))
    (I := {combined_selection p o ι 1, combined_selection p m ι 1}) (dep_on_indexed_element (by simp))
    (fun x y hxy => congrArg (probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1)) (dep_on_indexed_element (I := {combined_selection p o ι 1, combined_selection p m ι 1}) (by simp) hxy))
    (probabilistic_independence_bounds.independent_family_measure.independent_implies (coordinate_of_element_is_polynomial single_finsupp_is_initial_value) h_proper_analytic_action_8)
  have modular_difference_expression_derivative : Disjoint ({combined_selection p o ι 0} : Finset pair_index_type_entropy_decomposition_determinant) {combined_selection p o ι 1, combined_selection p m ι 1} := by
    simp [fun a b => (kernel_nonzero a b).symm]
  have h_e_eq_zero : probabilistic_independence_bounds.loc_action h' (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) :=
    probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds h_conj_witness modular_difference_expression_derivative.symm (dep_on_indexed_element (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_upper_bound_10, h_last_component_31⟩ := neg_varpi_le_xi.1.2 ι bool_to_nat_embedding false (fun k => if k = false then 1 else 0) (by simp)
  rw [update_eq_pair_eval] at hN'
  have hM' := h_lift_4 p W (o + 1) (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (o + 1)) index_map_2 _ false N' h' (private_embedding_property ι)
    (fun a => (S.property_row_ops_weighted_comb ok.pf ok.le).r_equivariance_under_sl2z _ a h' (private_embedding_property ι))
    (fun w a hw => neg_varpi_le_xi.2.r_equivariance_under_sl2z _ w a h' (private_embedding_property ι) hw) hN'
  have heq' : (fun α => probabilistic_independence_bounds.loc_action h' (bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 α)) =
      fun b ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (bool_indexed_family_zmod lift_family_to X 0 b ω) := by
    funext b ω
    cases b
    · simpa [bool_indexed_family_zmod] using (congrFun h_e_eq_zero ω).trans (congrFun h_main_bound_2 ω).symm
    · simpa [bool_indexed_family_zmod] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨filtration_pair.map (W.log_bound_invariant h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_upper_bound_10, finsum_single_element, bool_to_nat_false, equals_G S ok.pf lam ι single_finsupp_is_initial_value,
      (S.G_satisfies_property ok.pf le_rfl).eqv h' _ (coordinate_of_element_is_polynomial single_finsupp_is_initial_value), h_e_eq_zero]
  · change h' • N'.bounded_of_succ = _
    rw [h_last_component_31]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_conj_witness modular_difference_expression_derivative

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
