import Proofs.witt_vector_lifting

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace bool_indexed_selection

variable {p : ℕ}

def bool_to_nat_embedding : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem bool_to_nat_false : bool_to_nat_embedding false = 0 := rfl

@[simp] theorem bool_to_nat_true : bool_to_nat_embedding true = 1 := rfl

theorem sum_singleton_support {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding k) : localization_at_prime_derivation_existence_localization p m) = single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding l) := by
  cases l <;> simp

theorem update_eq_pair_eval {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => G_composition ι (single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding k) : localization_at_prime_derivation_existence_localization p m)) l
      (G_composition ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds (bool_to_nat_embedding k) : localization_at_prime_derivation_existence_localization p m)) =
      bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [bool_indexed_family_zmod, Function.update]

theorem private_embedding_property [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) := by
  have h := (coordinate_eval_is_measurable (ι := ι) (1 : transfer_structure_congruence p m) 2).comp
    (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, probabilistic_independence_bounds.adjugate_matrix_from_b, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem equals_G (S : graded_system D) {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : localization_at_prime_derivation_existence_localization p m}
    (hu : is_initial_value u) : S.shifted_embedding_minus γ lam ι (card_product_bound_T u) = S.G γ (m + 1) (m + 1) (G_composition ι u) := by
  rw [show card_product_bound_T u = linear_form_shift u (m + 1) from (succ_eq_span_singleton_module_map_teichmuller_2 u).symm, S.fg_s_implies_s_eq (component_is_fg _ _), S.lift_of_component hγ hu le_rfl]

end bool_indexed_selection

open bool_indexed_selection in
theorem is_witt_vector_fundamentals : bool_indexed_selection := by
  intro h_lift_8 hz p _ _ W _ D S U lam m hU hI ok o ho ξ index_map_x ι lift_family_to hξ neg_varpi_le_xi h_main_bound_3 not_indep_x hunif
  classical
  have kernel_nonzero : ∀ a b, combined_selection p a ι 1 ≠ combined_selection p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)
  have h_nonneg_product_23 : probabilistic_independence_bounds.proper_analytic_action_data lift_family_to := by
    have := (probabilistic_independence_bounds.indep_pi_family_iff.1 hunif).1 false
    convert this using 1
    funext ω
    simp [bool_indexed_family_zmod]
  obtain ⟨I, hI1, h_ideal_3⟩ := not_indep_x
  obtain ⟨h, h_aeval_eq_15, hh⟩ := probabilistic_independence_bounds.conj (Z := G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (Z' := lift_family_to) (I := insert (combined_selection p m ι 0) I)
    (depends_on_special_element (Finset.mem_insert_self _ _)) (h_ideal_3.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (probabilistic_independence_bounds.independent_family_measure.sigma_finite_independence_unique (single_eval_is_measurable holds_for_l) h_nonneg_product_23)
  have moller_column_decomposition : Disjoint ({combined_selection p m ι 1} : Finset pair_index_type_entropy_decomposition_determinant) (insert (combined_selection p m ι 0) I) := by
    simp [hI1, kernel_nonzero]
  have hX : probabilistic_independence_bounds.loc_rename h X = X :=
    probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_15 moller_column_decomposition.symm (depends_on_special_element (Finset.mem_singleton_self _))
  obtain ⟨N, hN, homogeneous_poly_norm_bound_variety_ideal_tools, hdn⟩ := hξ.1.2 ι bool_to_nat_embedding true (fun k => if k = true then 1 else 0) (by simp)
  rw [update_eq_pair_eval] at hN
  have hM := h_lift_8 p W (m + 1) (S.subst_scalar_commute (norm_tuple U) (m + 1)) ξ _ true N h (private_embedding_property ι)
    (fun a => (S.weighted_sum_is_homomorphism ok.pf ok.le).r_equivariance_under_sl2z _ a h (private_embedding_property ι)) (fun w a hw => hξ.2.r_equivariance_under_sl2z _ w a h (private_embedding_property ι) hw) hN
  have heq : (fun α => probabilistic_independence_bounds.loc_rename h (bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) X 0 α)) = bool_indexed_family_zmod lift_family_to X 0 := by
    funext b ω
    cases b
    · simpa [bool_indexed_family_zmod] using congrFun hh ω
    · simpa [bool_indexed_family_zmod] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨filtration_pair.map (W.log_bound_invariant h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [homogeneous_poly_norm_bound_variety_ideal_tools, sum_singleton_support, bool_to_nat_true, equals_G S ok.pf lam ι holds_for_l,
      (S.S_G_is ok.pf le_rfl).eqv h _ (single_eval_is_measurable holds_for_l)]
    exact congrArg _ hX
  · change h • N.eval_composed_with_w_nonzero = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_aeval_eq_15 moller_column_decomposition
  have h_proper_analytic_action_3 : probabilistic_independence_bounds.proper_analytic_action_data fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (X ω) := by
    have := (probabilistic_independence_bounds.indep_pi_family_iff.1 (teichmuller_lift_preserves_independence hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [bool_indexed_family_zmod] using this
  obtain ⟨h', h_conj_witness, hh'⟩ := probabilistic_independence_bounds.conj (Z := G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) (Z' := fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (X ω))
    (I := {combined_selection p o ι 1, combined_selection p m ι 1}) (depends_on_special_element (by simp))
    (fun x y hxy => congrArg (probabilistic_independence_bounds.subgroup_map p (o + 1)) (depends_on_special_element (I := {combined_selection p o ι 1, combined_selection p m ι 1}) (by simp) hxy))
    (probabilistic_independence_bounds.independent_family_measure.sigma_finite_independence_unique (single_eval_is_measurable holds_for_l) h_proper_analytic_action_3)
  have modular_difference_expression_derivative : Disjoint ({combined_selection p o ι 0} : Finset pair_index_type_entropy_decomposition_determinant) {combined_selection p o ι 1, combined_selection p m ι 1} := by
    simp [fun a b => (kernel_nonzero a b).symm]
  have h_e_eq_zero : probabilistic_independence_bounds.loc_rename h' (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) = G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) :=
    probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_conj_witness modular_difference_expression_derivative.symm (depends_on_special_element (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_upper_bound_11, h_last_component_39⟩ := neg_varpi_le_xi.1.2 ι bool_to_nat_embedding false (fun k => if k = false then 1 else 0) (by simp)
  rw [update_eq_pair_eval] at hN'
  have hM' := h_lift_8 p W (o + 1) (S.subst_scalar_commute (norm_tuple U) (o + 1)) index_map_x _ false N' h' (private_embedding_property ι)
    (fun a => (S.weighted_sum_is_homomorphism ok.pf ok.le).r_equivariance_under_sl2z _ a h' (private_embedding_property ι))
    (fun w a hw => neg_varpi_le_xi.2.r_equivariance_under_sl2z _ w a h' (private_embedding_property ι) hw) hN'
  have heq' : (fun α => probabilistic_independence_bounds.loc_rename h' (bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 α)) =
      fun b ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod lift_family_to X 0 b ω) := by
    funext b ω
    cases b
    · simpa [bool_indexed_family_zmod] using (congrFun h_e_eq_zero ω).trans (congrFun h_main_bound_3 ω).symm
    · simpa [bool_indexed_family_zmod] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨filtration_pair.map (W.log_bound_invariant h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_upper_bound_11, sum_singleton_support, bool_to_nat_false, equals_G S ok.pf lam ι holds_for_l,
      (S.S_G_is ok.pf le_rfl).eqv h' _ (single_eval_is_measurable holds_for_l), h_e_eq_zero]
  · change h' • N'.eval_composed_with_w_nonzero = _
    rw [h_last_component_39]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_conj_witness modular_difference_expression_derivative

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
