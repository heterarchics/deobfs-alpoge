module
public import Proofs.filter_inner_product_bounds
public import Proofs.span_decomposition_properties
public import Proofs.coordinate_projection_measurable
import Proofs.lifted_eval_independence

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.low_filtration_decomposition
open normed_smul_metric_space probabilistic_independence_bounds conditional_lift_independence
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : cost_structure p m}

theorem low_equals (d : ℕ) : low p m d = const_map_witt_vector_valuation_filtration_2 (1 : transfer_structure_congruence p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_iff_divisibility fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem low_monotone_in_d_low_filtration_decomposition_2 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem low_disjoint_span_v (d : ℕ) : Disjoint (low p m d) (.span _ {single_finsupp_probabilistic_independence_bounds d}) :=
  (low_compl_shift d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem low_succ_decompose (h : single_finsupp_probabilistic_independence_bounds d ∈ C) : C ⊓ low p m (d + 1) = .span _ {single_finsupp_probabilistic_independence_bounds d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {single_finsupp_probabilistic_independence_bounds d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem low_distrib_over_sup (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) (h' : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ tail_span 1 d := by
    rw [sup_sup_distrib_right, ← decomposition_via_low_shift h, ← decomposition_via_low_shift h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (low_compl_shift d).symm.inf_eq_bot, sup_bot_eq]

theorem fg_subtraction_formula (h : N.FG) (C : cost_structure p m) : log_relative_index N C = log_relative_index N ⊥ - log_relative_index (N ⊓ C) ⊥ := by
  rw [distance_additive_chain bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), distance_meet_right, add_sub_cancel_right]

theorem top_subtraction_formula (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) : log_relative_index ⊤ C = log_relative_index (low p m d) ⊥ - log_relative_index (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((low_compl_shift d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (decomposition_via_low_shift h).ge) _))
  rw [← top, distance_join_left, fg_subtraction_formula (low_is_fg d), inf_comm]

theorem weight_addition_identity_low_filtration_decomposition_2 (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) :
    inner_product_module_map_teichmuller p γ γ + inner_product_module_map_teichmuller p γ (lam • indicator_one_on_support p - γ) = lam * integral_single p γ := by
  rw [← inner_product_add_right hγ.1 ((integrable_indicator_one.smul lam).sub_2 hγ.1.1).1 hγ.1, inner_product_module_map_teichmuller, integral_single, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ support_interval p
  · simp [indicator_one_on_support, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem zmod_nat_indep (l : ℕ) : uniform_random_variable (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := satisfies_eqv ι 1 l

theorem finset_v_l_satisfies_property (s : Finset ℕ) : mutually_independent fun l : s => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) :=
  (indep_pi_family_iff.1 (index_pairing_independence.lifted_eval_finset_independent ι (1 : transfer_structure_congruence p m) s)).2

theorem support_inclusion_below_d {l : ℕ} (h : l < d) {y : W.M.F} (hy : stabilizer_of_fixed_point (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) y) :
    stabilizer_of_fixed_point (main_implication_from_degree (variable_set_upto_n (p ^ (m + 1)) ι d)) y :=
  hy.mono (depends_on_subset (eval_depends_on_finite_vars ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem succ_union (q d : ℕ) : variable_set_upto_n q ι (d + 1) = variable_set_upto_n q ι d ∪ mapped_finset_image q ι {d} := by
  rw [variable_set_upto_n, variable_set_upto_n, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem disjoint_singleton_2 (q d : ℕ) : Disjoint (variable_set_upto_n q ι d) (mapped_finset_image q ι {d}) := disjointness_preserved_under_image (by simp)

theorem v_d_indep_complement (d : ℕ) : Indep (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m)) (main_implication_from_degree (variable_set_upto_n (p ^ (m + 1)) ι d)) :=
  indep_of_disjoint_supports_probabilistic_independence_bounds (depends_on_mapped_support ι (s := {d}) Finsupp.support_single_subset) (reindex_depends_on _)
    (disjoint_singleton_2 _ d).symm

theorem dim_v_d_eq_dim_complement (d : ℕ) : kernel_quotient_path_construction W (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m)) = kernel_quotient_path_construction W (main_implication_from_degree (mapped_finset_image (p ^ (m + 1)) ι {d})) := by
  rw [of_decomposition_independent_family_triangular_decomposition, conditional_lift_independence.independent_family_singleton, teichmuller_rep_eval, eval_single_basis, ← (specific_block_is_configuration (linear_le_two_pow p m) _).top, top_eq_of_construction]

variable [W.IsDense]

theorem inf_add_assoc_with_span {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • indexed_module_construction W I) = x ⊞₂ y ⊞₂ c • indexed_module_construction W I :=
  (normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul (complement_sup_eq_zero I) c) ((dense_implies_membership_in_span hx).subrelation_scalar_mult c) ((dense_implies_membership_in_span hy).subrelation_scalar_mult c)).symm

theorem partial_sum_support_and_property {x : ℕ → W.M.F} (hx : ∀ l, is_nonpositive_on_special_set (x l) ∧ stabilizer_of_fixed_point (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (x l)) (d : ℕ) :
    is_nonpositive_on_special_set (box_finset_sum (Finset.range d) x) ∧ stabilizer_of_fixed_point (main_implication_from_degree (variable_set_upto_n (p ^ (m + 1)) ι d)) (box_finset_sum (Finset.range d) x) :=
  ⟨(pi_conjugate_pair_sum_properties (Z := fun l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (finset_v_l_satisfies_property _) fun l _ => conjugate_pair_zero (hx l).1 (hx l).2).1,
    (config_range_nonempty_closed _).1.box_finset_sum fun l hl => support_inclusion_below_d (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : graded_system D) (hγ : approximation_transfer_3 p γ)
include hγ

theorem norm_bound_on_truncated_submodule (h : N ≤ low p m d) : stabilizer_of_fixed_point (main_implication_from_degree (variable_set_upto_n (p ^ (m + 1)) ι d)) (S.canonical_lift_to_function γ ι N) :=
  (S.lift_properties_for_fg_elements hγ (fg_downward_closed (low_is_fg d) h)).2.1.mono (depends_on_subset (eval_depends_on_finite_set h))

theorem property_holds_on_truncated_submodule (h : N ≤ low p m d) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) (S.canonical_lift_to_function γ ι N) :=
  (norm_bound_on_truncated_submodule S hγ h).atom_in_empty_support (reindex_depends_on _)

theorem g_in_cone {n : ℕ} {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) : is_nonpositive_on_special_set (S.G γ n n E) ∧ stabilizer_of_fixed_point E (S.G γ n n E) :=
  ⟨(S.S_G_is hγ le_rfl).phi_satisfies_property E hE, (S.S_G_is hγ le_rfl).eqv.holds_operator_norm_indicator_properties hE⟩

theorem co_in_cone {n : ℕ} {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (lam : ℝ≥0) :
    is_nonpositive_on_special_set (S.co γ lam n E) ∧ stabilizer_of_fixed_point E (S.co γ lam n E) :=
  ⟨(S.co_is_valid hγ lam n).phi_satisfies_property E hE, (S.co_is_valid hγ lam n).eqv.holds_operator_norm_indicator_properties hE⟩

theorem co_dominates_g (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    conjugate_pair E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(g_in_cone S hγ hE).1, (co_in_cone S hγ hE lam).1, S.g_top_plus_co_eq_scaled_W hγ le hE ▸ (loc_implies_of_map hE.1).smul lam, (g_in_cone S hγ hE).2,
    (co_in_cone S hγ hE lam).2⟩

theorem low_decomposition_as_sup (d : ℕ) : S.canonical_lift_to_function γ ι (low p m d) =
    box_finset_sum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := by
  have flat : independent_family_independent_family_triangular_decomposition (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) :=
    pi_conjugate_pair_of_members (Z := fun l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (finset_v_l_satisfies_property _) fun l _ => g_in_cone S hγ (zmod_nat_indep l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, low_equals, S.lift_agrees_with_construction hγ fun _ => le_rfl]
  rfl

theorem span_decomposition_of_submodule (h : N ≤ low p m d) :
    S.canonical_lift_to_function γ ι (.span _ {single_finsupp_probabilistic_independence_bounds d} ⊔ N) = S.G γ (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m)) ⊞₂ S.canonical_lift_to_function γ ι N := by
  rw [← S.lift_of_component hγ (show is_initial_value (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m) from unnamed_module_map_teichmuller 1 d) le_rfl, succ_eq_span_singleton_module_map_teichmuller_2,
    S.fg_sup_metric_identity hγ (Submodule.fg_span_singleton _) (fg_downward_closed (low_is_fg d) h),
    ((low_disjoint_span_v d).symm.mono_right h).eq_bot, S.lift_of_bottom_is_zero hγ, infop_zero_right]

theorem sup_of_g_and_co_equals_scaled_module (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.canonical_lift_to_function γ ι (low p m d) ⊞₂ box_finset_sum (Finset.range d) (fun l => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) =
      lam • kernel_quotient_path_construction W (main_implication_from_degree (variable_set_upto_n (p ^ (m + 1)) ι d)) := by
  rw [low_decomposition_as_sup S hγ, of_range_decomposition ι (identity_is_triangular d : eventually_stabilizing_equiv.stabilized_up_to_n (1 : transfer_structure_congruence p m) d), finsum_smul_distrib_probabilistic_independence_bounds,
    (pi_conjugate_pair_sum_properties (Z := fun l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (finset_v_l_satisfies_property _) fun l _ => co_dominates_g S hγ le (zmod_nat_indep l)).2.2]
  exact conditional_lift_independence.finsum_congr_probabilistic_independence_bounds fun l _ => S.g_top_plus_co_eq_scaled_W hγ le (zmod_nat_indep l)

theorem orthogonal_complement_bound_low_filtration_decomposition (h : N ≤ low p m d) : inner_product_module_map_teichmuller p γ (lam • indicator_one_on_support p - γ) * log_relative_index N ⊥ ≤
    inner_product_form (S.canonical_lift_to_function γ ι N) (box_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) := by
  have hγ' : approximation_transfer_3 p (lam • indicator_one_on_support p - γ) := (integrable_indicator_one.smul lam).sub_2 hγ.1.1
  have frobenius_coefficient_filter_bound : ∀ l, is_nonpositive_on_special_set (lam • lower_step_map D (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) ∧
      stabilizer_of_fixed_point (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (lam • lower_step_map D (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) := fun l =>
    ⟨((graded_system.diagonal_is_valid_measure (D := D) _).phi_satisfies_property _ (zmod_nat_indep l)).smul lam,
      (config_range_nonempty_closed _).1.smul lam _ ((graded_system.diagonal_is_valid_measure (D := D) _).eqv.holds_operator_norm_indicator_properties (zmod_nat_indep l))⟩
  have co_gaussian_formula : ∀ E, S.G (lam • indicator_one_on_support p - γ) (m + 1) (m + 1) E ⊞₂ lam • lower_step_map D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.S_G_at_top_equals_S_Z]; rfl
  have split := (pi_conjugate_pair_sum_properties (s := Finset.range d) (Z := fun l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (finset_v_l_satisfies_property _) fun l _ =>
    ⟨(g_in_cone S hγ' (zmod_nat_indep l)).1, (frobenius_coefficient_filter_bound l).1, co_gaussian_formula _ ▸ (co_in_cone S hγ (zmod_nat_indep l) lam).1,
      (g_in_cone S hγ' (zmod_nat_indep l)).2, (frobenius_coefficient_filter_bound l).2⟩).2.2
  simp only [co_gaussian_formula] at split
  rw [← split, ← low_decomposition_as_sup S hγ', ← S.fg_eq_scalar_mul_bot hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.fg_nonneg_pairing hγ (fg_downward_closed (low_is_fg d) h) ⟨_, (partial_sum_support_and_property frobenius_coefficient_filter_bound d).2⟩)).trans (inner_add_le_right _ _ _)

end entropy_decomposition_determinant.module_map_teichmuller.low_filtration_decomposition
