module
public import Proofs.height_pairing_submodule
public import Proofs.digit_lift_decomposition_2
public import Proofs.coordinate_projection_lattice
import Proofs.independent_projections

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.low_filtration_decomposition
open normed_smul_metric_space probabilistic_independence_bounds conditional_lift_independence
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {d : ℕ} {N C C' : theta_function_properties_trace_identities_and_valuation_bounds p m}

theorem low_eq_constant_vector (d : ℕ) : low p m d = sup_of_scaled_elements (1 : transfer_structure_congruence p m) fun _ : Fin d => m + 1 := by
  rw [low, Finsupp.supported_eq_span_single, sup_of_scaled_elements]
  simp only [succ_eq_span_singleton_module_map_teichmuller_3, ← Submodule.span_range_eq_iSup]
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩)

theorem low_monotone_in_d_low_filtration_decomposition_3 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' := by
  exact Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem low_disjoint_span (d : ℕ) : Disjoint (low p m d) (.span _ {single_finsupp_probabilistic_independence_bounds d}) := by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  simpa [single_finsupp_probabilistic_independence_bounds] using (Finsupp.mem_supported' _ _).1 hx d (lt_irrefl d)

omit [Fact p.Prime] in
private theorem low_succ_eq_span_sup (d : ℕ) : low p m (d + 1) = .span _ {single_finsupp_probabilistic_independence_bounds d} ⊔ low p m d := by
  rw [low, low, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
    ← Submodule.span_insert, ← Set.image_insert_eq]
  congr 2
  ext l
  simp [le_iff_lt_or_eq, or_comm]

theorem meet_low_succ_eq_span_sup_meet (h : single_finsupp_probabilistic_independence_bounds d ∈ C) : C ⊓ low p m (d + 1) = .span _ {single_finsupp_probabilistic_independence_bounds d} ⊔ C ⊓ low p m d := by
  rw [low_succ_eq_span_sup, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h),
    inf_comm]

theorem meet_low_distributes_over_sup (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) (h' : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = C ⊓ low p m d ⊔ C' ⊓ low p m d ⊔ tail_span 1 d := by
    conv_lhs => rw [eq_compl_low_join_of_forall_mem h, eq_compl_low_join_of_forall_mem h']
    rw [sup_sup_sup_comm, sup_idem]
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (low_compl d).symm.inf_eq_bot, sup_bot_eq]

theorem height_fg_decomposition (h : N.FG) (C : theta_function_properties_trace_identities_and_valuation_bounds p m) : log_relative_index N C = log_relative_index N ⊥ - log_relative_index (N ⊓ C) ⊥ := by
  have e := entropy_additive_chain (N'' := ⊥) bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h)
  rw [entropy_meet_right_absorb] at e
  linarith

theorem height_top_filtration_decomposition (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) :
    log_relative_index ⊤ C = log_relative_index (low p m d) ⊥ - log_relative_index (C ⊓ low p m d) ⊥ := by
  have le : tail_span 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  have top : (⊤ : theta_function_properties_trace_identities_and_valuation_bounds p m) = low p m d ⊔ C :=
    le_antisymm ((low_compl d).sup_eq_top.ge.trans (sup_le_sup_left le _)) le_top
  rw [top, entropy_join_left_absorb, height_fg_decomposition (low_is_finitely_generated d), inf_comm (low p m d)]

theorem weight_addition_identity_low_filtration_decomposition_3 (hγ : polynomial_function_family p γ) (le : ∀ μ, γ μ ≤ lam) :
    inner_product_module_map_teichmuller p γ γ + inner_product_module_map_teichmuller p γ (lam • indicator_one_on_support p - γ) = lam * integral_single p γ := by
  rw [← p_functional_additive_in_second_arg hγ.1 ((property_of_base_function.smul lam).sub_2 hγ.1.1).1 hγ.1, inner_product_module_map_teichmuller, integral_single,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ support_interval p
  · simp [indicator_one_on_support, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem teichmuller_nat_is_unit (l : ℕ) : proper_analytic_action_data (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := by
  exact index_pairing_independence.independent_single_proj ι 1 l

theorem v_d_family_independent_on_finset (s : Finset ℕ) : mutually_independent fun l : s => theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) := by
  exact (indep_pi_iff.1 (index_pairing_independence.independent_proj_finset ι 1 s)).2

theorem support_in_span_below_d {l : ℕ} (h : l < d) {y : W.M.F} (hy : stabilizer_of_coloring (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) y) :
    stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d)) y := by
  refine hy.mono (coordinate_projection_support.depends_on_implies_order (eval_depends_on_finite_support ι ?_))
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 h))

theorem filtration_succ_union (q d : ℕ) : character_set_range q ι (d + 1) = character_set_range q ι d ∪ image_finset_under_embedding_independent_family_triangular_decomposition q ι {d} := by
  rw [character_set_range, character_set_range, image_finset_under_embedding_independent_family_triangular_decomposition, Finset.range_add_one, Finset.image_insert, Finset.image_singleton,
    Finset.insert_eq, Finset.union_comm]

theorem filtration_parts_disjoint (q d : ℕ) : Disjoint (character_set_range q ι d) (image_finset_under_embedding_independent_family_triangular_decomposition q ι {d}) := by
  exact disjoint_image_under_shift (Finset.disjoint_singleton_right.2 (by simp))

theorem v_d_indep_from_filtration (d : ℕ) : Indep (theta_specialization ι (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m)) (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d)) := by
  exact indep_of_disjoint_index_sets (depends_on_support_subset ι Finsupp.support_single_subset) (depends_on_projection _)
    (filtration_parts_disjoint _ d).symm

theorem height_v_d_eq_height_singleton (d : ℕ) : gamma_condition W (theta_specialization ι (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m)) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (m + 1)) ι {d})) := by
  rw [show theta_specialization ι (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m) = submodule_finite_support_basis _ (ι d) from eval_single_probabilistic_independence_bounds ι d,
    ← (is_probabilistic_independence_bounds_3 (prime_at_least_two p m) (ι d)).top, top_of_construction_eq, image_finset_under_embedding_independent_family_triangular_decomposition, Finset.image_singleton]

variable [W.IsDense]

theorem frechet_sum_assoc_with_scaled {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y)
    (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • indexed_module_construction W I) = x ⊞₂ y ⊞₂ c • indexed_module_construction W I := by
  exact (normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity (antipodal_smul (lift_sum_eq_zero I) c) ((dense_finset_coverage hx).relation_smul_left c)
    ((dense_finset_coverage hy).relation_smul_left c)).symm

theorem partial_sum_independence_and_support {x : ℕ → W.M.F} (hx : ∀ l, is_nonpositive_on_special_set (x l) ∧ stabilizer_of_coloring (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (x l))
    (d : ℕ) :
    is_nonpositive_on_special_set (span_of_finset_pairwise (Finset.range d) x) ∧ stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d)) (span_of_finset_pairwise (Finset.range d) x) := by
  exact ⟨(product_map_conditional_expectation (Z := fun l => theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (v_d_family_independent_on_finset _)
    fun l _ => pair_integral_fixed_zero (hx l).1 (hx l).2).1,
    (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun l hl => support_in_span_below_d (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : zeta_measure_structure D) (hγ : polynomial_function_family p γ)
include hγ

theorem support_of_filtration_element (h : N ≤ low p m d) : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d)) (S.canonical_lift_to_function γ ι N) := by
  refine (S.constructed_object_properties_for_finitely_generated hγ (submodule_fg_of_le_fg (low_is_finitely_generated d) h)).2.1.mono (coordinate_projection_support.depends_on_implies_order
    fun _ _ agree => funext fun a => eval_depends_on_finite_support ι (fun l hl => ?_) agree)
  exact Finset.mem_range.2 ((Finsupp.mem_supported _ _).1 (h a.2) hl)

theorem cone_membership_at_low_bound (h : N ≤ low p m d) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (m + 1)) ι d) (S.canonical_lift_to_function γ ι N) := by
  exact (support_of_filtration_element S hγ h).indep_implies_determined (depends_on_projection _)

private theorem co_set_is_cone {n : ℕ} {E : saturation_set → ZMod (p ^ n)} (lam : ℝ≥0) :
    Cone (S.def_dense_subspace_set n E) (S.co γ lam n E) := by
  rw [zeta_measure_structure.co, ← S.G_diag_equals_Z]
  exact (Cone.gen (.inl ⟨_, n, (property_of_base_function.smul lam).sub_2 hγ.1.1, le_rfl, rfl⟩)).box
    (.smul lam (.gen (.inr (.inl rfl))))

omit hγ in
private theorem cone_elements_are_orthogonal {n : ℕ} {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) {x y : W.M.F}
    (hx : Cone (S.def_dense_subspace_set n E) x) (hy : Cone (S.def_dense_subspace_set n E) y) : pair_integral_fixed E x y :=
  have f := (S.cone_nonempty_and_members_in_E hE).2
  ⟨(f _ hx).1, (f _ hy).1, (f _ (hx.box hy)).1, (f _ hx).2, (f _ hy).2⟩

theorem g_output_in_cone {n : ℕ} {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    is_nonpositive_on_special_set (S.G γ n n E) ∧ stabilizer_of_coloring E (S.G γ n n E) := by
  exact (S.cone_nonempty_and_members_in_E hE).2 _ (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩))

theorem co_output_in_cone {n : ℕ} {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) (lam : ℝ≥0) :
    is_nonpositive_on_special_set (S.co γ lam n E) ∧ stabilizer_of_coloring E (S.co γ lam n E) := by
  exact (S.cone_nonempty_and_members_in_E hE).2 _ (co_set_is_cone S hγ lam)

theorem g_set_le_co_set (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    pair_integral_fixed E (S.G γ n n E) (S.co γ lam n E) := by
  exact cone_elements_are_orthogonal S hE (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩)) (co_set_is_cone S hγ lam)

theorem low_as_finset_sup (d : ℕ) : S.canonical_lift_to_function γ ι (low p m d) =
    span_of_finset_pairwise (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := by
  have flat : independent_family_independent_family_triangular_decomposition (Finset.univ.map (Fin.valEmbedding (n := d)))
      fun l => S.G γ (m + 1) (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) :=
    independent_family_measure_property (v_d_family_independent_on_finset _) fun l _ => g_output_in_cone S hγ (teichmuller_nat_is_unit l)
  rw [low_eq_constant_vector, S.constructed_object_factors_through_evaluation hγ fun _ => le_rfl, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    flat.map]
  rfl

theorem low_span_decomposition (h : N ≤ low p m d) :
    S.canonical_lift_to_function γ ι (.span _ {single_finsupp_probabilistic_independence_bounds d} ⊔ N) = S.G γ (m + 1) (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m)) ⊞₂ S.canonical_lift_to_function γ ι N := by
  have mod := S.fg_sup_metric_identity (ι := ι) hγ (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m))
    (submodule_fg_of_le_fg (low_is_finitely_generated d) h)
  rw [((low_disjoint_span d).symm.mono_right h).eq_bot, S.constructed_object_at_bottom_is_zero hγ, op_zero_right, ← succ_eq_span_singleton_module_map_teichmuller_3,
    S.constructed_object_at_coordinate_equals_G hγ (a := (single_finsupp_probabilistic_independence_bounds d : localization_at_prime_derivation_existence_localization p m)) (basis_vector_is_unit 1 d) le_rfl, succ_eq_span_singleton_module_map_teichmuller_3] at mod
  exact mod.symm

theorem low_plus_co_equals_scaled_module (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.canonical_lift_to_function γ ι (low p m d) ⊞₂
        span_of_finset_pairwise (Finset.range d) (fun l => S.co γ lam (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) =
      lam • gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d)) := by
  rw [low_as_finset_sup S hγ, (product_map_conditional_expectation (v_d_family_independent_on_finset _) fun l _ => g_set_le_co_set S hγ le (teichmuller_nat_is_unit l)).2.2,
    closure_of_range_decomposition ι (is_rational_identity d), scalar_mul_diameter]
  exact conditional_lift_independence.finite_sum_congruence_scaled_grid_lattice_3 fun l _ => S.g_plus_co_equals_scaled_W hγ le (teichmuller_nat_is_unit l)

theorem orthogonality_bound_for_cone (h : N ≤ low p m d) : inner_product_module_map_teichmuller p γ (lam • indicator_one_on_support p - γ) * log_relative_index N ⊥ ≤
    fin_sum_inclusion (S.canonical_lift_to_function γ ι N) (span_of_finset_pairwise (Finset.range d) fun l => S.co γ lam (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) := by
  have co : polynomial_function_family p (lam • indicator_one_on_support p - γ) := (property_of_base_function.smul lam).sub_2 hγ.1.1
  have h_predicate_holds := fun l (_ : l ∈ Finset.range d) => cone_elements_are_orthogonal S (teichmuller_nat_is_unit (ι := ι) (m := m) l)
    (.gen (.inl ⟨_, _, co, le_rfl, rfl⟩)) (.smul lam (.gen (.inr (.inl rfl))))
  simp only [zeta_measure_structure.co, ← S.G_diag_equals_Z]
  rw [← (product_map_conditional_expectation (v_d_family_independent_on_finset _) h_predicate_holds).2.2, ← low_as_finset_sup S co]
  refine le_trans ?_ (additive_pairing _ _ _)
  rw [S.siegel_transform_pairing_with_low hγ co h]
  linarith [S.siegel_transform_nonneg (ι := ι) hγ (submodule_fg_of_le_fg (low_is_finitely_generated d) h)
    ⟨_, (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun l hl => support_in_span_below_d (Finset.mem_range.1 hl) (h_predicate_holds l hl).fix'⟩]

end entropy_decomposition_determinant.module_map_teichmuller.low_filtration_decomposition
