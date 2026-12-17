module
public import Proofs.gamma_bound_majorant
public import Proofs.cone_stabilization
public import Proofs.truncation_filtration_kernel
public import Proofs.character_orthogonality_2
public import Proofs.coordinate_projection_lattice

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

def approximation_bound_with_error (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem zmod_bijective_decomposition {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (truncated_composition_in_kernel p j x, approximation_bound_with_error p n j x) := by
  have lt : ∀ x : ZMod (p ^ n), x.val / p ^ j < p ^ (n - j) := fun x =>
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact x.val_lt)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ ?_, ?_⟩
  · have e₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.fst e)
    have e₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.snd e)
    rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at e₂
    rw [← Nat.div_add_mod x.val (p ^ j), ← Nat.div_add_mod y.val (p ^ j), e₁, e₂]
  · simp [← pow_add, Nat.add_sub_of_le h]
variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : theta_function_properties_trace_identities_and_valuation_bounds p m}

abbrev combined_selection (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : pair_index_type_entropy_decomposition_determinant := trace_JAJA (p ^ (m + 1)) (ι l)

def proper_subtree (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset pair_index_type_entropy_decomposition_determinant :=
  (character_set_range (p ^ (m + 1)) ι d).erase (combined_selection p m ι l)

omit [Fact p.Prime] in
theorem singleton_disjoint_from_punctured : Disjoint {combined_selection p m ι l} (proper_subtree p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
theorem membership_in_punctured_set {k : ℕ} (hk : k < d) (ne : k ≠ l) : combined_selection p m ι k ∈ proper_subtree p m ι l d :=
  Finset.mem_erase.2
    ⟨fun e => ne (ι.injective (index_pairing_independence.injective_character_orthogonality_independence_3.1 e)), index_pairing_independence.mem_iff_exists_lt.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
theorem union_reconstructs_full_set_module_map_teichmuller_3 (hl : l < d) : proper_subtree p m ι l d ∪ {combined_selection p m ι l} = character_set_range (p ^ (m + 1)) ι d := by
  rw [proper_subtree, Finset.union_comm, ← Finset.insert_eq,
    Finset.insert_erase (index_pairing_independence.mem_iff_exists_lt.2 ⟨l, hl, rfl⟩)]
omit [Fact p.Prime] in
theorem dep_on_indexed_element {I : Finset pair_index_type_entropy_decomposition_determinant} (h : combined_selection p m ι l ∈ I) :
    DependsOn (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (I : Set pair_index_type_entropy_decomposition_determinant) := by
  simp only [theta_specialization, single_finsupp_probabilistic_independence_bounds, eval_single_probabilistic_independence_bounds]
  exact index_pairing_independence.member_depends_on h
omit [Fact p.Prime] in
private theorem hyp_one_eq_compl_singleton : hyp (1 : transfer_structure_congruence p m) l = Finsupp.supported _ _ {l}ᶜ :=
  (Finsupp.supported_eq_span_single _ _).symm
omit [Fact p.Prime] in
theorem hyperplane_element_vanishes {a : localization_at_prime_derivation_existence_localization p m} (h : a ∈ hyp 1 l) : a l = 0 :=
  (Finsupp.mem_supported' _ _).1 (hyp_one_eq_compl_singleton ▸ h) l (by simp)
omit [Fact p.Prime] in
theorem dep_on_truncated_set (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (teichmuller_rep_on_submodule ι N) (proper_subtree p m ι l d : Set pair_index_type_entropy_decomposition_determinant) :=
  fun ω ω' e => funext fun a => conditional_lift_independence.depends_on_support_subset ι subset_rfl fun n hn => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact e _ (membership_in_punctured_set ((Finsupp.mem_supported _ _).1 (h a.2) hk)
      fun e' => Finsupp.mem_support_iff.1 hk (e' ▸ hyperplane_element_vanishes (h' a.2)))
theorem span_is_element : (partition_block.image_finset_under_embedding_dense_module_evaluation {combined_selection p m ι l}).Is (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := by
  simp only [theta_specialization, single_finsupp_probabilistic_independence_bounds, eval_single_probabilistic_independence_bounds]
  exact is_probabilistic_independence_bounds_3 (scaled_grid_lattice.two_le_p_pow_succ_scaled_grid_lattice_3 (p := p) (j := m)) _
theorem single_finsupp_is_initial_value : is_initial_value (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) :=
  basis_vector_is_unit 1 l
theorem teichmuller_nat_is_unit : proper_analytic_action_data (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) :=
  coordinate_of_element_is_polynomial single_finsupp_is_initial_value
variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  (ok : base_change_data p γ lam)
namespace zeta_measure_structure
include ok

theorem coefficient_existence_from_function {n j : ℕ} (hj : j ≤ n) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    ∃ y, is_nonpositive_on_special_set y ∧ stabilizer_of_coloring E y ∧
    S.G γ n j E ⊞₂ y = lam • gamma_condition W E ∧
    ∀ j' ≤ j, lam * fin_sum_inclusion (S.G γ n j' E) (gamma_condition W E) ≤
      fin_sum_inclusion (S.G γ n j' E) (S.G γ n j E) + fin_sum_inclusion (S.G γ n j' E) y := by
  have hγ := ok.pf
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1
    (show proper_analytic_action_data (pair_height_add (truncated_composition_in_kernel p j ∘ E) fun ω => approximation_bound_with_error p n j (E ω)) from
      hE.comp (equiv_is_measurable (Equiv.ofBijective _ (zmod_bijective_decomposition hj))))
  have up : ∀ i ≤ j, S.G γ n i E = S.G γ j i (truncated_composition_in_kernel p j ∘ E) := fun i hi =>
    (congrFun (S.G_up_compatibility hi hj) E).symm
  have fU := (fixed_set_of_cocycle_nonempty_closed (fun ω => approximation_bound_with_error p n j (E ω))).1.smul lam _ (W_Z_satisfies_predicate (W := W) h₂.1)
  have fN := (loc_implies_of_construction (W := W) h₂.1).smul lam
  have cN := (S.co_is_convolution hγ lam j).valid_implies_well_formed _ h₁
  have c_i_in_E := (S.co_is_convolution hγ lam j).eqv.span_implies h₁
  refine ⟨_ ⊞₂ S.co γ lam j (truncated_composition_in_kernel p j ∘ E), (indep_box_projection_eq ind.symm fN fU c_i_in_E).2 cN,
    (fixed_set_of_cocycle_nonempty_closed E).1.box _ (stabilizer_of_coloring.mono fU fun _ _ e => congrArg (approximation_bound_with_error p n j) e) _
      (c_i_in_E.mono fun _ _ e => congrArg (truncated_composition_in_kernel p j) e), ?_,
    fun j' hj' => ?_⟩
  · rw [up j le_rfl, op_commutativity,
      ← (dist_add_indep_eq ind.symm fN fU c_i_in_E ((S.G_satisfies_property hγ le_rfl).eqv.span_implies h₁)).2,
      op_commutativity (S.co _ _ _ _), S.g_plus_co_equals_scaled_W hγ ok.le h₁, op_commutativity, ← box_equivariant, ← (indep_pair_map_add_and_orthogonal ind).1]
    exact congrArg _ (W_eq_of_mutual_equiv (fun _ _ e => by simp only [pair_height_add, Function.comp, e])
      fun _ _ e => (zmod_bijective_decomposition hj).1 e)
  · have d := inner_indep_families_zero ind ((S.G_satisfies_property hγ hj').valid_implies_well_formed _ h₁) ((S.G_satisfies_property hγ hj').eqv.span_implies h₁) fU
    have c := S.inner_product_g_with_co_formula hγ ok.le hj' h₁
    rw [← up j' hj'] at d c
    have b := additive_pairing (S.G γ n j' E) (lam • gamma_condition W fun ω => approximation_bound_with_error p n j (E ω))
      (S.co γ lam j (truncated_composition_in_kernel p j ∘ E))
    rw [hermitian_trace_form_symmetric, S.inner_product_top_with_g_formula hγ (hj'.trans hj) hE, S.gram γ γ n j' j E hγ hγ (hj'.trans hj) hj hE,
      min_eq_left hj']
    linarith
theorem exists_ordering_with_property (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.G γ (m + 1) j (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) o ∧ is_nonpositive_on_special_set o ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι l} o ∧
      ∀ j' ≤ j, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.G γ (m + 1) j (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) o
        (S.G γ (m + 1) j' (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) := by
  have hB := span_is_element (p := p) (m := m) (ι := ι) (l := l)
  have hE : proper_analytic_action_data (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := teichmuller_nat_is_unit
  obtain ⟨y, composite_factor, Y_function_D_at_four, sum, extract_witness_from_existential_bounded_field_degree_framework⟩ := S.coefficient_existence_from_function ok hj hE
  have on : ∀ {x : W.M.F}, stabilizer_of_coloring (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) x → (partition_block.image_finset_under_embedding_dense_module_evaluation {combined_selection p m ι l}).is_pull_family x :=
    fun h => h.on hB.ge
  obtain ⟨weight_inverse_exists, valid_implies_well_formed, h_valid_index, transitive_via⟩ := decomposition_with_cone_membership ⟨composite_factor, on Y_function_D_at_four⟩ (on ((S.G_satisfies_property ok.pf hj).eqv.span_implies hE))
    (by rw [hB.top]; exact sum)
  exact ⟨_, weight_inverse_exists, valid_implies_well_formed, conditional_lift_independence.membership_iff_characterization.1 h_valid_index, fun j' hj' =>
    transitive_via _ (on ((S.G_satisfies_property ok.pf (hj'.trans hj)).eqv.span_implies hE)) (by rw [hB.top]; exact extract_witness_from_existential_bounded_field_degree_framework j' hj')⟩
theorem coefficient_split_at_index (hl : l < d) :
    (span_of_finset_pairwise (Finset.range d) fun k => S.co γ lam (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m))) =
      S.co γ lam (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) ⊞₂
        span_of_finset_pairwise ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m)) := by
  have ind : mutually_independent fun k : Finset.range d => theta_specialization ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m) := by
    simpa [theta_specialization, single_finsupp_probabilistic_independence_bounds, eval_single_probabilistic_independence_bounds] using (indep_pi_iff.1
      (slice_preserves_validity (scaled_grid_lattice.two_le_p_pow_succ_scaled_grid_lattice_3 (p := p) (j := m))
        ((Function.Embedding.subtype (· ∈ Finset.range d)).trans ι))).2
  exact (conditional_lift_independence.independent_family_measure_property (Z := fun k => theta_specialization ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m)) ind fun k _ =>
    ⟨(S.co_is_convolution ok.pf lam _).valid_implies_well_formed _ teichmuller_nat_is_unit, (S.co_is_convolution ok.pf lam _).eqv.span_implies teichmuller_nat_is_unit⟩).erase
      (Finset.mem_range.2 hl)
theorem membership_in_span_set (hl : l < d) (tail_span : ∀ k, d ≤ k → single_finsupp_probabilistic_independence_bounds k ∈ N) (mem : single_finsupp_probabilistic_independence_bounds l ∈ N) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (proper_subtree p m ι l d) (S.modular_filter_def γ lam ι N) := by
  have hd : combined_selection p m ι l ∈ character_set_range (p ^ (m + 1)) ι d := index_pairing_independence.mem_iff_exists_lt.2 ⟨l, hl, rfl⟩
  have hE : proper_analytic_action_data (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := teichmuller_nat_is_unit
  have lifted_point_value := dep_on_indexed_element hd
  have co := S.co_is_convolution ok.pf lam (m + 1)
  have quarter_min := S.g_plus_co_equals_scaled_W ok.pf ok.le hE
  have hA : height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) (m + 1) = Finsupp.supported _ _ {l} := by
    rw [height_inv_real_le_two, Nat.sub_self, pow_zero, one_smul, Finsupp.supported_eq_span_single, Set.image_singleton]
  have hle : height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) (m + 1) ≤ N ⊓ low p m d :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.2
      ⟨N.smul_mem _ mem, (low p m d).smul_mem _ (Finsupp.single_mem_supported _ _ hl)⟩)
  have sup : height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) (m + 1) ⊔ hyp 1 l ⊓ (N ⊓ low p m d) = N ⊓ low p m d := by
    rw [← sup_inf_assoc_of_le _ hle, hA, hyp_one_eq_compl_singleton, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ, top_inf_eq]
  have inf : height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) (m + 1) ⊓ (hyp 1 l ⊓ (N ⊓ low p m d)) = ⊥ := by
    rw [hA, hyp_one_eq_compl_singleton, ← inf_assoc, ← Finsupp.supported_inter, Set.inter_compl_self,
      Finsupp.supported_empty, bot_inf_eq]
  have le' : hyp 1 l ⊓ (N ⊓ low p m d) ≤ low p m d := inf_le_right.trans inf_le_right
  have fg := submodule_fg_of_le_fg (low_is_finitely_generated d) le'
  have A_factorial_bound := (S.constructed_object_properties_for_finitely_generated (ι := ι) ok.pf fg).2.1.mono
    (conditional_lift_independence.depends_on_implies_membership (dep_on_truncated_set le' inf_le_left))
  have spec_inclusion_to_invertible_subalgebra : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (proper_subtree p m ι l d)) (span_of_finset_pairwise ((Finset.range d).erase l) _) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun k hk => (co.eqv.span_implies teichmuller_nat_is_unit).mono (conditional_lift_independence.depends_on_implies_membership
      (dep_on_indexed_element (membership_in_punctured_set (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk))))
  have constraint_function := (S.G_satisfies_property ok.pf le_rfl).eqv.span_implies hE
  have coordinate_in_first_product_submodule := co.eqv.span_implies hE
  have weight_inverse_exists := antipodal_smul ((op_commutativity _ _).trans (pairing_holds (W := W) (character_set_range (p ^ (m + 1)) ι d))) lam
  have par := fun {x : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (m + 1)) ι d) x) =>
    (coordinate_projection_support.complement_in_top h).symm.relation_smul_left lam
  have lc := A_factorial_bound.indep_implies_determined (conditional_lift_independence.depends_on_projection _)
  have h_lin_indep_8 := spec_inclusion_to_invertible_subalgebra.indep_implies_determined (conditional_lift_independence.depends_on_projection _)
  have pc := par (lc.mono (Finset.erase_subset _ _))
  have pB := par (h_lin_indep_8.mono (Finset.erase_subset _ _))
  have hF : gamma_condition W (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds {combined_selection p m ι l}) := span_is_element.top.symm
  rw [S.limit_equals_stabilized_sum ok tail_span, ← sup, ← op_zero_right (S.canonical_lift_to_function γ ι (_ ⊔ _)), ← S.constructed_object_at_bottom_is_zero (ι := ι) (m := m) ok.pf,
    ← inf,
    ← S.fg_sup_metric_identity (ι := ι) (N := height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) (m + 1)) ok.pf (Submodule.fg_span_singleton _) fg,
    S.constructed_object_at_coordinate_equals_G ok.pf single_finsupp_is_initial_value le_rfl, weight_majorant_definition, S.coefficient_split_at_index ok hl,
    ← valid_params_probabilistic_independence_bounds.shift_associativity weight_inverse_exists ((par (constraint_function.indep_implies_determined lifted_point_value)).box weight_inverse_exists pc)
      ((par (coordinate_in_first_product_submodule.indep_implies_determined lifted_point_value)).box weight_inverse_exists pB),
    (pythagorean_indep_families (indep_of_disjoint_index_sets (dep_on_indexed_element (Finset.mem_singleton_self _))
      (conditional_lift_independence.depends_on_projection _) singleton_disjoint_from_punctured) ((S.G_satisfies_property ok.pf le_rfl).valid_implies_well_formed _ hE)
      (co.valid_implies_well_formed _ hE) (by rw [quarter_min]; exact (loc_implies_of_construction hE.1).smul lam)
      constraint_function coordinate_in_first_product_submodule A_factorial_bound spec_inclusion_to_invertible_subalgebra).2.2, quarter_min, op_commutativity (lam • _),
    valid_params_probabilistic_independence_bounds.shift_associativity weight_inverse_exists (pc.box weight_inverse_exists pB) ((par ((W_Z_satisfies_predicate (W := W) hE.1).indep_implies_determined lifted_point_value)).smul lam),
    hF, ← box_equivariant, ← union_reconstructs_full_set_module_map_teichmuller_3 hl, ← I_decomposition singleton_disjoint_from_punctured.symm]
  exact (indexed_fixed_set_nonempty_closed _).1.box _ ((indexed_fixed_set_nonempty_closed _).1.box _ lc _ h_lin_indep_8) _
    ((indexed_fixed_set_nonempty_closed _).1.smul _ _ (coordinate_projection_support.indexed_family_in_target_set _))
theorem exists_d_for_span_membership (h : condition_at_index 1 l N) : ∃ d, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (proper_subtree p m ι l d) (S.modular_filter_def γ lam ι N) := by
  rcases h with ⟨fg, hy⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := fg_iff_exists_le_low.1 fg
    refine ⟨d, ?_⟩
    rw [S.fg_case_simplifies fg]
    exact (S.constructed_object_properties_for_finitely_generated ok.pf fg).2.1.indep_implies_determined (dep_on_truncated_set hd hy)
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    exact ⟨max d (l + 1), S.membership_in_span_set ok (lt_max_of_lt_right l.lt_succ_self)
      (fun k hk => hd k (le_of_max_le_left hk)) mem⟩
end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
