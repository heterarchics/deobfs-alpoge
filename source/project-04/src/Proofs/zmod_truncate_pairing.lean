module
public import Proofs.weight_majorant_approximation
public import Proofs.cone_stabilized_degree
public import Proofs.truncation_filtration
public import Proofs.character_orthogonality_sets
public import Proofs.coordinate_projection_measurable

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

def digit_value (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijective_zmod_pairing {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (valuation_reduced_set p j x, digit_value p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (digit_value p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [valuation_reduced_set, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : cost_structure p m}

abbrev combined_selection (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : pair_index_type_entropy_decomposition_determinant := norm_map_2 (p ^ (m + 1)) (ι l)

def proper_subtree (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := (variable_set_upto_n (p ^ (m + 1)) ι d).erase (combined_selection p m ι l)

omit [Fact p.Prime] in
theorem singleton_disjoint_from_erased : Disjoint {combined_selection p m ι l} (proper_subtree p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem other_indices_in_erased_set {k : ℕ} (hk : k < d) (ne : k ≠ l) : combined_selection p m ι k ∈ proper_subtree p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (index_pairing_independence.injective_matrix_row_operations_rref.1 e)), index_pairing_independence.range_membership_iff_lt.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem union_reconstructs_full_set_module_map_teichmuller_2 (hl : l < d) : proper_subtree p m ι l d ∪ {combined_selection p m ι l} = variable_set_upto_n (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (index_pairing_independence.range_membership_iff_lt.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem depends_on_special_element {I : Finset pair_index_type_entropy_decomposition_determinant} (h : combined_selection p m ι l ∈ I) : DependsOn (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) (I : Set pair_index_type_entropy_decomposition_determinant) := by
  rw [teichmuller_rep_eval, single_finsupp_probabilistic_independence_bounds, eval_single_basis]
  exact index_pairing_independence.depends_on_of_index_in_set h

omit [Fact p.Prime] in
theorem hyp_one_l_evaluates_to_zero {a : localization_at_prime_derivation_existence_localization p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem depends_on_erased_set_bound (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (teichmuller_rep_on_submodule ι N) (proper_subtree p m ι l d : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => funext fun a => by
  simp only [teichmuller_rep_on_submodule, teichmuller_rep_eval, submodule_x]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (index_pairing_independence.depends_on_of_index_in_set (other_indices_in_erased_set ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (hyp_one_l_evaluates_to_zero (h' a.2))

theorem is_property_of_singleton : (partition_block.identity_basis {combined_selection p m ι l}).Is (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := by
  rw [teichmuller_rep_eval, single_finsupp_probabilistic_independence_bounds, eval_single_basis]
  exact specific_block_is_configuration (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem holds_for_l : is_initial_value (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) := unnamed_module_map_teichmuller 1 l

theorem zmod_nat_indep : uniform_random_variable (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) := single_eval_is_measurable holds_for_l

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : graded_system D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p γ lam)
namespace graded_system
include ok

theorem coefficient_existence {n j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) : ∃ y, is_nonpositive_on_special_set y ∧ stabilizer_of_fixed_point E y ∧
    S.G γ n j E ⊞₂ y = lam • kernel_quotient_path_construction W E ∧
    ∀ j' ≤ j, lam * inner_product_form (S.G γ n j' E) (kernel_quotient_path_construction W E) ≤ inner_product_form (S.G γ n j' E) (S.G γ n j E) + inner_product_form (S.G γ n j' E) y := by
  have bij := bijective_zmod_pairing (p := p) hj
  have two : uniform_random_variable (shifted_pair (valuation_reduced_set p j ∘ E) (digit_value p n j ∘ E)) := independent_family_measure.measurable_comp_equiv hE (.ofBijective _ bij)
  obtain ⟨u₁, sum_problem_instance_parameters, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 two
  have co := S.co_is_valid ok.pf lam j
  have h_finite_place_log : is_nonpositive_on_special_set (lam • kernel_quotient_path_construction W (digit_value p n j ∘ E)) := (loc_implies_of_map sum_problem_instance_parameters.1).smul lam
  have main_upper_bound_expression : stabilizer_of_fixed_point (digit_value p n j ∘ E) (lam • kernel_quotient_path_construction W (digit_value p n j ∘ E)) := (config_range_nonempty_closed _).1.smul lam _ (satisfies_probabilistic_independence_bounds_2 sum_problem_instance_parameters.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (valuation_reduced_set p j ∘ E) := fun j' h => by rw [← S.S_G_up_compatibility h hj]
  have Z_equiv := fun j' (h : j' ≤ j) => S.S_G_is ok.pf h
  refine ⟨S.co γ lam j (valuation_reduced_set p j ∘ E) ⊞₂ lam • kernel_quotient_path_construction W (digit_value p n j ∘ E),
    (norm_and_null_independent_shift ind (co.phi_satisfies_property _ u₁) (co.eqv.holds_operator_norm_indicator_properties u₁) main_upper_bound_expression).2 h_finite_place_log,
    (config_range_nonempty_closed E).1.box _ ((co.eqv.holds_operator_norm_indicator_properties u₁).mono (independent_family_measure.relation_composition_right E _)) _ (main_upper_bound_expression.mono (independent_family_measure.relation_composition_right E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, add2_comm, add2_comm (S.co _ _ _ _),
      ← (isometry_and_assoc_independent ind.symm h_finite_place_log main_upper_bound_expression (co.eqv.holds_operator_norm_indicator_properties u₁) ((Z_equiv j le_rfl).eqv.holds_operator_norm_indicator_properties u₁)).2, add2_comm (S.co _ _ _ _),
      S.g_top_plus_co_eq_scaled_W ok.pf ok.le u₁, ← smul_sup_x, add2_comm, ← (independent_gaussian_additivity ind).1]
    exact congrArg _ (invariant_under_mutual_refinement (independent_family_measure.relation_composition_right E fun x => (valuation_reduced_set p j x, digit_value p n j x))
      fun _ _ e => bij.1 e)
  · have lower := inner_add_le_right (S.G γ n j' E) (S.co γ lam j (valuation_reduced_set p j ∘ E)) (lam • kernel_quotient_path_construction W (digit_value p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [dist_symm_normed_cone_structure _ (kernel_quotient_path_construction W E), S.S_G_dense_approximation_value ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.distance_g_to_co_formula ok.pf ok.le h u₁, inner_prod_independent_families ind ((Z_equiv j' h).phi_satisfies_property _ u₁) ((Z_equiv j' h).eqv.holds_operator_norm_indicator_properties u₁) main_upper_bound_expression] at lower
    linarith

theorem exists_order_with_support_and_bound (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.G γ (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) o ∧ is_nonpositive_on_special_set o ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι l} o ∧
      ∀ j' ≤ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (S.G γ (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) o (S.G γ (m + 1) j' (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.coefficient_existence ok hj (zmod_nat_indep (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.S_G_is ok.pf (h.trans hj)).eqv.holds_operator_norm_indicator_properties (zmod_nat_indep (ι := ι) (l := l))).on is_property_of_singleton.ge
  obtain ⟨H_dominates_image, hN', h_valid_index, step_bound_transfer⟩ := free_complement_inequality ⟨hN, fix.on is_property_of_singleton.ge⟩ (on j le_rfl) (by rw [sum, is_property_of_singleton.top])
  refine ⟨_, H_dominates_image, hN', by simpa [partition_block.is_pull_family, partition_block.identity_basis] using h_valid_index, fun j' h => step_bound_transfer _ (on j' h) ?_⟩
  rw [is_property_of_singleton.top]
  exact prod j' h

theorem sum_decomposition_at_l (hl : l < d) :
    (box_finset_sum (Finset.range d) fun k => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m))) =
      S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) ⊞₂
        box_finset_sum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m)) := by
  have co := S.co_is_valid ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := exists_convex_set_containing_family (indep_pi_family_iff.1 (coordinate_eval_is_measurable (ι := ι) (1 : transfer_structure_congruence p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m))) fun k => ⟨co.phi_satisfies_property _ zmod_nat_indep, co.eqv.holds_operator_norm_indicator_properties zmod_nat_indep⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact finset_barycenter_insert flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem on_erased_set (hl : l < d) (tail_span : ∀ k, d ≤ k → single_finsupp_probabilistic_independence_bounds k ∈ N) (mem : single_finsupp_probabilistic_independence_bounds l ∈ N) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (proper_subtree p m ι l d) (S.shifted_embedding_minus γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := proper_subtree p m ι l d
  set E := teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)
  have h_kernel_6 : N₀.FG := fg_downward_closed (low_is_fg d) (inf_le_left.trans inf_le_right)
  have line : span_scaled_element (single_finsupp_probabilistic_independence_bounds l) (m + 1) ≤ N ⊓ low p m d := by
    rw [succ_eq_span_singleton_module_map_teichmuller_2, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (span_scaled_element (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) (m + 1)) (hyp 1 l) := succ_eq_span_singleton_module_map_teichmuller_2 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) ▸ span_compl_hyp 1 l
  have split : S.canonical_lift_to_function γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.canonical_lift_to_function γ ι N₀ := by
    rw [← S.lift_of_component ok.pf holds_for_l le_rfl, S.fg_sup_metric_identity ok.pf (component_is_fg _ _) h_kernel_6,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.lift_of_bottom_is_zero ok.pf, infop_zero_right, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.co_is_valid ok.pf lam (m + 1)
  have top := S.S_G_is ok.pf (le_refl (m + 1))
  have sum := S.g_top_plus_co_eq_scaled_W ok.pf ok.le (zmod_nat_indep (ι := ι) (l := l) (m := m))
  have stabilizer_fixed_point : stabilizer_of_fixed_point (main_implication_from_degree J) (S.canonical_lift_to_function γ ι N₀) := (S.lift_properties_for_fg_elements ok.pf h_kernel_6).2.1.mono
    (coordinate_projection_support.depends_on_implies_support_subset (depends_on_erased_set_bound (inf_le_left.trans inf_le_right) inf_le_right))
  set C := box_finset_sum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m))
  have fixes_extends_to_complex : stabilizer_of_fixed_point (main_implication_from_degree J) C := (config_range_nonempty_closed _).1.box_finset_sum fun k hk => (co.eqv.holds_operator_norm_indicator_properties zmod_nat_indep).mono
    (coordinate_projection_support.depends_on_implies_support_subset (depends_on_special_element
      (other_indices_in_erased_set (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have unit_generator_divisibility : DependsOn E ({combined_selection p m ι l} : Finset pair_index_type_entropy_decomposition_determinant) := depends_on_special_element (Finset.mem_singleton_self _)
  have ind : Indep E (main_implication_from_degree J) := indep_of_disjoint_supports_probabilistic_independence_bounds unit_generator_divisibility (independent_family_measure.reindex_depends_on J) singleton_disjoint_from_erased
  have o := ((measure_outer_measure_finset_relation (W := W) (variable_set_upto_n (p ^ (m + 1)) ι d)).smul lam).symm
  have orthogonal_complement_factorization : ∀ {y : W.M.F}, stabilizer_of_fixed_point E y → renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) y := fun h =>
    (h.atom_in_empty_support unit_generator_divisibility).mono (union_reconstructs_full_set_module_map_teichmuller_2 hl ▸ Finset.subset_union_right)
  have h_l_times_q_pow : ∀ {y : W.M.F}, stabilizer_of_fixed_point (main_implication_from_degree J) y → renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) y := fun h =>
    (h.atom_in_empty_support (independent_family_measure.reindex_depends_on J)).mono (Finset.erase_subset _ _)
  have eval_with_bound := fun {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) y) =>
    ((measure_outer_measure_finset_relation _).mirror_smul_pair h.step_bound_transfer lam).symm
  have cone := (indexed_set_nonempty_closed (X := W.M.F) (variable_set_upto_n (p ^ (m + 1)) ι d)).1
  have nilpotent_conjugation_fixed_vector := (config_range_nonempty_closed _).1.box _ stabilizer_fixed_point _ fixes_extends_to_complex
  have fixed_by_all_equiv_implies_in_field : stabilizer_of_fixed_point E (lam • kernel_quotient_path_construction W E) := (config_range_nonempty_closed _).1.smul lam _ (satisfies_probabilistic_independence_bounds_2 ⟨_, unit_generator_divisibility⟩)
  have drop : indexed_module_construction W J = kernel_quotient_path_construction W E ⊞₂ indexed_module_construction W (variable_set_upto_n (p ^ (m + 1)) ι d) := by
    rw [outer_measure_decomposition singleton_disjoint_from_erased.symm, union_reconstructs_full_set_module_map_teichmuller_2 hl, ← is_property_of_singleton.top]
    rfl
  rw [S.decomposition_2 ok tail_span, split, weight_majorant_definition, S.sum_decomposition_at_l ok hl,
    ← o.add_assoc_under_relation (eval_with_bound (cone.box _ (orthogonal_complement_factorization (top.eqv.holds_operator_norm_indicator_properties zmod_nat_indep)) _ (h_l_times_q_pow stabilizer_fixed_point)))
      (eval_with_bound (cone.box _ (orthogonal_complement_factorization (co.eqv.holds_operator_norm_indicator_properties zmod_nat_indep)) _ (h_l_times_q_pow fixes_extends_to_complex))),
    (pythagorean_independent_families ind (top.phi_satisfies_property _ zmod_nat_indep) (co.phi_satisfies_property _ zmod_nat_indep) (sum ▸ (loc_implies_of_map ⟨_, unit_generator_divisibility⟩).smul lam)
      (top.eqv.holds_operator_norm_indicator_properties zmod_nat_indep) (co.eqv.holds_operator_norm_indicator_properties zmod_nat_indep) stabilizer_fixed_point fixes_extends_to_complex).2.2, sum, add2_comm (lam • kernel_quotient_path_construction W E),
    o.add_assoc_under_relation (eval_with_bound (h_l_times_q_pow nilpotent_conjugation_fixed_vector)) (eval_with_bound (orthogonal_complement_factorization fixed_by_all_equiv_implies_in_field)), ← smul_sup_x, ← drop]
  exact (indexed_set_nonempty_closed J).1.box _ (nilpotent_conjugation_fixed_vector.atom_in_empty_support (independent_family_measure.reindex_depends_on J)) _
    ((indexed_set_nonempty_closed J).1.smul lam _ (coordinate_projection_support.finite_set_is_measurable J))

theorem exists_divisor_with_height_bound (h : condition_at_index 1 l N) : ∃ d, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (proper_subtree p m ι l d) (S.shifted_embedding_minus γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := fg_iff_bounded_support.1 fg
    exact ⟨d, S.fg_s_implies_s_eq fg ▸ (S.lift_properties_for_fg_elements ok.pf fg).2.1.atom_in_empty_support (depends_on_erased_set_bound hd le)⟩
  · obtain ⟨d, tail_span, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.on_erased_set ok hl tail_span mem⟩

end graded_system
end entropy_decomposition_determinant.module_map_teichmuller
