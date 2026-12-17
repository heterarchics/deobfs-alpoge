module

public import Proofs.conditional_lift_independence_2

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (Is valid_implies_well_formed top_tree_pullback_submodule top top_eq_g_smul)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.Is
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.Is (unit_avoidance_subset top)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.Is
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (exists_coloring_stabilizer_probabilistic_independence_bounds_3 integer_module_rank_bound lift_equiv is_probabilistic_independence_bounds_3 W_union_decomposition independent_implies_convolution_surjective_mod_p_pow)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (pair_integral_fixed pair_integral_fixed_diag is_rational_identity product_map_conditional_expectation product_map_single_coord_update)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence

abbrev image_finset_under_embedding_independent_family_triangular_decomposition (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset pair_index_type_entropy_decomposition_determinant := s.image fun l => trace_JAJA q (ι l)

theorem injective_indexed_shift (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => trace_JAJA q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem disjoint_image_under_shift {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (image_finset_under_embedding_independent_family_triangular_decomposition q ι s) (image_finset_under_embedding_independent_family_triangular_decomposition q ι t) :=
  (Finset.disjoint_image (injective_indexed_shift q ι)).2 h

theorem depends_on_support_subset {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (four_point_cayley_matrix q ι a) (image_finset_under_embedding_independent_family_triangular_decomposition q ι s : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [submodule_finite_support_basis]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem depends_on_implies_membership {Γ : Type} {Z : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => funext fun n => e n n.2

theorem top_of_construction_eq (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.image_finset_under_embedding_dense_module_evaluation I).top W = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) := rfl

theorem bottom_of_construction_eq (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.image_finset_under_embedding_dense_module_evaluation I).neg_2 W = indexed_module_construction W I :=
  one_smul _ _

theorem membership_iff_characterization {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} : (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_pull_family y ↔ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y := by
  show renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I ((1 : equiv_relabeling_as_monodromy_matrix)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem renaming_fixes_closure_expressions {γ : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming γ.1 I) :
    γ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) ∧ γ • indexed_module_construction W I = indexed_module_construction W I :=
  ⟨(partition_block.top_eq_g_smul ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (path_x.F Y)) h.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.1),
    (partition_block.congr_block_move_decomposition_3 (B := ⟨γ, I⟩) (B' := partition_block.image_finset_under_embedding_dense_module_evaluation I) h.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2).trans (one_smul _ _)⟩

theorem equiv_action_on_shifted_element {x : divisibility_structure W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {a : localization_at_prime_derivation_existence_localization p j}
    (ha : proper_analytic_action_data (four_point_cayley_matrix _ ι a)) : t_pow_r_eq _ ι g • x (four_point_cayley_matrix _ ι a) = x (four_point_cayley_matrix _ ι (g.1 a)) := by
  rw [hx _ _ ha, renaming_hom_eval ι (prime_at_least_two p j)]

theorem support_condition_holds_for_shifted (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : proper_analytic_action_data (four_point_cayley_matrix _ ι (apply_group_element_at_index g l)) :=
  (indep_pi_iff.1 (independent_implies_convolution_surjective_mod_p_pow ι (fun _ : Unit => apply_group_element_at_index g l)
    (linearIndependent_unique_iff.2 (endo_coeff_nonzero g l)))).1 ()

theorem top_eq_shifted_closure (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) :
    (mk_pair_via_embedding ι g l).top W = gamma_condition W (four_point_cayley_matrix _ ι (apply_group_element_at_index g l)) := by
  have hc := is_probabilistic_independence_bounds_3 (prime_at_least_two p j) (ι l)
  rw [partition_block.top_eq_g_smul]; show t_pow_r_eq _ ι g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds {trace_JAJA (p ^ (j + 1)) (ι l)}) = _
  rw [(top_of_construction_eq (W := W) _).symm.trans (partition_block.Is.top hc), W_equivariance _ (partition_block.Is.unit_avoidance_subset hc),
    ← eval_single_probabilistic_independence_bounds, renaming_hom_eval ι (prime_at_least_two p j)]

private theorem closure_of_image_decomposes {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → gamma_condition W (coordinate_projection_probabilistic_independence_bounds (L.toFinset.image fun l => trace_JAJA q (ι l))) =
      (L.map fun l => gamma_condition W (coordinate_projection_probabilistic_independence_bounds {trace_JAJA q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← W_const_eq_zero (W := W) ()]
    exact W_eq_of_mutual_equiv (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({trace_JAJA q (ι a)} : Finset pair_index_type_entropy_decomposition_determinant) (L.toFinset.image fun l => trace_JAJA q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (injective_indexed_shift q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, W_union_decomposition hd,
      closure_of_image_decomposes q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem closure_of_shifted_finset_product (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    gamma_condition W (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition q ι s)) = span_of_finset_pairwise s fun l => gamma_condition W (coordinate_projection_probabilistic_independence_bounds {trace_JAJA q (ι l)}) := by
  have := closure_of_image_decomposes (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem group_action_on_shifted_closure (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (s : Finset ℕ) :
    t_pow_r_eq _ ι g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) ι s)) = span_of_finset_pairwise s fun l => gamma_condition W (four_point_cayley_matrix _ ι (apply_group_element_at_index g l)) := by
  rw [closure_of_shifted_finset_product, smul_finite_sum]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun l _ => by rw [← top_eq_shifted_closure, partition_block.top_eq_g_smul]; rfl

theorem closure_of_range_decomposition (ι : ℕ ↪ ℕ) {g : transfer_structure_congruence p j} {d : ℕ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) ι d)) =
      span_of_finset_pairwise (Finset.range d) fun l => gamma_condition W (four_point_cayley_matrix _ ι (apply_group_element_at_index g l)) := by
  rw [← (renaming_fixes_closure_expressions (W := W) (renaming_hom_preserves_renaming ι (prime_at_least_two p j) hg)).1]
  exact group_action_on_shifted_closure ι g (Finset.range d)

theorem eval_finsupp_indicator_decomposition (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    mf_from_embedding_finsupp W ι g β = span_of_finset_pairwise s fun l => gamma_condition W (four_point_cayley_matrix _ ι (apply_group_element_at_index g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [mf_from_embedding_finsupp, e]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun l hl => ?_
  rw [hβ, ite_eq_left hl, top_eq_shifted_closure]
  simp [tag_of]
  rw [Real.toNNReal_of_nonpos (by norm_num), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]

variable [W.IsDense]

theorem independent_family_membership {Γ : Type} [Fintype Γ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) {x : W.M.F}
    (hx : is_nonpositive_on_special_set x ∧ stabilizer_of_coloring E x) : pair_integral_fixed E x (gamma_condition W E) := by
  obtain ⟨_, -, ind⟩ := integer_module_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.dep_surjective_index ind.symm
  have htop : partition_block.top W B = gamma_condition W E := partition_block.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (partition_block.valid_implies_well_formed B).1, ?_, hx.2, htop ▸ W_Z_satisfies_predicate (partition_block.Is.unit_avoidance_subset hB)⟩
  simpa using (normed_add_smul_orthogonal_both (partition_block.weight_inverse_exists B) ⟨(partition_block.valid_implies_well_formed B).1, (partition_block.top_tree_pullback_submodule B).1.field_ext_property_implies⟩
    ⟨(partition_block.valid_implies_well_formed B).2, (partition_block.top_tree_pullback_submodule B).2.field_ext_property_implies⟩ hx.1 (partition_block.predicate_implies_measure_equality (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : saturation_set → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem zmod_reduction_preserves_property (hL : proper_analytic_action_data L) : proper_analytic_action_data (truncated_composition_in_kernel p j ∘ L) := by
  convert hL.comp (surjective_add_hom_is_measurable (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem pairwise_relation_under_independent_L (hL : proper_analytic_action_data L) : pair_integral_fixed L (scaled_y0 G c L) (scaled_y0 G c' L) := by
  have hf := properties_conjunction h hG (c := True) hL
  have hg := properties_conjunction h hG (c := False) hL
  have hb := (hG.gauss_sum_mixed_properties h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : pair_integral_fixed L (lift_one_plus G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold scaled_y0; split_ifs
  exacts [pair_integral_fixed_diag hf.1 hf.2, hd, hd.symm, pair_integral_fixed_diag hg.1 hg.2]

theorem pairing_formula_two_elements (hL : proper_analytic_action_data L) :
    fin_sum_inclusion (scaled_y0 G c L) (scaled_y0 G c' L) = j * log_ratio_expr η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.gauss_sum_mixed_properties h hL).1
  unfold scaled_y0; split_ifs <;> simp_all [norm_sq_eq_sq_norm, hermitian_trace_form_symmetric (G.up _ _), (hG.transform_G_norm_and_bilinear_form h hL).2,
    hG.norm_sq_of_G_eq_j_times_v h (zmod_reduction_preserves_property hL)] <;> ring

theorem pairing_formula_element_and_full (hL : proper_analytic_action_data L) :
    fin_sum_inclusion (scaled_y0 G c L) (gamma_condition W L) = j * log_ratio_expr η + if c then Real.log p else 0 := by
  unfold scaled_y0; split_ifs
  · rw [hermitian_trace_form_symmetric, (hG.transform_G_norm_and_bilinear_form h hL).1, add_comm]
  · rw [hermitian_trace_form_symmetric, (hG.G_up_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_indicator_shift {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem constructed_family_independence_and_support (g : transfer_structure_congruence p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (apply_group_element_at_index g i).support ⊆ t) :
    is_nonpositive_on_special_set (span_of_finset_pairwise s fun i => scaled_y0 G (c i) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) ∧
      stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)) (span_of_finset_pairwise s fun i => scaled_y0 G (c i) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) := by
  have hm := fun i => properties_conjunction h hG (c := c i) (composed_map_independence g i)
  refine ⟨(product_map_conditional_expectation (independence_of_family_from_finset g s)
    fun i _ => pair_integral_fixed_diag (hm i).1 (hm i).2).1, ?_⟩
  exact (common_fixed_set_nonempty_closed _).1.span_of_finset_pairwise fun i hi =>
    (hm i).2.mono (depends_on_implies_membership (depends_on_support_subset even_embedding (ht i hi)))

end conditional_lift_independence

open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem equals_empty (G : divisibility_structure W j) (d : ℕ) : mf_truncation G d = modify_mf_on_subset G 1 ∅ d :=
  finite_sum_congruence_scaled_grid_lattice_3 fun l _ => by simp

private theorem pairing_formula_probabilistic_independence_bounds (g : transfer_structure_congruence p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    fin_sum_inclusion (modify_mf_on_subset G g s d) (modify_mf_on_subset G g s' d) = d * (j * log_ratio_expr η) + (s ∩ s').card * Real.log p := by
  rw [product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, (product_map_conditional_expectation (independence_of_family_from_finset g _)
      fun i _ => pairwise_relation_under_independent_L h hG (c := i ∈ s) (c' := i ∈ s') (composed_map_independence g i)).2.1,
    ← sum_indicator_shift (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_formula_two_elements h hG (composed_map_independence g i)]
  simp [Finset.mem_inter]

theorem conditional_lift_independence.equals_under_condition {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : mf_truncation G d = modify_mf_on_subset G g ∅ d := by
  rw [equals_empty, ← equals_probabilistic_independence_bounds_3 h hG (good_map_empty_set_bot (is_rational_identity d)), equals_probabilistic_independence_bounds_3 h hG (good_map_empty_set_bot hg)]

theorem bottom_equals : select_good_mf G ⊥ d = mf_truncation G d :=
  (equals_probabilistic_independence_bounds_3 h hG (good_map_empty_set_bot (is_rational_identity d))).trans (equals_empty G d).symm

theorem recursive_step_probabilistic_independence_bounds (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    select_good_mf G cartan_matrix_condition (d + 1) = select_good_mf G cartan_matrix_condition d ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d)) := by
  obtain ⟨g, s, hA⟩ := good_map_exists hB
  rw [equals_probabilistic_independence_bounds_3 h hG (hA.mono (Nat.le_succ d)), equals_probabilistic_independence_bounds_3 h hG hA, product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, Finset.range_add_one,
    (of_composition_independent_family_triangular_decomposition h hG g (insert d (Finset.range d)) (· ∈ s)).finprod_insert (by simp), op_commutativity]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [conditional_lift_false_eq_up G hd, show apply_group_element_at_index g d = single_finsupp_probabilistic_independence_bounds d from hA.1.1 d le_rfl]

theorem independence_support_nonneg (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    is_nonpositive_on_special_set (select_good_mf G cartan_matrix_condition d) ∧ stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) (select_good_mf G cartan_matrix_condition d) ∧
      ∀ u, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) u := by
  obtain ⟨g, s, hA⟩ := good_map_exists hB
  rw [equals_probabilistic_independence_bounds_3 h hG hA, product_expansion_via_conditional_lift]
  obtain ⟨hN, h_intro_var_49⟩ := constructed_family_independence_and_support h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, h_intro_var_49, fun u hu => ?_⟩
  rw [hermitian_trace_form_symmetric]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (pairing_finset_sum u _ _)
  rw [hermitian_trace_form_symmetric]
  exact nonneg_pairing_probabilistic_independence_bounds_3 (satisfies_property_independent_family_triangular_decomposition h hG) (monotone_in_c_independent_family_triangular_decomposition_3 h hG id) (composed_map_independence g i) hu

theorem scalar_action (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d)
    (hB' : ∀ a, reduce_mod_p_probabilistic_independence_bounds_3 a ∈ cartan_matrix_condition ↔ reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a) ∈ h_cartan_matrix) : t_pow_r_eq _ even_embedding g • select_good_mf G cartan_matrix_condition d = select_good_mf G h_cartan_matrix d := by
  obtain ⟨g₀, s, hA⟩ := good_map_exists hB
  rw [equals_probabilistic_independence_bounds_3 h hG hA, equals_probabilistic_independence_bounds_3 h hG (hA.move hg hB'), product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, smul_finite_sum]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun i _ => equiv_action_on_shifted_element (satisfies_property_independent_family_triangular_decomposition h hG).eqv even_embedding g (composed_map_independence g₀ i)

theorem pairing_and_lattice_formula (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d) : fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (select_good_mf G h_cartan_matrix d) =
    d * (j * log_ratio_expr η) + Module.finrank (ZMod p) (cartan_matrix_condition ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) * Real.log p ∧
    select_good_mf G cartan_matrix_condition d ⊞₂ select_good_mf G h_cartan_matrix d = select_good_mf G (cartan_matrix_condition ⊔ h_cartan_matrix) d ⊞₂ select_good_mf G (cartan_matrix_condition ⊓ h_cartan_matrix) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := good_map_two_submodules hB hB'
  rw [equals_probabilistic_independence_bounds_3 h hG h1, equals_probabilistic_independence_bounds_3 h hG h2, equals_probabilistic_independence_bounds_3 h hG h3, equals_probabilistic_independence_bounds_3 h hG h4, h4.good_map_finrank_eq_card]
  refine ⟨pairing_formula_probabilistic_independence_bounds h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (product_map_conditional_expectation (independence_of_family_from_finset g (.range d))
    fun i _ => pairwise_relation_under_independent_L h hG (c := i ∈ s) (c' := i ∈ s') (composed_map_independence g i)).2.2
  simp only [product_expansion_via_conditional_lift]
  rw [P, P]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun i _ => ?_
  unfold scaled_y0
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, op_commutativity]

theorem conditional_lift_independence.pairing_of_up_equals_pairing_of_G (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d))) = fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (canonical_truncated_mf G d) := by
  obtain ⟨g, s, hA⟩ := good_map_exists hB
  rw [show canonical_truncated_mf G d = select_good_mf G (local_data_structure_p_adic_valuation_galois_2 p d) d from rfl, equals_probabilistic_independence_bounds_3 h hG hA, equals_probabilistic_independence_bounds_3 h hG (full_range_ghost_cone hA.1),
    pairing_formula_probabilistic_independence_bounds h hG g hA.2.1, closure_of_range_decomposition even_embedding hA.1, product_expansion_via_conditional_lift,
    (product_map_conditional_expectation (independence_of_family_from_finset g _) fun i _ =>
      independent_family_membership (composed_map_independence g i) (properties_conjunction h hG (composed_map_independence g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← sum_indicator_shift hA.2.1]
  exact Finset.sum_congr rfl fun i _ => pairing_formula_element_and_full h hG (composed_map_independence g i)

theorem pairing_up_lift_eq_j_times_eta (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0)
    (block_sign_matrix : a.support ⊆ Finset.range d) : fin_sum_inclusion (select_good_mf G cartan_matrix_condition d) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * log_ratio_expr η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := good_map_represents_vector hB ha block_sign_matrix
  rw [equals_probabilistic_independence_bounds_3 h hG hA, product_expansion_via_conditional_lift, ← hga, ← conditional_lift_false_eq_up G (Finset.notMem_empty i),
    (product_map_single_coord_update (independence_of_family_from_finset g _)
      (fun k _ => properties_conjunction h hG (composed_map_independence g k)) (Finset.mem_range.2 hi)
      (pairwise_relation_under_independent_L h hG (composed_map_independence g i))).1,
    pairing_formula_two_elements h hG (composed_map_independence g i)]
  simp

theorem conditional_lift_independence.pairing_W_lift_eq_j_times_eta {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) (block_sign_matrix : a.support ⊆ Finset.range d) :
    fin_sum_inclusion (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d))) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * log_ratio_expr η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := good_map_represents_vector (cartan_matrix_condition := ⊥) bot_le ha block_sign_matrix
  have hD := fun k => independent_family_membership (composed_map_independence g k) (properties_conjunction h hG (c := False) (composed_map_independence g k))
  have hU := hG.G_up_properties h j.le_succ
  rw [closure_of_range_decomposition even_embedding hA.1, ← hga,
    (product_map_single_coord_update (independence_of_family_from_finset g _)
      (fun k _ => ⟨(hD k).nonpos_on_special, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (independent_family_membership (composed_map_independence g i) ⟨hU.1.valid_implies_well_formed _ (composed_map_independence g i), hU.1.eqv.span_implies (composed_map_independence g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (composed_map_independence g i)

theorem sup_complement_decomposition {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) (block_sign_matrix : a.support ⊆ Finset.range d) :
    lift_one_plus G (lift_to_zmod_p_pow a) ⊞₂ mf_truncation G d = select_good_mf G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_3 a}) d ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := good_map_represents_vector (cartan_matrix_condition := ⊥) bot_le ha block_sign_matrix
  have hA1 := good_map_singleton_span hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (product_map_single_coord_update
    (x := fun k => scaled_y0 G (k ∈ s) (lift_to_zmod_p_pow (apply_group_element_at_index g k))) (independence_of_family_from_finset g _)
    (fun k _ => properties_conjunction h hG (composed_map_independence g k)) (Finset.mem_range.2 hi)
    (pairwise_relation_under_independent_L h hG (c := i ∈ s) (c' := c) (composed_map_independence g i))).2
  rw [equals_probabilistic_independence_bounds_3 h hG hA1, equals_under_condition h hG hA.1, product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, op_commutativity (lift_one_plus G _), ← hga,
    ← conditional_lift_true_eq_keep G (Finset.mem_singleton_self i), ← conditional_lift_false_eq_up G (Finset.notMem_empty i), P, P]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun k _ => ?_
  unfold scaled_y0
  by_cases hk : k = i
  · subst hk; simp [op_commutativity]
  · simp [hk]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
