module

public import Proofs.conditional_lift_independence

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence

abbrev image_finset_under_embedding_independent_family_triangular_decomposition (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset pair_index_type_entropy_decomposition_determinant := s.image fun l => index_split q (ι l)

theorem injective_indexed_shift (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => index_split q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem disjoint_image_under_shift {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (image_finset_under_embedding_independent_family_triangular_decomposition q ι s) (image_finset_under_embedding_independent_family_triangular_decomposition q ι t) :=
  (Finset.disjoint_image (injective_indexed_shift q ι)).2 h

theorem depends_on_support_subset {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (submodule_x q ι a) (image_finset_under_embedding_independent_family_triangular_decomposition q ι s : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [crt_push_filter]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem box_x_y_mutual_relation {Γ : Type} {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => funext fun n => e n n.2

theorem top_of_construction_eq (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.identity_basis I).top W = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := rfl

theorem bottom_of_construction_eq (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.identity_basis I).tag_negate W = indexed_module_construction W I :=
  one_smul _ _

theorem membership_iff_characterization {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} : (partition_block.identity_basis I).is_pull_family y ↔ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y := by
  show renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I ((1 : equiv_relabeling_as_monodromy_matrix)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem renaming_fixes_closure_expressions {γ : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming γ.1 I) :
    γ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ∧ γ • indexed_module_construction W I = indexed_module_construction W I :=
  ⟨(partition_block.top_eq_g_smul ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (path_x.F Y)) h.renaming_fixes_support_sets.1),
    (partition_block.congr_block_move_decomposition_3 (B := ⟨γ, I⟩) (B' := partition_block.identity_basis I) h.renaming_fixes_support_sets.2).trans (one_smul _ _)⟩

theorem equiv_action_on_shifted_element {x : modular_function_space W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {a : finsupp_zmod_p_pow p j}
    (ha : uniform_random_variable (submodule_x _ ι a)) : density_x _ ι g • x (submodule_x _ ι a) = x (submodule_x _ ι (g.1 a)) := by
  rw [hx _ _ ha, renaming_hom_eval ι (prime_at_least_two p j)]

theorem support_condition_holds_for_shifted (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : uniform_random_variable (submodule_x _ ι (no_bad_pair_up_to_r g l)) :=
  (indep_pi_iff.1 (independent_implies_convolution_surjective_mod_p_pow ι (fun _ : Unit => no_bad_pair_up_to_r g l)
    (linearIndependent_unique_iff.2 (endo_coeff_nonzero g l)))).1 ()

theorem top_eq_shifted_closure (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) :
    (mk_pair_via_embedding ι g l).top W = kernel_quotient_path_construction W (submodule_x _ ι (no_bad_pair_up_to_r g l)) := by
  have hc := is_probabilistic_independence_bounds_3 (prime_at_least_two p j) (ι l)
  rw [partition_block.top_eq_g_smul]; show density_x _ ι g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds {index_split (p ^ (j + 1)) (ι l)}) = _
  rw [(top_of_construction_eq (W := W) _).symm.trans (partition_block.Is.top hc), W_equivariance _ (partition_block.Is.depends_on hc),
    ← eval_single_probabilistic_independence_bounds, renaming_hom_eval ι (prime_at_least_two p j)]

private theorem closure_of_image_decomposes {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (L.toFinset.image fun l => index_split q (ι l))) =
      (L.map fun l => kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds {index_split q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← W_const_eq_zero (W := W) ()]
    exact W_eq_of_mutual_equiv (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({index_split q (ι a)} : Finset pair_index_type_entropy_decomposition_determinant) (L.toFinset.image fun l => index_split q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (injective_indexed_shift q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, W_union_decomposition hd,
      closure_of_image_decomposes q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem closure_of_shifted_finset_product (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition q ι s)) = span_of_finset_pairwise s fun l => kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds {index_split q (ι l)}) := by
  have := closure_of_image_decomposes (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem group_action_on_shifted_closure (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (s : Finset ℕ) :
    density_x _ ι g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) ι s)) = span_of_finset_pairwise s fun l => kernel_quotient_path_construction W (submodule_x _ ι (no_bad_pair_up_to_r g l)) := by
  rw [closure_of_shifted_finset_product, smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun l _ => by rw [← top_eq_shifted_closure, partition_block.top_eq_g_smul]; rfl

theorem closure_of_range_decomposition (ι : ℕ ↪ ℕ) {g : transfer_structure_congruence p j} {d : ℕ} (hg : eventually_identity_linear_equiv_subgroup.tendsto_to_zero_transverse_tendsto g d) :
    kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) ι d)) =
      span_of_finset_pairwise (Finset.range d) fun l => kernel_quotient_path_construction W (submodule_x _ ι (no_bad_pair_up_to_r g l)) := by
  rw [← (renaming_fixes_closure_expressions (W := W) (renaming_hom_preserves_renaming ι (prime_at_least_two p j) hg)).1]
  exact group_action_on_shifted_closure ι g (Finset.range d)

theorem eval_finsupp_indicator_decomposition (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    V_sum W ι g β = span_of_finset_pairwise s fun l => kernel_quotient_path_construction W (submodule_x _ ι (no_bad_pair_up_to_r g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [V_sum, e]
  refine finset_sum_congr_modular_pair_constructions fun l hl => ?_
  rw [hβ, ite_eq_left hl, top_eq_shifted_closure]
  simp [tag_of]
  rw [Real.toNNReal_of_nonpos (by norm_num), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]

variable [W.IsDense]

theorem independent_family_membership {Γ : Type} [Fintype Γ] {E : product_finite_type → Γ} (hE : uniform_random_variable E) {x : W.M.F}
    (hx : is_nonpositive_on_special_set x ∧ stabilizer_of_coloring E x) : pair_integral_fixed E x (kernel_quotient_path_construction W E) := by
  obtain ⟨_, -, ind⟩ := exists_independent_rename Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_implies_exists_basis ind.symm
  have htop : partition_block.top W B = kernel_quotient_path_construction W E := partition_block.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (partition_block.apply_satisfies B).1, ?_, hx.2, htop ▸ W_Z_satisfies_predicate (partition_block.Is.depends_on hB)⟩
  simpa using (normed_add_smul_orthogonal_both (partition_block.top_relation B) ⟨(partition_block.apply_satisfies B).1, (partition_block.top_tree_pullback_submodule B).1.field_ext_property_implies⟩
    ⟨(partition_block.apply_satisfies B).2, (partition_block.top_tree_pullback_submodule B).2.field_ext_property_implies⟩ hx.1 (partition_block.predicate_implies_measure_equality (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : product_finite_type → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem zmod_reduction_preserves_property (hL : uniform_random_variable L) : uniform_random_variable (residual_map p j ∘ L) := by
  convert hL.comp (surjective_add_hom_is_measurable (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem pairwise_relation_under_independent_L (hL : uniform_random_variable L) : pair_integral_fixed L (def_height_bounds_and_constructions_3 G c L) (def_height_bounds_and_constructions_3 G c' L) := by
  have hf := grid_endpoint_in_set h hG (c := True) hL
  have hg := grid_endpoint_in_set h hG (c := False) hL
  have hb := (hG.gauss_sum_mixed_properties h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : pair_integral_fixed L (lift_one_plus G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold def_height_bounds_and_constructions_3; split_ifs
  exacts [pair_integral_fixed_diag hf.1 hf.2, hd, hd.symm, pair_integral_fixed_diag hg.1 hg.2]

theorem pairing_formula_two_elements (hL : uniform_random_variable L) :
    inner_product_form (def_height_bounds_and_constructions_3 G c L) (def_height_bounds_and_constructions_3 G c' L) = j * log_ratio_expr η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.gauss_sum_mixed_properties h hL).1
  unfold def_height_bounds_and_constructions_3; split_ifs <;> simp_all [norm_sq_eq_sq_norm, inner_symm_normed_cone_structure (G.up _ _), (hG.transform_G_norm_and_bilinear_form h hL).2,
    hG.sq_norm_eq_integral_sq h (zmod_reduction_preserves_property hL)] <;> ring

theorem pairing_formula_element_and_full (hL : uniform_random_variable L) :
    inner_product_form (def_height_bounds_and_constructions_3 G c L) (kernel_quotient_path_construction W L) = j * log_ratio_expr η + if c then Real.log p else 0 := by
  unfold def_height_bounds_and_constructions_3; split_ifs
  · rw [inner_symm_normed_cone_structure, (hG.transform_G_norm_and_bilinear_form h hL).1, add_comm]
  · rw [inner_symm_normed_cone_structure, (hG.G_up_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_indicator_shift {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem constructed_family_independence_and_support (g : transfer_structure_congruence p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (no_bad_pair_up_to_r g i).support ⊆ t) :
    is_nonpositive_on_special_set (span_of_finset_pairwise s fun i => def_height_bounds_and_constructions_3 G (c i) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) ∧
      stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)) (span_of_finset_pairwise s fun i => def_height_bounds_and_constructions_3 G (c i) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) := by
  have hm := fun i => grid_endpoint_in_set h hG (c := c i) (composed_map_independence g i)
  refine ⟨(product_map_conditional_expectation (independence_of_family_from_finset g s)
    fun i _ => pair_integral_fixed_diag (hm i).1 (hm i).2).1, ?_⟩
  exact (common_fixed_set_nonempty_closed _).1.span_of_finset_pairwise fun i hi =>
    (hm i).2.mono (box_x_y_mutual_relation (depends_on_support_subset even_embedding (ht i hi)))

end conditional_lift_independence

open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem equals_empty (G : modular_function_space W j) (d : ℕ) : mf_truncation G d = modify_mf_on_subset G 1 ∅ d :=
  finset_sum_congr_modular_pair_constructions fun l _ => by simp

private theorem pairing_formula_probabilistic_independence_bounds (g : transfer_structure_congruence p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    inner_product_form (modify_mf_on_subset G g s d) (modify_mf_on_subset G g s' d) = d * (j * log_ratio_expr η) + (s ∩ s').card * Real.log p := by
  rw [product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, (product_map_conditional_expectation (independence_of_family_from_finset g _)
      fun i _ => pairwise_relation_under_independent_L h hG (c := i ∈ s) (c' := i ∈ s') (composed_map_independence g i)).2.1,
    ← sum_indicator_shift (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_formula_two_elements h hG (composed_map_independence g i)]
  simp [Finset.mem_inter]

theorem conditional_lift_independence.equals_under_condition {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.tendsto_to_zero_transverse_tendsto g d) : mf_truncation G d = modify_mf_on_subset G g ∅ d := by
  rw [equals_empty, ← equals_probabilistic_independence_bounds_3 h hG (good_map_empty_set_bot (identity_preserves_degree d)), equals_probabilistic_independence_bounds_3 h hG (good_map_empty_set_bot hg)]

theorem bottom_equals : select_good_mf G ⊥ d = mf_truncation G d :=
  (equals_probabilistic_independence_bounds_3 h hG (good_map_empty_set_bot (identity_preserves_degree d))).trans (equals_empty G d).symm

theorem recursive_step_probabilistic_independence_bounds (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_3 p d) :
    select_good_mf G term_index_type (d + 1) = select_good_mf G term_index_type d ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d)) := by
  obtain ⟨g, s, hA⟩ := good_map_exists hB
  rw [equals_probabilistic_independence_bounds_3 h hG (hA.mono (Nat.le_succ d)), equals_probabilistic_independence_bounds_3 h hG hA, product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, Finset.range_add_one,
    (of_composition_independent_family_triangular_decomposition h hG g (insert d (Finset.range d)) (· ∈ s)).finprod_insert (by simp), op_commutativity]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [conditional_lift_false_eq_up G hd, show no_bad_pair_up_to_r g d = single_finsupp_probabilistic_independence_bounds d from hA.1.1 d le_rfl]

theorem independence_support_nonneg (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_3 p d) :
    is_nonpositive_on_special_set (select_good_mf G term_index_type d) ∧ stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) (select_good_mf G term_index_type d) ∧
      ∀ u, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (select_good_mf G term_index_type d) u := by
  obtain ⟨g, s, hA⟩ := good_map_exists hB
  rw [equals_probabilistic_independence_bounds_3 h hG hA, product_expansion_via_conditional_lift]
  obtain ⟨hN, h_intro_var_23⟩ := constructed_family_independence_and_support h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, h_intro_var_23, fun u hu => ?_⟩
  rw [inner_symm_normed_cone_structure]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (pairing_finset_sum u _ _)
  rw [inner_symm_normed_cone_structure]
  exact nonneg_pairing_probabilistic_independence_bounds_3 (satisfies_property_independent_family_triangular_decomposition h hG) (dyadic_indicator_sum_bound h hG id) (composed_map_independence g i) hu

theorem scalar_action (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_3 p d) {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.tendsto_to_zero_transverse_tendsto g d)
    (hB' : ∀ a, reduce_mod_p_probabilistic_independence_bounds_3 a ∈ term_index_type ↔ reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a) ∈ h_cartan_matrix) : density_x _ even_embedding g • select_good_mf G term_index_type d = select_good_mf G h_cartan_matrix d := by
  obtain ⟨g₀, s, hA⟩ := good_map_exists hB
  rw [equals_probabilistic_independence_bounds_3 h hG hA, equals_probabilistic_independence_bounds_3 h hG (hA.move hg hB'), product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun i _ => equiv_action_on_shifted_element (satisfies_property_independent_family_triangular_decomposition h hG).eqv even_embedding g (composed_map_independence g₀ i)

theorem pairing_and_lattice_formula (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_3 p d) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_3 p d) : inner_product_form (select_good_mf G term_index_type d) (select_good_mf G h_cartan_matrix d) =
    d * (j * log_ratio_expr η) + Module.finrank (ZMod p) (term_index_type ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) * Real.log p ∧
    select_good_mf G term_index_type d ⊞₂ select_good_mf G h_cartan_matrix d = select_good_mf G (term_index_type ⊔ h_cartan_matrix) d ⊞₂ select_good_mf G (term_index_type ⊓ h_cartan_matrix) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := good_map_two_submodules hB hB'
  rw [equals_probabilistic_independence_bounds_3 h hG h1, equals_probabilistic_independence_bounds_3 h hG h2, equals_probabilistic_independence_bounds_3 h hG h3, equals_probabilistic_independence_bounds_3 h hG h4, h4.good_map_finrank_eq_card]
  refine ⟨pairing_formula_probabilistic_independence_bounds h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (product_map_conditional_expectation (independence_of_family_from_finset g (.range d))
    fun i _ => pairwise_relation_under_independent_L h hG (c := i ∈ s) (c' := i ∈ s') (composed_map_independence g i)).2.2
  simp only [product_expansion_via_conditional_lift]
  rw [P, P]
  refine finset_sum_congr_modular_pair_constructions fun i _ => ?_
  unfold def_height_bounds_and_constructions_3
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, op_commutativity]

theorem conditional_lift_independence.pairing_of_up_equals_pairing_of_G (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_3 p d) :
    inner_product_form (select_good_mf G term_index_type d) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d))) = inner_product_form (select_good_mf G term_index_type d) (canonical_truncated_mf G d) := by
  obtain ⟨g, s, hA⟩ := good_map_exists hB
  rw [show canonical_truncated_mf G d = select_good_mf G (supported_submodule_probabilistic_independence_bounds_3 p d) d from rfl, equals_probabilistic_independence_bounds_3 h hG hA, equals_probabilistic_independence_bounds_3 h hG (full_range_ghost_cone hA.1),
    pairing_formula_probabilistic_independence_bounds h hG g hA.2.1, closure_of_range_decomposition even_embedding hA.1, product_expansion_via_conditional_lift,
    (product_map_conditional_expectation (independence_of_family_from_finset g _) fun i _ =>
      independent_family_membership (composed_map_independence g i) (grid_endpoint_in_set h hG (composed_map_independence g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← sum_indicator_shift hA.2.1]
  exact Finset.sum_congr rfl fun i _ => pairing_formula_element_and_full h hG (composed_map_independence g i)

theorem pairing_up_lift_eq_j_times_eta (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_3 p d) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0)
    (block_sign_matrix : a.support ⊆ Finset.range d) : inner_product_form (select_good_mf G term_index_type d) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * log_ratio_expr η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := good_map_represents_vector hB ha block_sign_matrix
  rw [equals_probabilistic_independence_bounds_3 h hG hA, product_expansion_via_conditional_lift, ← hga, ← conditional_lift_false_eq_up G (Finset.notMem_empty i),
    (product_map_single_coord_update (independence_of_family_from_finset g _)
      (fun k _ => grid_endpoint_in_set h hG (composed_map_independence g k)) (Finset.mem_range.2 hi)
      (pairwise_relation_under_independent_L h hG (composed_map_independence g i))).1,
    pairing_formula_two_elements h hG (composed_map_independence g i)]
  simp

theorem conditional_lift_independence.pairing_W_lift_eq_j_times_eta {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) (block_sign_matrix : a.support ⊆ Finset.range d) :
    inner_product_form (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d))) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * log_ratio_expr η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := good_map_represents_vector (term_index_type := ⊥) bot_le ha block_sign_matrix
  have hD := fun k => independent_family_membership (composed_map_independence g k) (grid_endpoint_in_set h hG (c := False) (composed_map_independence g k))
  have hU := hG.G_up_properties h j.le_succ
  rw [closure_of_range_decomposition even_embedding hA.1, ← hga,
    (product_map_single_coord_update (independence_of_family_from_finset g _)
      (fun k _ => ⟨(hD k).nonpos_on_special_5, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (independent_family_membership (composed_map_independence g i) ⟨hU.1.apply_satisfies _ (composed_map_independence g i), hU.1.eqv.span_implies (composed_map_independence g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (composed_map_independence g i)

theorem sup_complement_decomposition {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) (block_sign_matrix : a.support ⊆ Finset.range d) :
    lift_one_plus G (lift_to_zmod_p_pow a) ⊞₂ mf_truncation G d = select_good_mf G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_3 a}) d ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := good_map_represents_vector (term_index_type := ⊥) bot_le ha block_sign_matrix
  have hA1 := good_map_singleton_span hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (product_map_single_coord_update
    (x := fun k => def_height_bounds_and_constructions_3 G (k ∈ s) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g k))) (independence_of_family_from_finset g _)
    (fun k _ => grid_endpoint_in_set h hG (composed_map_independence g k)) (Finset.mem_range.2 hi)
    (pairwise_relation_under_independent_L h hG (c := i ∈ s) (c' := c) (composed_map_independence g i))).2
  rw [equals_probabilistic_independence_bounds_3 h hG hA1, equals_under_condition h hG hA.1, product_expansion_via_conditional_lift, product_expansion_via_conditional_lift, op_commutativity (lift_one_plus G _), ← hga,
    ← conditional_lift_true_eq_keep G (Finset.mem_singleton_self i), ← conditional_lift_false_eq_up G (Finset.notMem_empty i), P, P]
  refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
  unfold def_height_bounds_and_constructions_3
  by_cases hk : k = i
  · subst hk; simp [op_commutativity]
  · simp [hk]

end entropy_decomposition_determinant.probabilistic_independence_bounds
