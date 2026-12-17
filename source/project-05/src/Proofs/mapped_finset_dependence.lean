module

public import Proofs.ghost_map_conditional_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence
abbrev mapped_finset_image (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset pair_index_type_entropy_decomposition_determinant := s.image fun l => index_shift_fn q (ι l)
theorem composed_map_injective (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => index_shift_fn q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem disjointness_preserved_under_image {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (mapped_finset_image q ι s) (mapped_finset_image q ι t) :=
  (Finset.disjoint_image (composed_map_injective q ι)).2 h
theorem depends_on_mapped_support {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (submodule_x q ι a) (mapped_finset_image q ι s : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [mv_polynomial_var_image, mv_polynomial_var_image, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem depends_on_subset {Γ : Type} {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem reindex_depends_on (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => funext fun n => e n n.2
theorem top_eq_of_construction (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.identity_basis I).top W = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := rfl
theorem eq_independent_family_triangular_decomposition (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.identity_basis I).tag_negate W = indexed_module_construction W I := one_smul _ _
theorem membership_iff_independent_family_triangular_decomposition {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} : (partition_block.identity_basis I).is_pull_family y ↔ renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y := by
  rw [partition_block.is_pull_family, partition_block.identity_basis, inv_one, one_smul]
theorem renaming_fixes_and {γ : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming γ.1 I) :
    γ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ∧ γ • indexed_module_construction W I = indexed_module_construction W I := by
  refine ⟨?_, (partition_block.depends_on_block_move_decomposition (B := ⟨γ, I⟩) (B' := .identity_basis I) h.perm_moves_index_set.2).trans (eq_independent_family_triangular_decomposition I)⟩
  rw [← partition_block.top_eq_smul ⟨γ, I⟩, partition_block.top, partition_block.block_to_move, h.perm_moves_index_set.1]
  rfl

theorem equiv_action_compatibility_independent_family_triangular_decomposition {x : modular_function_space W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {a : finsupp_zmod_p_pow p j} (ha : uniform_random_variable (submodule_x _ ι a)) :
    density_x _ ι g • x (submodule_x _ ι a) = x (submodule_x _ ι (g.1 a)) := by rw [hx _ _ ha, renaming_hom_commutes_with_eval ι (prime_at_least_two p j)]
theorem satisfies_eqv (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : uniform_random_variable (submodule_x _ ι (step_update g l)) := by
  rw [← renaming_hom_commutes_with_eval ι (prime_at_least_two p j), eval_single_basis]
  exact ((indep_pi_family_iff.1 (well_behaved_via_embedding (prime_at_least_two p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).loc_rename _
theorem top_of_eq (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : (mk_pair_via_embedding ι g l).top W = kernel_quotient_path_construction W (submodule_x _ ι (step_update g l)) := by
  rw [← equiv_action_compatibility_independent_family_triangular_decomposition gaussian_measure_finite_type_equivalence ι g (a := single_finsupp_probabilistic_independence_bounds l) (satisfies_eqv ι 1 l), eval_single_basis, ← (specific_block_is_configuration (prime_at_least_two p j) (ι l)).top,
    ← (partition_block.move_top_smul _ _).1, partition_block.move, partition_block.identity_basis, mul_one, mk_pair_via_embedding]
theorem of_decomposition_independent_family_triangular_decomposition (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (mapped_finset_image q ι s)) = box_finset_sum s fun l => kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds {index_shift_fn q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (mapped_finset_image q ι t.toFinset)) = (t.map fun l => kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds {index_shift_fn q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (invariant_under_mutual_refinement (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (gaussian_measure_constant_zero ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, mapped_finset_image, Finset.image_union, measure_additive_disjoint (disjointness_preserved_under_image (by simpa using ha)),
        ih ht, mapped_finset_image, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem group_action_independent_family_triangular_decomposition (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (s : Finset ℕ) :
    density_x _ ι g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (mapped_finset_image (p ^ (j + 1)) ι s)) = box_finset_sum s fun l => kernel_quotient_path_construction W (submodule_x _ ι (step_update g l)) := by
  rw [of_decomposition_independent_family_triangular_decomposition, smul_finsum_x]
  exact finsum_congr_probabilistic_independence_bounds fun l _ => ((mk_pair_via_embedding ι g l).top_eq_smul.symm).trans (top_of_eq ι g l)
theorem of_range_decomposition (ι : ℕ ↪ ℕ) {g : transfer_structure_congruence p j} {d : ℕ} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) :
    kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) ι d)) = box_finset_sum (Finset.range d) fun l => kernel_quotient_path_construction W (submodule_x _ ι (step_update g l)) := by
  rw [← group_action_independent_family_triangular_decomposition, ← (renaming_fixes_and (renaming_hom_respects_renaming ι (prime_at_least_two p j) hg)).1]
  rfl
theorem indicator_decomposition_independent_family_triangular_decomposition (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    V_sum W ι g β = box_finset_sum s fun l => kernel_quotient_path_construction W (submodule_x _ ι (step_update g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [V_sum, supp]
  exact finsum_congr_probabilistic_independence_bounds fun l hl => by simp [tag_of, hβ, hl, top_of_eq, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem of_eqv_and_membership {Γ : Type} [Fintype Γ] {E : product_finite_type → Γ} (hE : uniform_random_variable E) {x : W.M.F} (hx : is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point E x) :
    conjugate_pair E x (kernel_quotient_path_construction W E) := by
  obtain ⟨E', -, ind⟩ := exists_independent_surjective Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  refine ⟨hx.1, loc_implies_of_map hE.1, ?_, hx.2, satisfies_probabilistic_independence_bounds_2 hE.1⟩
  simpa [hB.top] using (orthogonal_complement_add_preserves_norm B.H_dominates_image ⟨B.phi_satisfies_property.1, B.top_and.1.fixes_implies_periodic⟩ ⟨B.phi_satisfies_property.2, B.top_and.2.fixes_implies_periodic⟩ hx.1
    (partition_block.implies_top_relation (hx.2.on hB.ge)) 1).1

variable {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : product_finite_type → ZMod (p ^ (j + 1))}
include h hG
theorem of_pair (hL : uniform_random_variable L) : conjugate_pair L (scaled_base_point G c L) (scaled_base_point G c' L) := by
  have weighted_sum_over_extensions : is_nonpositive_on_special_set (lift_one_plus G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.lifted_G_and_up_inner_products h hL).2.2 1 1
  refine ⟨(satisfies_and h hG hL).1, (satisfies_and h hG hL).1, ?_, (satisfies_and h hG hL).2, (satisfies_and h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show scaled_base_point G c' L = scaled_base_point G c L from if_congr e.symm rfl rfl]
    exact (conjugate_pair_refl (satisfies_and h hG hL).1 (satisfies_and h hG hL).2).box
  · by_cases hc : c
    · rwa [conditional_lift_true_case G hc, conditional_lift_false_case G (by tauto)]
    · rwa [conditional_lift_false_case G hc, conditional_lift_true_case G (by tauto), add2_comm]
theorem cross_vanishes (hL : uniform_random_variable L) : inner_product_form (scaled_base_point G c L) (scaled_base_point G c' L) = j * eval_option_pl_u η + if c ∧ c' then Real.log p else 0 := by
  have weighted_sum_over_extensions := (hG.lifted_G_and_up_inner_products h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [scaled_base_point, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [dist_self_eq_norm_sq, (hG.lifted_G_inner_product_and_norm h hL).2, add_comm]
  · rw [weighted_sum_over_extensions, add_zero]
  · rw [dist_symm_normed_cone_structure, weighted_sum_over_extensions, add_zero]
  · rw [dist_self_eq_norm_sq, hG.rep_norm_squared h (hL.comp (lift_map_is_injective j.le_succ)), add_zero]
theorem of_and_formula (hL : uniform_random_variable L) : inner_product_form (scaled_base_point G c L) (kernel_quotient_path_construction W L) = j * eval_option_pl_u η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [scaled_base_point, hc, ite_true, ite_false]
  · rw [dist_symm_normed_cone_structure, (hG.lifted_G_inner_product_and_norm h hL).1, add_comm]
  · rw [dist_symm_normed_cone_structure, (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_range_add_if_mem_finset {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem support_subset_implies_conjunction (g : transfer_structure_congruence p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (step_update g i).support ⊆ t) : is_nonpositive_on_special_set (box_finset_sum s fun i => scaled_base_point G (c i) (lift_to_zmod_p_pow (step_update g i))) ∧
      stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds (mapped_finset_image (p ^ (j + 1)) even_embedding t)) (box_finset_sum s fun i => scaled_base_point G (c i) (lift_to_zmod_p_pow (step_update g i))) :=
  ⟨(pi_conjugate_pair_sum_properties (Z := fun i => lift_to_zmod_p_pow (step_update g i)) (finite_product_ghost_components g s) fun i _ => of_pair (c' := True) h hG (ghost_component_is_unit_or_zero g i)).1,
    (config_range_nonempty_closed _).1.box_finset_sum fun i hi =>
      (satisfies_and h hG (ghost_component_is_unit_or_zero g i)).2.mono (depends_on_subset (depends_on_mapped_support even_embedding (ht i hi)))⟩
end conditional_lift_independence
open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ}
include h hG
theorem conditional_lift_independence.eq_empty_x {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) : mf_truncation G d = selective_lift G g ∅ d :=
  dependent_on_submodule_only h hG (empty_generates_bot hg) (empty_generates_bot (identity_is_triangular d))
theorem bot_eq_x : choose_good_lift G ⊥ d = mf_truncation G d := (equals_probabilistic_independence_bounds_2 h hG (empty_generates_bot (identity_is_triangular d))).trans rfl
theorem succ_decomposition_probabilistic_independence_bounds (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) : choose_good_lift G term_index_type (d + 1) = choose_good_lift G term_index_type d ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d)) := by
  obtain ⟨g, s, ha⟩ := exists_generator_2 (j := j) hB
  rw [equals_probabilistic_independence_bounds_2 h hG ha, equals_probabilistic_independence_bounds_2 h hG (ha.mono d.le_succ), ghost_map_product_decomposition, Finset.range_add_one,
    (of_g_and_s h hG g _ _).good_set_insert Finset.notMem_range_self, add2_comm,
    conditional_lift_false_case G fun hd => Finset.notMem_range_self (ha.2.1 hd), step_update, ha.1.1 d le_rfl, ghost_map_product_decomposition]
theorem properties_triple (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) :
    is_nonpositive_on_special_set (choose_good_lift G term_index_type d) ∧ stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) (choose_good_lift G term_index_type d) ∧ ∀ u, exists_coloring_stabilizer_probabilistic_independence_bounds_2 u → 0 ≤ inner_product_form (choose_good_lift G term_index_type d) u := by
  obtain ⟨g, s, ha⟩ := exists_generator_2 (j := j) hB
  have basic := support_subset_implies_conjunction h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [equals_probabilistic_independence_bounds_2 h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [dist_symm_normed_cone_structure]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (pair_finsum_distrib u _ _)
  rw [dist_symm_normed_cone_structure]
  exact nonneg_pairing_probabilistic_independence_bounds_2 (is_independent_family_triangular_decomposition (c := i ∈ s) h hG) (monotone_in_c_independent_family_triangular_decomposition_2 h hG id) (ghost_component_is_unit_or_zero g i) hu
theorem smul_eq_probabilistic_independence_bounds (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) (hB' : ∀ a, reduce_mod_p_probabilistic_independence_bounds_2 a ∈ term_index_type ↔ reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a) ∈ h_cartan_matrix) :
    density_x _ even_embedding g • choose_good_lift G term_index_type d = choose_good_lift G h_cartan_matrix d := by
  obtain ⟨k, s, ha⟩ := exists_generator_2 (j := j) hB
  rw [equals_probabilistic_independence_bounds_2 h hG ha, equals_probabilistic_independence_bounds_2 h hG (ha.move hg hB'), ghost_map_product_decomposition, smul_finsum_x]
  exact finsum_congr_probabilistic_independence_bounds fun i _ => equiv_action_compatibility_independent_family_triangular_decomposition (is_independent_family_triangular_decomposition h hG).eqv even_embedding g (ghost_component_is_unit_or_zero k i)
theorem pair_formula_and_meet_join (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d) : inner_product_form (choose_good_lift G term_index_type d) (choose_good_lift G h_cartan_matrix d) =
    d * (j * eval_option_pl_u η) + Module.finrank (ZMod p) (term_index_type ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) * Real.log p ∧
    choose_good_lift G term_index_type d ⊞₂ choose_good_lift G h_cartan_matrix d = choose_good_lift G (term_index_type ⊔ h_cartan_matrix) d ⊞₂ choose_good_lift G (term_index_type ⊓ h_cartan_matrix) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := exists_common_generator (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => pi_conjugate_pair_sum_properties (Z := fun i => lift_to_zmod_p_pow (step_update g i)) (finite_product_ghost_components g (Finset.range d))
    fun i _ => of_pair (c := i ∈ t) (c' := i ∈ t') h hG (ghost_component_is_unit_or_zero g i)
  rw [equals_probabilistic_independence_bounds_2 h hG a, equals_probabilistic_independence_bounds_2 h hG a', equals_probabilistic_independence_bounds_2 h hG sup, equals_probabilistic_independence_bounds_2 h hG inf, ghost_map_product_decomposition, ghost_map_product_decomposition, ghost_map_product_decomposition, ghost_map_product_decomposition, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrank_eq_card_linear_solvability_generating_sets, ← sum_range_add_if_mem_finset inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, finsum_congr_probabilistic_independence_bounds fun i _ => ?_⟩
  · simp only [cross_vanishes h hG (ghost_component_is_unit_or_zero g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [scaled_base_point, hi, hi', add2_comm]
theorem conditional_lift_independence.eq_probabilistic_independence_bounds (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) : inner_product_form (choose_good_lift G term_index_type d) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding d))) =
    inner_product_form (choose_good_lift G term_index_type d) (canonical_lift G d) := by
  rw [canonical_lift, (pair_formula_and_meet_join h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := exists_generator_2 (j := j) hB
  rw [equals_probabilistic_independence_bounds_2 h hG a, of_range_decomposition even_embedding a.1, ghost_map_product_decomposition, a.finrank_eq_card_linear_solvability_generating_sets, ← sum_range_add_if_mem_finset a.2.1,
    (pi_conjugate_pair_sum_properties (Z := fun i => lift_to_zmod_p_pow (step_update g i)) (finite_product_ghost_components g (Finset.range d))
      fun i _ => of_eqv_and_membership (ghost_component_is_unit_or_zero g i) (satisfies_and h hG (ghost_component_is_unit_or_zero g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => of_and_formula h hG (ghost_component_is_unit_or_zero g i)
theorem single_vector_formula (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) (block_sign_matrix : a.support ⊆ Finset.range d) :
    inner_product_form (choose_good_lift G term_index_type d) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * eval_option_pl_u η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_generator_with_vector hB ha block_sign_matrix
  rw [equals_probabilistic_independence_bounds_2 h hG ad, ghost_map_product_decomposition, ← conditional_lift_false_case G not_false, (pi_conjugate_pair_update_bilinear (Z := fun i => lift_to_zmod_p_pow (step_update g i)) (finite_product_ghost_components g _)
    (fun i _ => satisfies_and h hG (ghost_component_is_unit_or_zero g i)) (Finset.mem_range.2 hi) (of_pair h hG (ghost_component_is_unit_or_zero g i))).1,
    cross_vanishes h hG (ghost_component_is_unit_or_zero g i)]
  simp
theorem conditional_lift_independence.single_vector {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) (block_sign_matrix : a.support ⊆ Finset.range d) :
    inner_product_form (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding d))) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * eval_option_pl_u η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_generator_with_vector (term_index_type := ⊥) bot_le ha block_sign_matrix
  have u := ghost_component_is_unit_or_zero g
  rw [of_range_decomposition even_embedding ad.1, ← conditional_lift_false_case G not_false, (pi_conjugate_pair_update_bilinear (Z := fun i => lift_to_zmod_p_pow (step_update g i)) (finite_product_ghost_components g _)
    (fun i _ => ⟨loc_implies_of_map (u i).1, satisfies_probabilistic_independence_bounds_2 (u i).1⟩) (Finset.mem_range.2 hi) (of_eqv_and_membership (u i) (satisfies_and h hG (u i))).symm).1,
    dist_symm_normed_cone_structure, of_and_formula h hG (u i)]
  simp
theorem meet_join_span_decomposition {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) (block_sign_matrix : a.support ⊆ Finset.range d) :
    lift_one_plus G (lift_to_zmod_p_pow a) ⊞₂ mf_truncation G d = choose_good_lift G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 a}) d ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_generator_with_vector (term_index_type := ⊥) bot_le ha block_sign_matrix
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (pi_conjugate_pair_update_bilinear (Z := fun i => lift_to_zmod_p_pow (step_update g i)) (finite_product_ghost_components g _)
    (fun i _ => satisfies_and (c := i ∈ t) h hG (ghost_component_is_unit_or_zero g i)) (Finset.mem_range.2 hi)
    (of_pair (c' := c) h hG (ghost_component_is_unit_or_zero g i))).2
  rw [equals_probabilistic_independence_bounds_2 h hG (singleton_generates_span ad.1 hi), eq_empty_x h hG ad.1, add2_comm, ← conditional_lift_true_case G trivial, ← conditional_lift_false_case G not_false,
    ghost_map_product_decomposition, ghost_map_product_decomposition, prod, prod]
  refine finsum_congr_probabilistic_independence_bounds fun i' _ => ?_
  by_cases e : i' = i <;> simp [scaled_base_point, e, add2_comm]

end entropy_decomposition_determinant.probabilistic_independence_bounds
