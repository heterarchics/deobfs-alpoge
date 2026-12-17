module

public import Proofs.character_orthogonality_independence

public import Proofs.signed_support_pairing_inverse

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (Is block_to_move_alt move neg_2 top_tree_pullback_submodule top)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (top_eq_g_smul move_top_equivariance projection_2)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (depends_on_projection depends_on_preserved_under_move)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (smul)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (loc_action)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition (span_of_finset_pairwise)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (fiber_data_structure finite_sum_congruence_scaled_grid_lattice_3 indexed_fixed_set_nonempty_closed is_probabilistic_independence_bounds_3 condition_implies_pairing ker_action_eq_move)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (union_decomposition scalar_mul_commute_probabilistic_independence_bounds W_union_decomposition indep_pi_iff)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.fiber_data_structure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.fiber_data_structure (box span_of_finset_pairwise tag_of smul)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.fiber_data_structure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (mono)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (loc_action)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : transfer_structure_congruence p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem prime_at_least_two (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

abbrev lifted_char_poly_eval (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : saturation_set → ZMod (p ^ (j + 1)) := four_point_cayley_matrix _ ι (apply_group_element_at_index g l)

private theorem proj_decompose_via_embedding (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) :
    lifted_char_poly_eval ι g l = loc_action (t_pow_r_eq _ ι g) (submodule_finite_support_basis _ (ι l)) :=
  (perm_composition_evaluation (prime_at_least_two p j) ι g l).symm

private theorem eval_eq_iff_pointwise_eq (m : ℕ) (ω ω' : saturation_set) :
    submodule_finite_support_basis (p ^ (j + 1)) m ω = submodule_finite_support_basis _ m ω' ↔ ω (trace_JAJA (p ^ (j + 1)) m) = ω' (trace_JAJA _ m) := by
  have lt : ∀ ω : saturation_set, (ω (trace_JAJA (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω => (ω _).2.trans_eq (Nat.sub_add_cancel (prime_at_least_two p j))
  rw [submodule_finite_support_basis, submodule_finite_support_basis, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem depends_on_proj_image (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) => submodule_finite_support_basis q (ι l) ω) ↑(s.image fun l => trace_JAJA q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ => (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem independent_proj_composed_embedding (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    proper_analytic_action_data fun ω α => lifted_char_poly_eval ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := proper_analytic_action_data.loc_action (slice_preserves_validity (prime_at_least_two p j) (i.trans ι)) (t_pow_r_eq _ ι g)
  convert h using 1; funext ω α; exact congrFun (proj_decompose_via_embedding ι g (i α)) ω

theorem independent_proj_finset (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (s : Finset ℕ) : proper_analytic_action_data fun ω (l : s) => lifted_char_poly_eval ι g l ω :=
  independent_proj_composed_embedding ι g (Function.Embedding.subtype _)

theorem independent_single_proj (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : proper_analytic_action_data (lifted_char_poly_eval ι g l) :=
  (indep_pi_iff.1 (independent_proj_composed_embedding ι g (Function.Embedding.punit l))).1 ()

theorem sigma_is_projection (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : (mk_pair_via_embedding ι g l).Is (lifted_char_poly_eval ι g l) := by
  have h := is_probabilistic_independence_bounds_3 (prime_at_least_two p j) (ι l)
  unfold partition_block.Is at h ⊢; rw [proj_decompose_via_embedding, ker_action_eq_move, h]; rfl

theorem reindex_mul_proj (g' : transfer_structure_congruence p j) (l : ℕ) : loc_action (t_pow_r_eq _ ι g') (lifted_char_poly_eval ι g l) = lifted_char_poly_eval ι (g' * g) l :=
  renaming_hom_eval ι (prime_at_least_two p j) g' _

theorem independent_proj_disjoint_finsets (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => lifted_char_poly_eval ι g l ω) fun ω (l : t) => lifted_char_poly_eval ι g l ω := by
  have key := Indep.loc_action (indep_of_disjoint_index_sets (depends_on_proj_image (p ^ (j + 1)) ι s)
    (depends_on_proj_image (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (injective_character_orthogonality_independence_3.1 e)).2 h))
    (t_pow_r_eq _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (proj_decompose_via_embedding ι g l) ω

theorem reindex_fixes_measurable_function {I : Finset pair_index_type_entropy_decomposition_determinant} {z : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z)
    (hI : ∀ l, trace_JAJA (p ^ (j + 1)) (ι l) ∉ I) (g : transfer_structure_congruence p j) : t_pow_r_eq _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).exists
  refine h _ _ (renaming_hom_preserves_renaming ι (prime_at_least_two p j) hn) (Finset.disjoint_left.2 fun a ha hb => ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem trunc_support_in_large_set (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (mk_pair_via_embedding ι g l).is_pull_family z) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) ι d) z := by
  have h1 := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.mono (I := {trace_JAJA (p ^ (j + 1)) (ι l)}) (y := (t_pow_r_eq _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (mem_iff_exists_lt.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.renaming h1 (renaming_hom_preserves_renaming ι (prime_at_least_two p j) hg)

def common_eigenspace_of_embedding (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) : Set W.M.F :=
  {z | ∀ l, normed_smul_metric_space.valid_params_probabilistic_independence_bounds ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).neg_2 W) z}

theorem common_eigenspace_is_closed : convex_cone_with_addition (common_eigenspace_of_embedding W ι g) := by
  have o l := partition_block.weight_inverse_exists (W := W) (mk_pair_via_embedding ι g l)
  refine ⟨fun l => by simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, normed_smul_metric_space.zero_cone_shift_subtraction_properties], fun c z hz l => ?_,
    fun x hx y hy l => ?_⟩
  · exact (o l).witness_equivalence_under_condition.1 ((o l).mirror_smul_x ((o l).witness_equivalence_under_condition.2 (hz l)) c)
  · exact (o l).witness_equivalence_under_condition.1
      ((o l).between_add_closed ((o l).witness_equivalence_under_condition.2 (hx l)) ((o l).witness_equivalence_under_condition.2 (hy l)))

private theorem renaming_fixes_character_orthogonality_independence {a : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming a.1 I) :
    a • indexed_module_construction W I = indexed_module_construction W I :=
  (partition_block.congr_block_move_decomposition_3 (B := ⟨a, I⟩) (B' := partition_block.image_finset_under_embedding_dense_module_evaluation I) h.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2).trans (one_smul _ _)

theorem renaming_fixes_both_subspaces {a : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming a.1 I) :
    a • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) ∧ a • indexed_module_construction W I = indexed_module_construction W I := by
  refine ⟨?_, renaming_fixes_character_orthogonality_independence h⟩
  rw [W_equivariance a ⟨I, independent_family_measure.depends_on_projection I⟩]
  refine W_eq_of_mutual_equiv (fun _ _ e => (independent_family_measure.depends_on_preserved_under_move h (independent_family_measure.depends_on_projection I))
    fun n hn => congrFun e ⟨n, hn⟩) fun ω ω' hω => ?_
  have := h.2 ((↑a : Equiv.Perm saturation_set).symm ω) ((↑a : Equiv.Perm saturation_set).symm ω') hω
  simp only [Equiv.apply_symm_apply] at this; exact this

theorem action_commutes_with_character_orthogonality_independence (a : equiv_relabeling_as_monodromy_matrix) (n n' : W.M.F) (b : ℝ) : a • tag_of n n' b = tag_of (a • n) (a • n') b := by
  unfold tag_of; rw [smul_add_distributive, scalar_mul_commute_probabilistic_independence_bounds, scalar_mul_commute_probabilistic_independence_bounds]

theorem action_of_g_prime_on (g' : transfer_structure_congruence p j) : t_pow_r_eq _ ι g' • mf_from_embedding_finsupp W ι g β = mf_from_embedding_finsupp W ι (g' * g) β := by
  unfold mf_from_embedding_finsupp; rw [smul_finite_sum]; refine finite_sum_congruence_scaled_grid_lattice_3 fun l _ => ?_
  have hB : mk_pair_via_embedding ι (g' * g) l = partition_block.move (t_pow_r_eq (p ^ (j + 1)) ι g') (mk_pair_via_embedding ι g l) := by
    simp [mk_pair_via_embedding, partition_block.move, map_mul]
  rw [hB, (partition_block.move_top_equivariance _ _).1, (partition_block.move_top_equivariance _ _).2, action_commutes_with_character_orthogonality_independence]

theorem has_property_character_orthogonality_independence (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hβ : β.support ⊆ Finset.range d) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) ι d) (mf_from_embedding_finsupp W ι g β) := by
  have hc := (indexed_fixed_set_nonempty_closed (X := W.M.F) (character_set_range (p ^ (j + 1)) ι d)).1
  unfold mf_from_embedding_finsupp; refine convex_cone_with_addition.span_of_finset_pairwise hc fun l hl => ?_
  have h_log_nonneg_24 : l < d := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := partition_block.top_tree_pullback_submodule (W := W) (mk_pair_via_embedding ι g l)
  exact hc.box _ (hc.smul _ _ (trunc_support_in_large_set hg h_log_nonneg_24 ht)) _ (hc.smul _ _ (trunc_support_in_large_set hg h_log_nonneg_24 hn))

theorem exists_renaming_fixing (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j d : ℕ) : ∃ τ : equiv_relabeling_as_monodromy_matrix, ∀ (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ),
    eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d → β.support ⊆ Finset.range d → τ • mf_from_embedding_finsupp W even_embedding g β = mf_from_embedding_finsupp W odd_embedding g β := by
  obtain ⟨τ, hc, hm⟩ := zmod_conjugating_element_exists (prime_at_least_two p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  unfold mf_from_embedding_finsupp; rw [smul_finite_sum]; refine finite_sum_congruence_scaled_grid_lattice_3 fun l hl => ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : partition_block.move τ (mk_pair_via_embedding even_embedding g l) = ⟨t_pow_r_eq _ odd_embedding g * τ, {trace_JAJA (p ^ (j + 1)) (even_embedding l)}⟩ := by
    simp [mk_pair_via_embedding, partition_block.move, hc g hg]
  have ht : (partition_block.move τ (mk_pair_via_embedding even_embedding g l)).top W = (mk_pair_via_embedding odd_embedding g l).top W := by
    rw [hB]; unfold partition_block.top partition_block.projection_2; simp [mk_pair_via_embedding, Subgroup.coe_mul, tree_node_tree_pullback_submodule.move_mul, h1]
  have hn : (partition_block.move τ (mk_pair_via_embedding even_embedding g l)).neg_2 W = (mk_pair_via_embedding odd_embedding g l).neg_2 W := by
    refine partition_block.congr_block_move_decomposition_3 ?_
    rw [hB]; unfold partition_block.block_to_move_alt; simp [mk_pair_via_embedding, Subgroup.coe_mul, tree_node_tree_pullback_submodule.move_mul, h2]
  rw [action_commutes_with_character_orthogonality_independence, ← (partition_block.move_top_equivariance _ _).1, ← (partition_block.move_top_equivariance _ _).2, ht, hn]

variable [W.IsDense]

private theorem implies_eigenvalue_condition {I : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) x :=
  (pairing_holds I).witness_equivalence_under_condition.1 h.transitive_via

private theorem disjoint_support_implies_eigenvalue_condition {I J : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x) (hd : Disjoint I J) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) x :=
  (pairing_holds I).witness_equivalence_under_condition.1 fun t => condition_implies_pairing (h.identity_lift_in_equivalence_class hd t)

omit [W.IsDense] in
private theorem eigenvalue_condition_under_group_action (r : equiv_relabeling_as_monodromy_matrix) {a b z : W.M.F} (hp : normed_smul_metric_space.valid_params_probabilistic_independence_bounds a b (r⁻¹ • z)) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (r • a) (r • b) z := by
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hp ⊢; rw [← smul_inv_smul r z, smul_preserves_distance, smul_preserves_distance]; exact hp

theorem support_condition_implies_common_eigenspace {I : Finset pair_index_type_entropy_decomposition_determinant} {z : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I ((t_pow_r_eq _ ι g)⁻¹ • z))
    (hI : ∀ l, trace_JAJA (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {trace_JAJA (p ^ (j + 1)) (ι l)}) : z ∈ common_eigenspace_of_embedding W ι g := by
  intro l; rw [partition_block.top_eq_g_smul]; apply eigenvalue_condition_under_group_action
  rcases hI l with hn | hsub
  · exact disjoint_support_implies_eigenvalue_condition h (Finset.disjoint_singleton_left.2 hn)
  · exact implies_eigenvalue_condition (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.mono h hsub)

theorem single_level_eigenvalue_implies_common_eigenspace {m : ℕ} {z : W.M.F} (h : (mk_pair_via_embedding ι g m).is_pull_family z) : z ∈ common_eigenspace_of_embedding W ι g := by
  refine support_condition_implies_common_eigenspace (I := {trace_JAJA (p ^ (j + 1)) (ι m)}) h fun l => ?_
  by_cases hl : trace_JAJA (p ^ (j + 1)) (ι l) = trace_JAJA (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem implies_common_eigenspace {m : ℕ} {z : W.M.F} (h : stabilizer_of_coloring (lifted_char_poly_eval ι g m) z) : z ∈ common_eigenspace_of_embedding W ι g := by
  refine single_level_eigenvalue_implies_common_eigenspace (m := m) ?_
  have h' := stabilizer_of_coloring.smul h (t_pow_r_eq _ ι g)⁻¹
  rw [proj_decompose_via_embedding, ← group_action_composition_probabilistic_independence_bounds, inv_mul_cancel] at h'
  exact h'.indep_implies_determined (member_depends_on (Finset.mem_singleton_self _))

theorem disjoint_support_implies_common_eigenspace {I : Finset pair_index_type_entropy_decomposition_determinant} {z : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z)
    (hI : ∀ l, trace_JAJA (p ^ (j + 1)) (ι l) ∉ I) (g : transfer_structure_congruence p j) : z ∈ common_eigenspace_of_embedding W ι g :=
  support_condition_implies_common_eigenspace (I := I) (by rwa [inv_smul_eq_iff.2 (reindex_fixes_measurable_function h hI g).symm])
    fun l => Or.inl (hI l)

theorem eigenspace_functional_relation (l : ℕ) (b : ℝ) :
    fiber_data_structure (common_eigenspace_of_embedding W ι g) (tag_of ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).neg_2 W) b)
      fun z => b * fin_sum_inclusion z ((mk_pair_via_embedding ι g l).top W) := by
  obtain ⟨h1, h2⟩ := partition_block.top_tree_pullback_submodule (W := W) (mk_pair_via_embedding ι g l)
  exact fiber_data_structure.tag_of common_eigenspace_is_closed (single_level_eigenvalue_implies_common_eigenspace h1) (single_level_eigenvalue_implies_common_eigenspace h2) (fun z hz => hz l) b

theorem additive_on_finsupp (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) : fiber_data_structure (common_eigenspace_of_embedding W ι g) (mf_from_embedding_finsupp W ι g β)
    fun z => β.sum fun l b => b * fin_sum_inclusion z ((mk_pair_via_embedding ι g l).top W) :=
  (fiber_data_structure.span_of_finset_pairwise common_eigenspace_is_closed fun l _ => eigenspace_functional_relation l (β l)).congr fun _ _ => rfl

omit [W.IsDense] in
theorem zero_character_orthogonality_independence : mf_from_embedding_finsupp W ι g 0 = 0 := by simp [mf_from_embedding_finsupp]

theorem additive_character_orthogonality_independence : mf_from_embedding_finsupp W ι g (β + β') = mf_from_embedding_finsupp W ι g β ⊞₂ mf_from_embedding_finsupp W ι g β' :=
  (additive_on_finsupp ι g _).lift_ae_eq_implies_eq (fiber_data_structure.box common_eigenspace_is_closed (additive_on_finsupp ι g β) (additive_on_finsupp ι g β'))
    fun z _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem smul_character_orthogonality_independence (c : ℝ≥0) : mf_from_embedding_finsupp W ι g ((c : ℝ) • β) = c • mf_from_embedding_finsupp W ι g β := by
  refine (additive_on_finsupp ι g _).lift_ae_eq_implies_eq (fiber_data_structure.smul common_eigenspace_is_closed (additive_on_finsupp ι g β) c) fun z _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem single_character_orthogonality_independence (l : ℕ) (b : ℝ) :
    mf_from_embedding_finsupp W ι g (Finsupp.single l b) = tag_of ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).neg_2 W) b :=
  (additive_on_finsupp ι g _).lift_ae_eq_implies_eq (eigenspace_functional_relation l b) fun z _ => Finsupp.sum_single_index (zero_mul _)

theorem single_nonneg_x (l : ℕ) (c : ℝ≥0) :
    mf_from_embedding_finsupp W ι g (Finsupp.single l c) = c • gamma_condition W (lifted_char_poly_eval ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [single_character_orthogonality_independence, (sigma_is_projection ι g l).top]; simp [tag_of, h0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

theorem sum_single_one_and_neg_one (s : Finset ℕ) :
    mf_from_embedding_finsupp W ι g (∑ l ∈ s, Finsupp.single l 1) =
        t_pow_r_eq _ ι g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds (s.image fun l => trace_JAJA (p ^ (j + 1)) (ι l))) ∧
      mf_from_embedding_finsupp W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        t_pow_r_eq _ ι g • indexed_module_construction W (s.image fun l => trace_JAJA (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : gamma_condition W (coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = 0 := by
      rw [← W_const_eq_zero (W := W) ()]
      exact W_eq_of_mutual_equiv (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    have h1 : indexed_module_construction W (∅ : Finset pair_index_type_entropy_decomposition_determinant) = 0 := by
      have := pairing_holds (W := W) (∅ : Finset pair_index_type_entropy_decomposition_determinant)
      rwa [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, h0, midpoint_zero_left] at this
    simp [h0, h1, smul_zero_eq_zero_indexed_family_kernel_3, zero_character_orthogonality_independence]
  | insert a s ha ih =>
    have hd : Disjoint {trace_JAJA (p ^ (j + 1)) (ι a)} (s.image fun l => trace_JAJA (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h => by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (injective_character_orthogonality_independence_3.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, additive_character_orthogonality_independence, additive_character_orthogonality_independence, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, W_union_decomposition hd, union_decomposition hd, smul_add_distributive, smul_add_distributive,
      single_character_orthogonality_independence, single_character_orthogonality_independence]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [tag_of, partition_block.top_eq_g_smul, partition_block.neg_2, mk_pair_via_embedding, hm, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

theorem range_single (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    mf_from_embedding_finsupp W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) ι d)) ∧
    mf_from_embedding_finsupp W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = indexed_module_construction W (character_set_range (p ^ (j + 1)) ι d) := by
  have hr := renaming_fixes_both_subspaces (W := W) (renaming_hom_preserves_renaming ι (prime_at_least_two p j) hg)
  exact ⟨(sum_single_one_and_neg_one _).1.trans hr.1, (sum_single_one_and_neg_one _).2.trans hr.2⟩

theorem sum_single_one_as_function (s : Finset ℕ) :
    mf_from_embedding_finsupp W ι g (∑ l ∈ s, Finsupp.single l 1) = gamma_condition W fun ω (l : s) => lifted_char_poly_eval ι g l ω := by
  rw [(sum_single_one_and_neg_one s).1, W_equivariance _ ⟨_, independent_family_measure.depends_on_projection _⟩]
  refine W_eq_of_mutual_equiv (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l => ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [proj_decompose_via_embedding, loc_action] at this ⊢
    exact (eval_eq_iff_pointwise_eq _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l => trace_JAJA (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [proj_decompose_via_embedding, loc_action] at this ⊢
    exact (eval_eq_iff_pointwise_eq _ _ _).2 this

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
