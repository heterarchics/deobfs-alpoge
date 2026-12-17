module

public import Proofs.character_orthogonality_sets
public import Proofs.signed_support_orthogonal

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : transfer_structure_congruence p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem prime_at_least_two (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev lifted_char_poly_eval (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : product_finite_type → ZMod (p ^ (j + 1)) := submodule_2 _ ι (step_update g l)

theorem lifted_eval_independent_family (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    uniform_random_variable fun ω α => lifted_char_poly_eval ι g (i α) ω := by
  have := (well_behaved_via_embedding (prime_at_least_two p j) (i.trans ι)).loc_rename (valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g)
  simp only [← renaming_single_index_evaluation (prime_at_least_two p j)]
  exact this
theorem lifted_eval_finset_independent (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (s : Finset ℕ) : uniform_random_variable fun ω (l : s) => lifted_char_poly_eval ι g l ω :=
  lifted_eval_independent_family ι g (Function.Embedding.subtype _)
theorem single_lifted_eval_independent (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : uniform_random_variable (lifted_char_poly_eval ι g l) :=
  (indep_pi_family_iff.1 (lifted_eval_finset_independent ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem lifted_eval_is_characteristic (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : (mk_pair_via_embedding ι g l).Is (lifted_char_poly_eval ι g l) := by
  rw [partition_block.Is, lifted_char_poly_eval, ← renaming_single_index_evaluation (prime_at_least_two p j), rename_ker_eq_move, specific_block_is_configuration (prime_at_least_two p j)]
  rfl
theorem lifted_eval_multiplicative (g' : transfer_structure_congruence p j) (l : ℕ) : loc_rename (valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g') (lifted_char_poly_eval ι g l) = lifted_char_poly_eval ι (g' * g) l :=
  renaming_hom_commutes_with_eval ι (prime_at_least_two p j) g' _
theorem disjoint_lifted_eval_independent (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => lifted_char_poly_eval ι g l ω) fun ω (l : t) => lifted_char_poly_eval ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => mv_polynomial_var_image (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => index_shift_fn (p ^ (j + 1)) (ι l) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun s _ _ e =>
    funext fun l => ghost_depends_on_ghost (Finset.mem_image_of_mem (fun l => index_shift_fn _ (ι l)) l.2) e
  have := (indep_of_disjoint_supports_probabilistic_independence_bounds (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (injective_matrix_row_operations_rref.1 e)).2 h)).loc_rename (valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g)
  simp only [← renaming_single_index_evaluation (prime_at_least_two p j)]
  exact this

theorem group_action_fixes_avoiding_element {I : Finset pair_index_type_entropy_decomposition_determinant} {z : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I z) (hI : ∀ l, index_shift_fn (p ^ (j + 1)) (ι l) ∉ I)
    (g : transfer_structure_congruence p j) : valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g • z = z :=
  let ⟨d, hd⟩ := (eventually_stabilizing_equiv.stabilized_up_to_eventually g).exists
  h _ _ (renaming_hom_respects_renaming ι (prime_at_least_two p j) hd) (disjoint_supports_for_distinct_embeddings hI d)
theorem support_in_range_set (hg : eventually_stabilizing_equiv.is_rational_over g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (mk_pair_via_embedding ι g l).is_pull_family z) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) ι d) z := by
  have := (renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.mono h (Finset.singleton_subset_iff.2 (range_membership_iff_lt.2 ⟨l, hl, rfl⟩))).renaming
    (renaming_hom_respects_renaming ι (prime_at_least_two p j) hg)
  exact smul_inv_smul (valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g) z ▸ this

def common_fixed_set (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) : Set W.M.F :=
  {z | ∀ l, normed_smul_metric_space.sieve_parameter_conditions ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).neg_mem_2 W) z}
theorem common_fixed_set_nonempty : cone_structure_probabilistic_independence_bounds (common_fixed_set W ι g) :=
  ⟨fun _ => dist_relation_zero _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (partition_block.H_dominates_image _) (hy l)⟩

theorem renaming_invariance_of_fixed_sets {a : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming a.1 I) :
    a • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ∧ a • indexed_module_construction W I = indexed_module_construction W I :=
  ⟨(partition_block.top_eq_smul ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (path_2.F Y)) h.perm_moves_index_set.1),
    (partition_block.depends_on_block_move_decomposition (B := ⟨a, I⟩) (B' := partition_block.identity_basis I) h.perm_moves_index_set.2).trans (one_smul _ _)⟩
theorem action_commutes_with_distance (a : equiv_relabeling_as_monodromy_matrix) (n n' : W.M.F) (b : ℝ) : a • tag_of n n' b = tag_of (a • n) (a • n') b := by
  rw [tag_of, smul_add_2, smul_comm, smul_comm a, tag_of]
theorem equivariant_action_compatibility (g' : transfer_structure_congruence p j) : valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g' • V_sum W ι g β = V_sum W ι (g' * g) β := by
  rw [V_sum, smul_finsum_x]
  refine finsum_congr_probabilistic_independence_bounds fun l _ => ?_
  rw [action_commutes_with_distance, ← (partition_block.move_top_smul _ _).1, ← (partition_block.move_top_smul _ _).2, mk_pair_via_embedding, mk_pair_via_embedding, map_mul]
  rfl
theorem support_bounded_image_in_ideal (hg : eventually_stabilizing_equiv.is_rational_over g d) (hβ : β.support ⊆ Finset.range d) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) ι d) (V_sum W ι g β) :=
  have cone := (indexed_set_nonempty_closed (X := W.M.F) (variable_set_upto_n (p ^ (j + 1)) ι d)).1
  cone.box_finset_sum fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (support_in_range_set hg hl' (partition_block.top_and _).1)) _
      (cone.smul _ _ (support_in_range_set hg hl' (partition_block.top_and _).2))
theorem uniform_scalar_equivalence (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j d : ℕ) : ∃ τ : equiv_relabeling_as_monodromy_matrix, ∀ (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ), eventually_stabilizing_equiv.is_rational_over g d →
    β.support ⊆ Finset.range d → τ • V_sum W even_embedding g β = V_sum W odd_embedding g β := by
  obtain ⟨τ, comm, move⟩ := exists_conjugating_element_with_move_property (prime_at_least_two p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [V_sum, smul_finsum_x]
  refine finsum_congr_probabilistic_independence_bounds fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((mk_pair_via_embedding even_embedding g l).move τ).block_to_move = (mk_pair_via_embedding odd_embedding g l).block_to_move := by
    rw [partition_block.block_to_move, partition_block.move, mk_pair_via_embedding, comm g hg, Subgroup.coe_mul, tree_node_tree_pullback_submodule.move_mul, e]; rfl
  have block_to_move_alt : ((mk_pair_via_embedding even_embedding g l).move τ).block_to_move_alt = (mk_pair_via_embedding odd_embedding g l).block_to_move_alt := by
    rw [partition_block.block_to_move_alt, partition_block.move, mk_pair_via_embedding, comm g hg, Subgroup.coe_mul, tree_node_tree_pullback_submodule.move_mul, e']; rfl
  rw [action_commutes_with_distance, ← (partition_block.move_top_smul _ _).1, ← (partition_block.move_top_smul _ _).2, partition_block.depends_on_block_move_decomposition block_to_move_alt, partition_block.top, var, ← partition_block.top]

variable [W.IsDense]
theorem ideal_membership_implies_module_membership {I : Finset pair_index_type_entropy_decomposition_determinant} {z : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I ((valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g)⁻¹ • z))
    (hI : ∀ l, index_shift_fn (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {index_shift_fn (p ^ (j + 1)) (ι l)}) : z ∈ common_fixed_set W ι g := fun l =>
  ((partition_block.H_dominates_image _).step_decomposition_iff z).1 ((hI l).elim
    (fun hl => partition_block.transform_vanishes_when_s_zero (h.sqrt_2 (Finset.disjoint_singleton_left.2 hl))) fun hl => partition_block.implies_top_relation (h.mono hl))
theorem filtration_step_membership {m : ℕ} {z : W.M.F} (h : (mk_pair_via_embedding ι g m).is_pull_family z) : z ∈ common_fixed_set W ι g :=
  ideal_membership_implies_module_membership h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (injective_matrix_row_operations_rref.1 (Finset.mem_singleton.1 e)))
theorem annihilator_membership_implies_module {m : ℕ} {z : W.M.F} (h : stabilizer_of_fixed_point (lifted_char_poly_eval ι g m) z) : z ∈ common_fixed_set W ι g :=
  filtration_step_membership (h.on (lifted_eval_is_characteristic ι g m).ge)
theorem disjoint_ideal_membership {I : Finset pair_index_type_entropy_decomposition_determinant} {z : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I z) (hI : ∀ l, index_shift_fn (p ^ (j + 1)) (ι l) ∉ I)
    (g : transfer_structure_congruence p j) : z ∈ common_fixed_set W ι g :=
  ideal_membership_implies_module_membership (I := I) (by rwa [← map_inv, group_action_fixes_avoiding_element h hI]) fun l => .inl (hI l)

theorem single_finsupp_image_is_eigen (l : ℕ) (b : ℝ) : fiber_data_structure (common_fixed_set W ι g) (tag_of ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).neg_mem_2 W) b)
    fun z => b * inner_product_form z ((mk_pair_via_embedding ι g l).top W) :=
  fiber_data_structure.tag_of common_fixed_set_nonempty (filtration_step_membership (partition_block.top_and _).1) (filtration_step_membership (partition_block.top_and _).2) (fun _ hz => hz l) b
theorem general_finsupp_image_decomposition (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) : fiber_data_structure (common_fixed_set W ι g) (V_sum W ι g β)
    fun z => β.sum fun l b => b * inner_product_form z ((mk_pair_via_embedding ι g l).top W) :=
  fiber_data_structure.box_finset_sum common_fixed_set_nonempty fun l _ => single_finsupp_image_is_eigen l (β l)

omit [W.IsDense] in
theorem map_zero_is_zero_character_orthogonality_independence : V_sum W ι g 0 = 0 := finsum_empty_is_zero _
theorem map_additive_character_orthogonality_independence : V_sum W ι g (β + β') = V_sum W ι g β ⊞₂ V_sum W ι g β' :=
  (general_finsupp_image_decomposition ι g _).unique_2 ((general_finsupp_image_decomposition ι g β).box common_fixed_set_nonempty (general_finsupp_image_decomposition ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem map_nonneg_scalar_mul (c : ℝ≥0) : V_sum W ι g ((c : ℝ) • β) = c • V_sum W ι g β :=
  (general_finsupp_image_decomposition ι g _).unique_2 ((general_finsupp_image_decomposition ι g β).smul common_fixed_set_nonempty c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem map_single_basis_element (l : ℕ) (b : ℝ) :
    V_sum W ι g (Finsupp.single l b) = tag_of ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).neg_mem_2 W) b :=
  (general_finsupp_image_decomposition ι g _).unique_2 (single_finsupp_image_is_eigen l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem map_single_nonneg_scalar (l : ℕ) (c : ℝ≥0) : V_sum W ι g (Finsupp.single l c) = c • kernel_quotient_path_construction W (lifted_char_poly_eval ι g l) := by
  rw [map_single_basis_element, tag_of, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2,
    infop_zero_right, (lifted_eval_is_characteristic ι g l).top]

theorem map_sum_of_singles_positive_negative (s : Finset ℕ) :
    V_sum W ι g (∑ l ∈ s, Finsupp.single l 1) = valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (s.image fun l => index_shift_fn (p ^ (j + 1)) (ι l))) ∧
    V_sum W ι g (∑ l ∈ s, Finsupp.single l (-1)) = valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g • indexed_module_construction W (s.image fun l => index_shift_fn (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds ∅) = 0 :=
      (invariant_under_mutual_refinement (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (gaussian_measure_constant_zero ())
    have neg : indexed_module_construction W ∅ = 0 := by simpa [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, top] using measure_outer_measure_finset_relation (W := W) ∅
    simp [map_zero_is_zero_character_orthogonality_independence, top, neg, smul_zero_eq_zero_indexed_family_kernel_2]
  | insert a s ha ih =>
    have hd : Disjoint {index_shift_fn (p ^ (j + 1)) (ι a)} (s.image fun l => index_shift_fn (p ^ (j + 1)) (ι l)) := by
      simpa [injective_matrix_row_operations_rref] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_additive_character_orthogonality_independence, map_additive_character_orthogonality_independence, ih.1, ih.2, map_single_basis_element, map_single_basis_element,
      Finset.image_insert, Finset.insert_eq, measure_additive_disjoint hd, outer_measure_additive_disjoint_probabilistic_independence_bounds hd, smul_add_2, smul_add_2, partition_block.top_eq_smul]
    simp [tag_of, mk_pair_via_embedding, partition_block.neg_mem_2, Real.toNNReal_of_nonpos]
theorem map_range_sum_specialization (hg : eventually_stabilizing_equiv.is_rational_over g d) :
    V_sum W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) ι d)) ∧
    V_sum W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) ι d) :=
  have fixed := renaming_invariance_of_fixed_sets (W := W) (renaming_hom_respects_renaming ι (prime_at_least_two p j) hg)
  ⟨(map_sum_of_singles_positive_negative _).1.trans fixed.1, (map_sum_of_singles_positive_negative _).2.trans fixed.2⟩
theorem sum_single_eq_product_integral (s : Finset ℕ) :
    V_sum W ι g (∑ l ∈ s, Finsupp.single l 1) = kernel_quotient_path_construction W fun ω (l : s) => lifted_char_poly_eval ι g l ω := by
  have names : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (s.image fun l => index_shift_fn (p ^ (j + 1)) (ι l))) =
      kernel_quotient_path_construction W fun ω (l : s) => mv_polynomial_var_image (p ^ (j + 1)) (ι l) ω := by
    refine invariant_under_mutual_refinement (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      ghost_depends_on_ghost (Finset.mem_image_of_mem (fun l => index_shift_fn _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have T_r_determine_point : Setoid.ker (mv_polynomial_var_image (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [specific_block_is_configuration (prime_at_least_two p j)] at T_r_determine_point
    exact congrFun T_r_determine_point ⟨_, Finset.mem_singleton_self _⟩
  rw [(map_sum_of_singles_positive_negative s).1, names]
  simp only [← renaming_single_index_evaluation (prime_at_least_two p j)]
  exact group_action_on _ (well_behaved_via_embedding (prime_at_least_two p j) ((Function.Embedding.subtype _).trans ι)).1

end entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
