module
public import Proofs.cat0_midpoint_bounds
public import Proofs.bilinear_form_filtrations
public import Proofs.field_isometry_condition
public import Proofs.step_membership_equivariance
public import Proofs.kernel_equivariance_local
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_rename_partition
public import Proofs.involutive_renaming_permutation
public import Proofs.renaming_subgroup

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

theorem bilinear_form_nonpositive_disjoint (hI : isometry_on_units h) (p : place_type_measure_minkowski_constructions L) {I₀ is_special_element_def : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I₀ is_special_element_def)
    {a : path_x pair_index_type_entropy_decomposition_determinant} (ha : a.is_admissible_path_admissible_path_inner_product) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ (h.W.F a)) {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 is_special_element_def x)
    (hx0 : x.step_mean = 0) : (h.pair_equiv_fin_mul p).b (h.W.F a) ((h.pair_equiv_fin_mul p).base_point x) ≤ 0 := by
  obtain ⟨I, haI⟩ := ha
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := additive_combinatorics_sieve.exists_renaming_disjoint_extension haI (I \ I₀) (I ∪ I₀ ∪ is_special_element_def) (fun n hn => by simp [hn])
  have h_disjoint : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have h_disjoint_special : Disjoint T' is_special_element_def := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : h.W.F (a.move g₀.1) = h.W.F a := by
    have h1 : g₀ • h.W.F a = h.W.F a :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, h_disjoint.symm⟩)
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ _ ⟨I, haI⟩] at h1
    exact h1
  set p₂ := a.move g₀.1 with h_p2_def
  set I₂ := (I \ (I \ I₀)) ∪ T' with h_i2_def
  have hI₂ : Disjoint I₂ is_special_element_def := by
    refine Finset.disjoint_union_left.mpr ⟨?_, h_disjoint_special⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have exact_normal_struct : p₂.is_admissible_path_admissible_path_inner_product := ⟨I₂, hp₂⟩
  have hvol : (h.pair_equiv_fin_mul p).lub_value ((h.pair_equiv_fin_mul p).base_point x) = 0 := ((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound x x).2.1
  set β := (h.pair_equiv_fin_mul p).b (h.W.F a) ((h.pair_equiv_fin_mul p).base_point x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : path_x pair_index_type_entropy_decomposition_determinant) (K : Finset pair_index_type_entropy_decomposition_determinant), q.is_valid_path K ∧ Disjoint K is_special_element_def ∧
      norm_from_origin (h.W.F q) ^ 2 = N * norm_from_origin (h.W.F a) ^ 2 ∧ (N : ℝ) * β ≤ (h.pair_equiv_fin_mul p).b (h.W.F q) ((h.pair_equiv_fin_mul p).base_point x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, h_q_eval_y_in_k, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := additive_combinatorics_sieve.exists_renaming_disjoint_extension hp₂ I₂ (I₂ ∪ K ∪ is_special_element_def) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).is_valid_path J' := hp₃.support_mono_union (by intro n hn; simp at hn ⊢; tauto)
      have h_disjoint_5 : Disjoint J' is_special_element_def := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have disjoint_k_j : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, h_disjoint_5.symm⟩)
      have hu' : h.W.F (p₂.move g.1) = g • h.W.F a := by
        rw [← hF, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ _ exact_normal_struct]
      have neg_j_tau_product : q.is_admissible_path_admissible_path_inner_product := ⟨K, h_q_eval_y_in_k⟩
      have exact_normal_struct_2 : (p₂.move g.1).is_admissible_path_admissible_path_inner_product := ⟨J', hp₃'⟩
      have zero_character_bounded_denominator : (h.W.F q).step_mean = 0 := (h.W.F_d_vanishes neg_j_tau_product).1
      have h_u_prime_ne_zero : (h.W.F (p₂.move g.1)).step_mean = 0 := (h.W.F_d_vanishes exact_normal_struct_2).1
      have h_has_fderiv : norm_from_origin (h.W.F (p₂.move g.1)) = norm_from_origin (h.W.F a) := by
        rw [(h.W.F_d_vanishes exact_normal_struct_2).2, path_x.is_admissible_path_admissible_path_inner_product.norm_perm_invariant_admissible_path_inner_product_3 exact_normal_struct (show is_renaming_perm g.1 from g.2),
          ← (h.W.F_d_vanishes exact_normal_struct).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', h_q_eval_y_in_k.add hp₃' disjoint_k_j, Finset.disjoint_union_left.mpr ⟨hK, h_disjoint_5⟩, ?_, ?_⟩
      · rw [h.W.add K J' q _ h_q_eval_y_in_k hp₃' disjoint_k_j, norm_sq_expansion, h.W.F_orthogonal_disjoint_support h_q_eval_y_in_k hp₃' disjoint_k_j, hn, h_has_fderiv]
        push_cast
        ring
      · rw [h.W.add K J' q _ h_q_eval_y_in_k hp₃' disjoint_k_j]
        have hiso : ∀ t : ℝ≥0, dist ((h.pair_equiv_fin_mul p).base_point (t • h.W.F q)) ((h.pair_equiv_fin_mul p).base_point (t • h.W.F (p₂.move g.1))) =
            t * dist (h.W.F q) (h.W.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound (h.W.F q) (h.W.F q)).2.2.2.1,
              ((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound (h.W.F (p₂.move g.1)) (h.W.F q)).2.2.2.1]
            simp
          · have h_t_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := h.W.scale t q ht neg_j_tau_product
            have transcendence_basis_implies_intermediate_field_generation := h.W.scale t (p₂.move g.1) ht exact_normal_struct_2
            have hqs : (q.scaling t).is_admissible_path_admissible_path_inner_product := ⟨K, h_q_eval_y_in_k.scaling h_t_pos⟩
            have hus : ((p₂.move g.1).scaling t).is_admissible_path_admissible_path_inner_product := ⟨J', hp₃'.scaling h_t_pos⟩
            rw [← hsq, ← transcendence_basis_implies_intermediate_field_generation, hI p _ _ hqs hus, zero_component_implies_identity_additive_combinatorics_sieve (h.W.F_d_vanishes hqs).1,
              zero_component_implies_identity_additive_combinatorics_sieve (h.W.F_d_vanishes hus).1, hsq, transcendence_basis_implies_intermediate_field_generation, normed_smul_metric_space.dist_smul_nnreal]
        have height_product_bound_height_invariance_and_dependence := bilinear_subadditivity_additive_combinatorics_sieve (h.pair_equiv_fin_mul p) zero_character_bounded_denominator h_u_prime_ne_zero hiso hvol
        have hb' : (h.pair_equiv_fin_mul p).b (h.W.F (p₂.move g.1)) ((h.pair_equiv_fin_mul p).base_point x) = β := by
          rw [hu', admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
          conv_lhs => rw [← hgx, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, equivariant_group_action_distance.equivariant_linear_map h p g x,
            equivariant_group_action_distance.S_b_invariant h p g (h.W.F a) ((h.pair_equiv_fin_mul p).base_point x)]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := norm_from_origin (h.W.F a) * norm_from_origin x with hc
  have hc0 : 0 ≤ c := mul_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have h_lt_succ : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, h_q_eval_y_in_k, -, hn, hb⟩ := key N hN1
  have zero_character_bounded_denominator : (h.W.F q).step_mean = 0 := (h.W.F_d_vanishes ⟨K, h_q_eval_y_in_k⟩).1
  have habs := (h.pair_equiv_fin_mul p).bilinear_form_bounded_by_norm_times_distance (h.W.F q) ((h.pair_equiv_fin_mul p).base_point x)
  rw [(h.pair_equiv_fin_mul p).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve zero_character_bounded_denominator, zero_component_implies_identity_additive_combinatorics_sieve hx0] at habs
  have h1 : (N : ℝ) * β ≤ norm_from_origin (h.W.F q) * norm_from_origin x := hb.trans (le_abs_self _ |>.trans habs)
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (norm_from_origin (h.W.F q) * norm_from_origin x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h_pos_n.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * norm_from_origin (h.W.F a) ^ 2 * norm_from_origin x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this h_pos_n
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at h_lt_succ
  linarith

theorem bilinear_form_nonpositive_independent (hI : isometry_on_units h) (p : place_type_measure_minkowski_constructions L) {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z') {a : path_x pair_index_type_entropy_decomposition_determinant} (ha : a.is_admissible_path_admissible_path_inner_product) (hu : stabilizer_of_coloring Z (h.W.F a)) {x : h.W.M.F} (hx : stabilizer_of_coloring Z' x)
    (hx0 : x.step_mean = 0) : (h.pair_equiv_fin_mul p).b (h.W.F a) ((h.pair_equiv_fin_mul p).base_point x) ≤ 0 := by
  classical
  obtain ⟨B, h_omega_bound_2, ker_eq_block⟩ := one_point_weighted_sum_probabilistic_independence_bounds.indep_implies_exists_basis
  have hon := independent_family_measure.preserved_under_move_independent_family_measure_2 h_omega_bound_2 B.g⁻¹
  have hoff := independent_family_measure.preserved_under_move_independent_family_measure_3 ker_eq_block B.g⁻¹
  rw [independent_family_measure.move_inverse_eq_default] at hon hoff
  have not_indep_x : DependsOn (loc_action B.g⁻¹ Z) (B.I : Set pair_index_type_entropy_decomposition_determinant) := by
    rw [depends_on_iff_ker_partition]
    simpa [partition_block.kernel_refines_block_move, partition_block.block_to_move, partition_block.identity_basis, tree_node_tree_pullback_submodule.is_pull_family, tree_node_tree_pullback_submodule.move_identity] using hon
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hoff.1
  have h_ker_bound_2 : sqrt_2 B.I ≤ Setoid.ker (loc_action B.g⁻¹ Z') := by
    simpa [partition_block.is_compatible_with, partition_block.block_to_move_alt, partition_block.identity_basis, tree_node_tree_pullback_submodule.move_identity] using hoff.2
  have h_depends_on_nonzero : DependsOn (loc_action B.g⁻¹ Z') ((J \ B.I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro ω ω' hω
    let h_orthogonal_nilpotent_2 : product_finite_type := fun n => if n ∈ B.I then ω' n else ω n
    have h1 : loc_action B.g⁻¹ Z' h_orthogonal_nilpotent_2 = loc_action B.g⁻¹ Z' ω :=
      h_ker_bound_2 (show (fun n : {n // n ∉ B.I} => h_orthogonal_nilpotent_2 n.1) = fun n : {n // n ∉ B.I} => ω n.1 from
        funext fun n => by simp [h_orthogonal_nilpotent_2, n.2])
    have h2 : loc_action B.g⁻¹ Z' h_orthogonal_nilpotent_2 = loc_action B.g⁻¹ Z' ω' := left_kernel_of_one_minus_eps (fun n hn => by
      by_cases hnI : n ∈ B.I
      · simp [h_orthogonal_nilpotent_2, hnI]
      · simp only [h_orthogonal_nilpotent_2, hnI, if_false]
        exact hω n (by simp [hn, hnI]))
    rw [← h1, h2]
  have hu₁ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 B.I (B.g⁻¹ • h.W.F a) := (hu.smul B.g⁻¹).indep_implies_determined not_indep_x
  have hx₁ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).indep_implies_determined h_depends_on_nonzero
  have hF : B.g⁻¹ • h.W.F a = h.W.F (a.move (B.g⁻¹).1) := by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ _ ha]
  rw [hF] at hu₁
  have x_ne_zero_x : (B.g⁻¹ • x).step_mean = 0 := by rw [(group_action_preserves_components (W := h.W) B.g⁻¹ x).2, hx0]
  have hb := bilinear_form_nonpositive_disjoint hI p Finset.disjoint_sdiff (ha.move (show is_renaming_perm (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ x_ne_zero_x
  rw [← hF, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, equivariant_group_action_distance.equivariant_linear_map h p B.g⁻¹ x,
    equivariant_group_action_distance.S_b_invariant h p B.g⁻¹ (h.W.F a) ((h.pair_equiv_fin_mul p).base_point x)] at hb
  exact hb

end additive_combinatorics_sieve.Field.field_galois_approximation
