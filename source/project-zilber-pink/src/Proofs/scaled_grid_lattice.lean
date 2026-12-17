module

public import Proofs.coeff_map_zmod_lift

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (set_properties)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (depends_on_projection rename_involutive)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (mono)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (pythagorean_set_decomposition le_constant_map)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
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

namespace scaled_grid_lattice

theorem inverse_composition_identity_scaled_grid_lattice (g : transfer_structure_congruence p j) (i : ℕ) :
    loc_action (t_pow_r_eq _ even_embedding g)⁻¹ (lift_to_zmod_p_pow (apply_group_element_at_index g i)) = submodule_finite_support_basis (p ^ (j + 1)) (even_embedding i) := by
  have h := independent_family_measure.rename_involutive (t_pow_r_eq (p ^ (j + 1)) even_embedding g)⁻¹ (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j))
  rw [inv_inv, renaming_hom_eval even_embedding two_le_p_pow_succ_scaled_grid_lattice_3] at h
  exact h.trans (eval_single_probabilistic_independence_bounds even_embedding i)

theorem single_coordinate_is_good (g : transfer_structure_congruence p j) (i : ℕ) : proper_analytic_action_data (lift_to_zmod_p_pow (apply_group_element_at_index g i)) := conditional_lift_independence.composed_map_independence g i

theorem membership_implies_property_scaled_grid_lattice {g : transfer_structure_congruence p j} {i : ℕ} {y : W.M.F} (hy : stabilizer_of_coloring (lift_to_zmod_p_pow (apply_group_element_at_index g i)) y) :
    (mk_pair_via_embedding even_embedding g i).is_pull_family y := by
  have h := hy.smul (t_pow_r_eq (p ^ (j + 1)) even_embedding g)⁻¹
  rw [inverse_composition_identity_scaled_grid_lattice] at h
  exact h.indep_implies_determined (I := {trace_JAJA (p ^ (j + 1)) (even_embedding i)}) fun x y e => by
    simp only [submodule_finite_support_basis]; rw [e _ (by simp)]

theorem image_membership_iff_scaled_grid_lattice {q i : ℕ} {s : Finset ℕ} :
    trace_JAJA q (even_embedding i) ∈ s.image (fun l => trace_JAJA q (even_embedding l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← even_embedding.injective (congrArg Prod.snd e : even_embedding l = even_embedding i)]

theorem mem_iff_exists_lt {q n i : ℕ} : trace_JAJA q (even_embedding i) ∈ character_set_range q even_embedding n ↔ i < n := by
  rw [character_set_range, image_membership_iff_scaled_grid_lattice, Finset.mem_range]

theorem trunc_support_in_large_set {g : transfer_structure_congruence p j} {i n : ℕ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g n) (hi : i < n) {y : W.M.F}
    (hy : (mk_pair_via_embedding even_embedding g i).is_pull_family y) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding n) y := by
  have h := (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.mono hy (Finset.singleton_subset_iff.2 (mem_iff_exists_lt.2 hi))).renaming
    (renaming_hom_preserves_renaming even_embedding two_le_p_pow_succ_scaled_grid_lattice_3 hg)
  simpa only [mk_pair_via_embedding, smul_inv_smul] using h

theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  independent_family_measure.depends_on_projection I

variable [W.IsDense]

private theorem eval_agrees_on_base_point {q l : ℕ} (hq : 2 ≤ q) {ω ω' : saturation_set} (h : submodule_finite_support_basis q l ω = submodule_finite_support_basis q l ω') :
    ω (trace_JAJA q l) = ω' (trace_JAJA q l) := by
  have hs : class_with_size_at_least_two.size (trace_JAJA q l) = q := by simp [trace_JAJA, class_with_size_at_least_two.size]; omega
  have := congrArg ZMod.val h
  simp only [submodule_finite_support_basis] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem equivalence_class_membership {g : transfer_structure_congruence p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : stabilizer_of_coloring (fun ω α => lift_to_zmod_p_pow (apply_group_element_at_index g (ι α)) ω) y) : (mk_pair_via_embedding even_embedding g i).bounded_prime_predicate W y := by
  classical
  refine ((hy.smul (t_pow_r_eq (p ^ (j + 1)) even_embedding g)⁻¹).indep_implies_determined
    (I := Finset.univ.image fun α => trace_JAJA (p ^ (j + 1)) (even_embedding (ι α)))
    fun x x' e => funext fun α => ?_).identity_lift_in_equivalence_class
    (Finset.disjoint_singleton_left.2 ?_)
  · show loc_action _ (lift_to_zmod_p_pow (apply_group_element_at_index g (ι α))) x = loc_action _ (lift_to_zmod_p_pow (apply_group_element_at_index g (ι α))) x'
    rw [inverse_composition_identity_scaled_grid_lattice]; simp only [submodule_finite_support_basis]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (even_embedding.injective (congrArg Prod.snd e))

theorem single_support_orthogonal_to_truncation {g : transfer_structure_congruence p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : stabilizer_of_coloring (lift_to_zmod_p_pow (apply_group_element_at_index g l)) y) :
    (mk_pair_via_embedding even_embedding g i).bounded_prime_predicate W y :=
  equivalence_class_membership (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem level_set_orthogonal_to_truncation {g : transfer_structure_congruence p j} {i : ℕ} (hg : ∀ l < i, apply_group_element_at_index g l = single_finsupp_probabilistic_independence_bounds l) {y : W.M.F}
    (hy : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding i)) y) : (mk_pair_via_embedding even_embedding g i).bounded_prime_predicate W y := by
  refine equivalence_class_membership (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, eval_single_probabilistic_independence_bounds even_embedding l] at this
  exact eval_agrees_on_base_point two_le_p_pow_succ_scaled_grid_lattice_3 this

theorem disjoint_set_orthogonal_to_truncation {g : transfer_structure_congruence p j} {i n : ℕ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g n) (hi : i < n) {I : Finset pair_index_type_entropy_decomposition_determinant}
    (hI : Disjoint (character_set_range (p ^ (j + 1)) even_embedding n) I) {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    (mk_pair_via_embedding even_embedding g i).bounded_prime_predicate W y := by
  have e : (t_pow_r_eq (p ^ (j + 1)) even_embedding g)⁻¹ • y = y := hy _ _ (renaming_hom_preserves_renaming even_embedding two_le_p_pow_succ_scaled_grid_lattice_3 hg).action_preserves_membership hI.symm
  show all_steps_in_complement_family W {trace_JAJA _ _} ((t_pow_r_eq _ even_embedding g)⁻¹ • y)
  rw [e]
  exact hy.identity_lift_in_equivalence_class (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (mem_iff_exists_lt.2 hi)))

theorem norm_addition_invariance {B : partition_block} {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.bounded_prime_predicate W y)
    (hu : B.bounded_prime_predicate W u) : fin_sum_inclusion (x ⊞₂ y) u = fin_sum_inclusion y u := by
  have hK : convex_cone_with_addition (Set.range fun c : ℝ≥0 => c • x) := ⟨⟨0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (op_smul_add a b x).symm⟩⟩
  have := (pythagorean_set_decomposition hK (fun z ⟨c, e⟩ => e ▸ ⟨fun q hq => by
      rw [inner_smul_left_nnreal]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (bounded_fixed_set_nonempty_closed B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 x⟩ hy hu).2.1
  rwa [midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add] at this

theorem existence_of_flat_representative (g : transfer_structure_congruence p j) (s : Finset ℕ) {x : ℕ → W.M.F}
    (hx : ∀ l, is_nonpositive_on_special_set (x l) ∧ stabilizer_of_coloring (lift_to_zmod_p_pow (apply_group_element_at_index g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, cone_indep_bounds, hx', -⟩ := exists_normed_set_containing_family (σ := s) (Z := fun α => lift_to_zmod_p_pow (apply_group_element_at_index g α))
    (indep_pi_iff.1 (independent_family_from_embedding_probabilistic_independence_bounds_3 g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, cone_indep_bounds, fun l hl => hx' ⟨l, hl⟩⟩

theorem finite_sum_decomposition_scaled_grid_lattice_3 (g : transfer_structure_congruence p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, is_nonpositive_on_special_set (x l) ∧ stabilizer_of_coloring (lift_to_zmod_p_pow (apply_group_element_at_index g l)) (x l)) : span_of_finset_pairwise s x = x i ⊞₂ span_of_finset_pairwise (s.erase i) x := by
  classical
  obtain ⟨𝒦, cone_indep_bounds, hK⟩ := existence_of_flat_representative g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact weighted_avg_insert_decompose cone_indep_bounds (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem finite_sum_congruence_scaled_grid_lattice_3 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    span_of_finset_pairwise s x = span_of_finset_pairwise s y := conditional_lift_independence.finite_sum_congruence_scaled_grid_lattice_3 e

theorem exists_disjoint_complement_level_set {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) {n : ℕ} (hn : vanishes_on_low_degree_basis p n φ) :
    ∃ I, Disjoint (character_set_range (p ^ (j + 1)) even_embedding n) I ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (eventually_vanishing_lift D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := conditional_lift_independence.good_map_kernel_decomposition (j := j) hφ
  refine ⟨t.image fun i => trace_JAJA (p ^ (j + 1)) (even_embedding i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (support_and_finset_coverage h hG hφ).2 t fun m hm => not_not.1 fun kernel_nonzero => hm ((ht m).2 kernel_nonzero)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (image_membership_iff_scaled_grid_lattice.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)

include h hG

theorem G_satisfies_property : eqv_and_measurable_structure (G.up (j + 1)) := (good_function_structure_probabilistic_independence_bounds.G_up_properties h hG (Nat.le_succ j)).1

theorem up_embedded_null_and_separated {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    is_nonpositive_on_special_set (G.up (j + 1) (lift_to_zmod_p_pow a)) ∧ stabilizer_of_coloring (lift_to_zmod_p_pow a) (G.up (j + 1) (lift_to_zmod_p_pow a)) :=
  ⟨(G_satisfies_property h hG).valid_implies_well_formed _ (nonzero_implies_independent ha),
    fun g hg => ((G_satisfies_property h hG).eqv g _ (nonzero_implies_independent ha)).trans (by rw [hg])⟩

theorem G_embedded_null_and_separated {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) : is_nonpositive_on_special_set (lift_one_plus G (lift_to_zmod_p_pow a)) ∧ stabilizer_of_coloring (lift_to_zmod_p_pow a) (lift_one_plus G (lift_to_zmod_p_pow a)) :=
  have d := conditional_lift_independence.satisfies_relation h hG (nonzero_implies_independent ha); ⟨d.valid_implies_well_formed, d.fix⟩

theorem D_eta_l_embedded_null_and_separated {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    is_nonpositive_on_special_set (has_relatively_compact_range D η l j (lift_to_zmod_p_pow a)) ∧ stabilizer_of_coloring (lift_to_zmod_p_pow a) (has_relatively_compact_range D η l j (lift_to_zmod_p_pow a)) :=
  conditional_lift_independence.exists_good_element_independent_family_triangular_decomposition h hG (nonzero_implies_independent ha)

theorem up_embedded_norm_squared {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) : p_adic_norm_formula (G.up (j + 1) (lift_to_zmod_p_pow a)) ^ 2 = j * log_ratio_expr η :=
  good_function_structure_probabilistic_independence_bounds.norm_sq_of_G_eq_j_times_v h hG ((nonzero_implies_independent ha).comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j)))

theorem filter_membership_erase_index (g : transfer_structure_congruence p j) (i : ℕ) (s : Finset ℕ) : (mk_pair_via_embedding even_embedding g i).bounded_prime_predicate W (lift_to_module_element G g (s.erase i)) :=
  (partition_block.set_properties _).1.span_of_finset_pairwise fun l hl =>
    single_support_orthogonal_to_truncation (Finset.ne_of_mem_erase hl) (up_embedded_null_and_separated h hG (endo_coeff_nonzero g l)).2

theorem eventually_decomposition_erase (g : transfer_structure_congruence p j) (i : ℕ) : ∀ᶠ n in atTop,
    mf_truncation G n = G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ lift_to_module_element G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_coincides_with_range_span h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, lift_to_module_element, lift_to_module_element, finite_sum_decomposition_scaled_grid_lattice_3 g (Finset.mem_range.2 hi) fun l => up_embedded_null_and_separated h hG (endo_coeff_nonzero g l)]

theorem eventually_span_decomposition_erase (g : transfer_structure_congruence p j) (i : ℕ) :
    ∀ᶠ n in atTop, select_good_mf G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i)}) n =
      lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ lift_to_module_element G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [equals_probabilistic_independence_bounds_3 h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, modify_mf_on_subset,
    finite_sum_decomposition_scaled_grid_lattice_3 g hi' fun l => by
      split_ifs
      exacts [G_embedded_null_and_separated h hG (endo_coeff_nonzero g l), up_embedded_null_and_separated h hG (endo_coeff_nonzero g l)], lift_to_module_element]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (finite_sum_congruence_scaled_grid_lattice_3 fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem eventually_evaluation_agreement {g : transfer_structure_congruence p j} {i : ℕ} {u : W.M.F} (hu : (mk_pair_via_embedding even_embedding g i).bounded_prime_predicate W u) : ∀ᶠ n in atTop,
    fin_sum_inclusion (select_good_mf G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i)}) n) u = fin_sum_inclusion (mf_truncation G n) u ∧
    fin_sum_inclusion (lift_to_module_element G g ((Finset.range n).erase i)) u = fin_sum_inclusion (mf_truncation G n) u := by
  filter_upwards [eventually_decomposition_erase h hG g i, eventually_span_decomposition_erase h hG g i] with n hV hz
  have hr := filter_membership_erase_index h hG g i (Finset.range n)
  have hG' := up_embedded_null_and_separated h hG (endo_coeff_nonzero g i)
  have hf := G_embedded_null_and_separated h hG (endo_coeff_nonzero g i)
  rw [hz, hV, norm_addition_invariance hG'.1 (membership_implies_property_scaled_grid_lattice hG'.2) hr hu, norm_addition_invariance hf.1 (membership_implies_property_scaled_grid_lattice hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem eventually_linear_form_value {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) {x : divisibility_structure W (j + 1)} (hx : Eqv x) (hle : Le x (gamma_condition W))
    (hip : ∀ L, proper_analytic_action_data L → fin_sum_inclusion (x L) (G.up (j + 1) L) = j * log_ratio_expr η) :
    ∀ᶠ n in atTop, fin_sum_inclusion (mf_truncation G n) (x (lift_to_zmod_p_pow a)) = j * log_ratio_expr η := by
  obtain ⟨g, rfl⟩ := exists_polynomial_evaluating_to_element ha
  have hU := single_weight_in_box h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, eventually_energy_of_canonical_lift h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem eventually_direct_sum_value {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    ∀ᶠ n in atTop, fin_sum_inclusion (mf_truncation G n) (lift_one_plus G (lift_to_zmod_p_pow a)) = j * log_ratio_expr η :=
  eventually_linear_form_value h hG ha (good_function_structure_probabilistic_independence_bounds.transform_G_has_property h hG).eqv (good_function_structure_probabilistic_independence_bounds.gauss_sum_le_W_bound h hG) fun _ hL => (good_function_structure_probabilistic_independence_bounds.gauss_sum_mixed_properties h hG hL).1

theorem eventually_value {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    ∀ᶠ n in atTop, fin_sum_inclusion (mf_truncation G n) (gamma_condition W (lift_to_zmod_p_pow a)) = j * log_ratio_expr η :=
  eventually_linear_form_value h hG ha W_is_equiv le_constant_map (good_function_structure_probabilistic_independence_bounds.G_up_properties h hG (Nat.le_succ j)).2.2.2.2.1

theorem eventually_up_value {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    ∀ᶠ n in atTop, fin_sum_inclusion (mf_truncation G n) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * log_ratio_expr η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← bottom_equals h hG (d := n)]
  exact pairing_up_lift_eq_j_times_eta h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem self_evaluation_formula (n : ℕ) : fin_sum_inclusion (mf_truncation G n) (mf_truncation G n) = n * (j * log_ratio_expr η) := by
  have := (pairing_and_lattice_formula h hG (cartan_matrix_condition := ⊥) (h_cartan_matrix := ⊥) (d := n) bot_le bot_le).1
  rwa [bottom_equals h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem submodule_evaluation_formula {cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)} {n : ℕ} (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p n) :
    fin_sum_inclusion (mf_truncation G n) (select_good_mf G cartan_matrix_condition n) = n * (j * log_ratio_expr η) := by
  have := (pairing_and_lattice_formula h hG (cartan_matrix_condition := ⊥) (h_cartan_matrix := cartan_matrix_condition) bot_le hB).1
  rwa [bottom_equals h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem span_discriminant_formula {d : finsupp_zmod_p p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ local_data_structure_p_adic_valuation_galois_2 p n) :
    p_adic_norm_formula (select_good_mf G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * log_ratio_expr η) + Real.log p := by
  have e := (pairing_and_lattice_formula h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, norm_sq_eq_sq_norm]

theorem property_span (d : finsupp_zmod_p p) : good_sequence_properties (mf_truncation G) (select_good_mf G (Submodule.span (ZMod p) {d})) := by
  refine monotone_submodule_construction h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end scaled_grid_lattice

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
