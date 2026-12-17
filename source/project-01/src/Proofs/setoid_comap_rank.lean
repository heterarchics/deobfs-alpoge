module

public import Proofs.bit_decode_coordinate
public import Proofs.tree_distance_bound

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.approximation_probability_convergence
open path_2 holomorphic_function
set_option warn.classDefReducibility false

section effective_bounded_finiteness
variable {N N' : Type} [class_with_size_at_least_two N] [DecidableEq N] [class_with_size_at_least_two N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : path_2 N} {A A' : coordinate_function_space N' → coordinate_function_space N}

def setoid_comap_def (A : coordinate_function_space N' → coordinate_function_space N) (x : path_2 N) : path_2 N' := step_indicator_diff_orthogonal_pair_lattice_steps fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem sub_comap_mono (A : coordinate_function_space N' → coordinate_function_space N) : Monotone (Setoid.comap A : tree_node_tree_pullback_submodule N → tree_node_tree_pullback_submodule N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem comap_preserves_properties (h : x.is_valid_path I) (hA : submodule_family_from_aux J ≤ Setoid.comap A (submodule_family_from_aux I)) :
    (setoid_comap_def A x).chain_of_boxes ∧ (setoid_comap_def A x).is_valid_path J := by
  refine extend_by_zero_preserves_properties ((sub_comap_mono A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (sub_comap_mono A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem fin_enum_inverse (I : Finset N) (b : (n : I) → Fin (class_with_size_at_least_two.size (n : N))) :
    (fun n : I => embedding_difference_extension I b n) = b := funext fun n => dite_eq_left n.2

theorem fin_enum_iff_eq {ω : coordinate_function_space N} {b : (n : I) → Fin (class_with_size_at_least_two.size (n : N))} :
    submodule_family_from_aux I ω (embedding_difference_extension I b) ↔ (fun n : I => ω n) = b := by
  rw [submodule_family_from_aux, Setoid.ker_def, fin_enum_inverse]

theorem fin_enum_roundtrip (I : Finset N) (ω : coordinate_function_space N) : submodule_family_from_aux I ω (embedding_difference_extension I fun n => ω n) :=
  fin_enum_iff_eq.2 rfl

omit [DecidableEq N] in
theorem comap_rank_formula (J : Finset N') (A : coordinate_function_space N' → coordinate_function_space N) (Y : tree_node_tree_pullback_submodule N) :
    zero_adjoined_range J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (embedding_difference_extension J a)) := by
  rw [eq_quotient_sum]
  exact entropy_eq_of_bijection_on_fibers fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem comap_rank_intersection_formula (J : Finset N') (A A' : coordinate_function_space N' → coordinate_function_space N) (Y : tree_node_tree_pullback_submodule N) :
    zero_adjoined_range J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - zero_adjoined_range J (Setoid.comap A' Y) =
      conditional_entropy_finite_probability_entropy (fun a => Quotient.mk Y (A (embedding_difference_extension J a))) fun a => Quotient.mk Y (A' (embedding_difference_extension J a)) := by
  rw [conditional_entropy_finite_probability_entropy, comap_rank_formula J A', eq_quotient_sum]
  congr 1
  refine entropy_eq_of_bijection_on_fibers fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem approx_disagreement_continuity (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : coordinate_function_space N' → coordinate_function_space N) (Y : tree_node_tree_pullback_submodule N), Y.is_pull_family I → approx_probability J (fun ω => ¬ submodule_family_from_aux I (A ω) (A' ω)) ≤ δ →
      distance_p1X_2L J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := entropy_continuity_finite (Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have pair_of_fin2 : ∀ A A' : coordinate_function_space N' → coordinate_function_space N, approx_probability J (fun ω => ¬ submodule_family_from_aux I (A ω) (A' ω)) ≤ δ →
      √(zero_adjoined_range J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - zero_adjoined_range J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, comap_rank_intersection_formula]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (embedding_difference_extension I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (fin_enum_roundtrip I _))).symm⟩)
      ((prob_mono_modular_update_probability fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := pair_of_fin2 A A' hp
  have h₂ := pair_of_fin2 A' A ((prob_mono_modular_update_probability fun a ne e => ne ((submodule_family_from_aux I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [distance_p1X_2L]
  linarith

theorem kernel_lipschitz (m : mass_distribution_structure_entropy_decomposition_determinant_3 N') (h : x.is_valid_path I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : coordinate_function_space N' → coordinate_function_space N), submodule_family_from_aux J ≤ Setoid.comap A (submodule_family_from_aux I) → submodule_family_from_aux J ≤ Setoid.comap A' (submodule_family_from_aux I) →
      approx_probability J (fun ω => ¬ submodule_family_from_aux I (A ω) (A' ω)) ≤ δ → dist (m.F (setoid_comap_def A x)) (m.F (setoid_comap_def A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := approx_disagreement_continuity (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine dist_le_tail_bound m (comap_preserves_properties h hA).1 (comap_preserves_properties h hA').1 (comap_preserves_properties h hA).2 (comap_preserves_properties h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [setoid_comap_def, setoid_comap_def, extend_by_zero_positive_eq _ (pos.trans ht), extend_by_zero_positive_eq _ (pos.trans ht), this]
    rfl
  · rw [setoid_comap_def, setoid_comap_def, extend_by_zero_positive_eq _ ht, extend_by_zero_positive_eq _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem move_compose_equiv (A : coordinate_function_space N' → coordinate_function_space N) (g : Equiv.Perm (coordinate_function_space N')) (x : path_2 N) :
    (setoid_comap_def A x).move g = setoid_comap_def (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [path_2.move, setoid_comap_def, step_indicator_diff_orthogonal_pair_lattice_steps, ht, ite_true]
    exact (theta_non_degenerate.move_order_equiv g).map_bot
  · rw [path_2.move, setoid_comap_def, setoid_comap_def, extend_by_zero_positive_eq _ ht, extend_by_zero_positive_eq _ ht]; rfl

theorem comap_entropy_bound (J : Finset N') (A : coordinate_function_space N' → coordinate_function_space N) {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) :
    zero_adjoined_range J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : N)))) := by
  rw [comap_rank_formula]
  refine (entropy_le_of_deterministic_map (Z := fun a (n : I) => A (embedding_difference_extension J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact entropy_bounded_by_log_card _

theorem inner_product_integral_formula_approximation_probability_convergence (hx : x.chain_of_boxes) (h : x.is_valid_path I) {x' : path_2 N} (hx' : x'.chain_of_boxes) (h' : x'.is_valid_path I) {L : ℝ}
    (hL : ∀ t, 0 < t → zero_adjoined_range I (x t) ≤ L) :
    step_repr_inner_product_formula I x x' = ∫ r in Set.Ioc 0 L, sSup (gen_set_at_j I x r) * sSup (gen_set_at_j I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → zero_adjoined_range I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (gen_set_at_j I x r) * sSup (gen_set_at_j I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (gen_set_at_j I x r) * sSup (gen_set_at_j I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : gen_set_at_j I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => entropy_antitone_in_partition I (h.pos t ht), step_repr_inner_product_formula,
    intervalIntegral.integral_of_le (nonneg_ultrafilter_limit_functionals_2 _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [eq_sSup_level_set hx h hr.1, eq_sSup_level_set hx' h' hr.1]

theorem sup_level_set_antitone (h : x.is_valid_path I) : AntitoneOn (fun r => sSup (gen_set_at_j I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (level_set_bdd_above h hr) ⟨ht.1, le.trans ht.2⟩) (level_set_sup_nonneg r)

theorem sup_level_set_bound_by_top (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (gen_set_at_j I x r) ≤ T := Real.sSup_le (fun _ ht => level_set_bounded_by_top_time h hT hr ht) h₀

theorem renaming_disagreement_bound (A : coordinate_function_space N' → coordinate_function_space N) (hA' : submodule_family_from_aux J ≤ Setoid.comap A' (submodule_family_from_aux I)) :
    ∃ h, Renaming h J ∧ approx_probability J (fun ω => ¬ submodule_family_from_aux I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (class_with_size_at_least_two.size (n : N)), |probability_x (fun a => (fun n : I => A (embedding_difference_extension J a) n) = b) -
        probability_x fun a => (fun n : I => A' (embedding_difference_extension J a) n) = b| := by
  obtain ⟨e, he⟩ := prob_permutation_discrepancy_bound (fun a (n : I) => A (embedding_difference_extension J a) n) fun a (n : I) => A' (embedding_difference_extension J a) n
  obtain ⟨h, multi_poly_index_map, hh⟩ := renaming_exists_move J e
  have key : ∀ a, ¬ submodule_family_from_aux I (A (embedding_difference_extension J a)) (A' (h (embedding_difference_extension J a))) →
      (fun n : I => A' (embedding_difference_extension J (e a)) n) ≠ fun n : I => A (embedding_difference_extension J a) n := fun a ne eq => by
    have h₁ : submodule_family_from_aux J (h (embedding_difference_extension J a)) (embedding_difference_extension J (e a)) :=
      fin_enum_iff_eq.2 (funext fun n => by rw [hh, fin_enum_inverse])
    have h₂ : submodule_family_from_aux I (A' (embedding_difference_extension J (e a))) (A (embedding_difference_extension J a)) := eq
    exact ne ((submodule_family_from_aux I).symm ((submodule_family_from_aux I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, multi_poly_index_map.inv_2, (prob_mono_modular_update_probability key).trans he⟩
end effective_bounded_finiteness

variable {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_2 pair_index_type_entropy_decomposition_determinant}

theorem pull_equals_approx (k : ℕ) (x : path_2 pair_index_type_entropy_decomposition_determinant) : x.pull k = setoid_comap_def (pair_index_type_entropy_decomposition_determinant.approx k) x := rfl

theorem pull_preserves_properties_admissible_path_inner_product (k : ℕ) (h : x.is_valid_path I) : (x.pull k).chain_of_boxes ∧ (x.pull k).is_valid_path (pair_index_type_entropy_decomposition_determinant.function_from_p k I) :=
  comap_preserves_properties h (approx_set_le_comap_measure subset_rfl)

theorem approx_fiber_convergence (I : Finset pair_index_type_entropy_decomposition_determinant) (b : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    Tendsto (fun k => probability_x fun a => (fun n : I => pair_index_type_entropy_decomposition_determinant.approx k (embedding_difference_extension (pair_index_type_entropy_decomposition_determinant.function_from_p k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))) :=
  (approx_joint_tends_to_uniform I (embedding_difference_extension I b)).congr fun _ => prob_congr_modular_update_probability_2 fun _ => fin_enum_iff_eq

theorem renamed_approx_fiber_convergence {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : Renaming g I)
    (b : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    Tendsto (fun k => probability_x fun a => (fun n : I => g.symm (pair_index_type_entropy_decomposition_determinant.approx k (embedding_difference_extension (pair_index_type_entropy_decomposition_determinant.function_from_p k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))) := by
  refine (approx_joint_tends_to_uniform I (g (embedding_difference_extension I b))).congr fun k => prob_congr_modular_update_probability_2 fun a => .trans ?_ fin_enum_iff_eq
  exact ⟨fun e => by simpa using hg.inv_2.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem comap_entropy_convergence {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (hY : Y.is_pull_family I) :
    Tendsto (fun k => zero_adjoined_range (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) Y)) atTop (𝓝 (zero_adjoined_range I Y)) := by
  rw [eq_quotient_sum I Y]
  refine (entropy_tendsto_uniform _ (approx_fiber_convergence I) fun b => Quotient.mk Y (embedding_difference_extension I b)).congr fun k => ?_
  rw [comap_rank_formula]
  congr 1
  exact funext fun a => (Quotient.sound (hY (fin_enum_roundtrip I _))).symm

theorem level_set_eventual_stability (h : x.is_valid_path I) {r : ℝ} (hr : r ∉ zero_adjoined_range I '' Set.range x) :
    ∀ᶠ k in atTop, gen_set_at_j (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) r = gen_set_at_j I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, tree_node_tree_pullback_submodule.is_pull_family Y I →
      (r ≤ zero_adjoined_range (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) Y) ↔ r ≤ zero_adjoined_range I Y) := fun Y hY => by
    by_cases on : tree_node_tree_pullback_submodule.is_pull_family Y I
    · rcases lt_or_gt_of_ne (show r ≠ zero_adjoined_range I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((comap_entropy_convergence on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((comap_entropy_convergence on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k h_valid_index => absurd h_valid_index on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pull_equals_approx, setoid_comap_def, extend_by_zero_positive_eq _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem exists_Top_element (h : x.is_valid_path I) (h' : x'.is_valid_path I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem relation_tendsto_limit (hx : x.chain_of_boxes) (hx' : x'.chain_of_boxes) (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    Tendsto (fun k => step_repr_inner_product_formula (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k)) atTop (𝓝 (step_repr_inner_product_formula I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))
  obtain ⟨T, hT, top, top'⟩ := exists_Top_element h h'
  have bound : ∀ {y : path_2 pair_index_type_entropy_decomposition_determinant}, y.is_valid_path I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (gen_set_at_j (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (level_set_sup_nonneg r)]
    exact sup_level_set_bound_by_top (pull_preserves_properties_admissible_path_inner_product k hy).2.mono hT.le (by rw [pull_equals_approx, setoid_comap_def, extend_by_zero_positive_eq _ hT, e]; rfl) hr
  have image_measurable_set : ∀ {y : path_2 pair_index_type_entropy_decomposition_determinant}, y.is_valid_path I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (gen_set_at_j (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((sup_level_set_antitone (pull_preserves_properties_admissible_path_inner_product k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [inner_product_integral_formula_approximation_probability_convergence (L := L) hx h hx' h' fun t ht => comap_entropy_bound I id (h.pos t ht)]
  simp only [fun k => inner_product_integral_formula_approximation_probability_convergence (L := L) (pull_preserves_properties_admissible_path_inner_product k h).1 (pull_preserves_properties_admissible_path_inner_product k h).2 (pull_preserves_properties_admissible_path_inner_product k h').1
    (pull_preserves_properties_admissible_path_inner_product k h').2 fun t ht => by rw [pull_equals_approx, setoid_comap_def, extend_by_zero_positive_eq _ ht]; exact comap_entropy_bound _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (image_measurable_set h k).mul (image_measurable_set h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (zero_adjoined_range I)).union (h'.finite.image (zero_adjoined_range I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [level_set_eventual_stability h hr.1, level_set_eventual_stability h' hr.2] with k e e'
    rw [e, e']

theorem exists_renaming_sequence_tending_to_zero {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (coordinate_function_space Nat_index_type), (∀ k, Renaming (h k) (pair_index_type_entropy_decomposition_determinant.function_from_p k I)) ∧
      Tendsto (fun k => approx_probability (pair_index_type_entropy_decomposition_determinant.function_from_p k I) fun ω =>
        ¬ submodule_family_from_aux I (g.symm (pair_index_type_entropy_decomposition_determinant.approx k ω)) (pair_index_type_entropy_decomposition_determinant.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h multi_poly_index_map le using fun k => renaming_disagreement_bound (g.symm ∘ pair_index_type_entropy_decomposition_determinant.approx k)
    (approx_set_le_comap_measure (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((renamed_approx_fiber_convergence hg b).sub (approx_fiber_convergence I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, multi_poly_index_map, squeeze_zero (fun k => density_nonneg_equidistribution_zeta_properties_2 _) le lim⟩

end entropy_decomposition_determinant.approximation_probability_convergence
