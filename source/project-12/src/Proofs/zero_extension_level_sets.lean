module

public import Proofs.empty_module_13
public import Proofs.index_agreement_congruence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace entropy_decomposition_determinant.approximation_probability_convergence
open normed_smul_metric_space path_x
set_option warn.classDefReducibility false

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x y w : path_x N}

omit [DecidableEq N] in
theorem restriction_eq_on_I (h : x.is_valid_path I) {t : ℝ} (ht : 0 < t) : x.mv_to_adjoin I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem extension_is_bot_for_nonpositive (hx : x.shift_admissible_point) {t : ℝ} (ht : t ≤ 0) : x.mv_to_adjoin I t = setoid_ker_on_subset I := by
  rw [path_x.mv_to_adjoin, hx.2 t ht, bot_sup_eq]

theorem agreement_relations_complementary (I : Finset N) : setoid_ker_on_subset I ⊓ sqrt_2 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then nonzero_eval_subtype.agrees_on_finset_iff.1 e.1 n hn else nonzero_eval_subtype.agree_off_iff.1 e.2 n hn

def step_indicator_diff_orthogonal_pair_lattice_steps (φ : ℝ → tree_node_tree_pullback_submodule N) : path_x N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem extend_by_zero_positive_eq (φ : ℝ → tree_node_tree_pullback_submodule N) {t : ℝ} (ht : 0 < t) : step_indicator_diff_orthogonal_pair_lattice_steps φ t = φ t := ite_eq_right ht.not_ge

theorem extend_by_zero_preserves_properties {φ : ℝ → tree_node_tree_pullback_submodule N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).is_pull_family I) : (step_indicator_diff_orthogonal_pair_lattice_steps φ).shift_admissible_point ∧ (step_indicator_diff_orthogonal_pair_lattice_steps φ).is_valid_path I := by
  have neg : ∀ t ≤ 0, step_indicator_diff_orthogonal_pair_lattice_steps φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (step_indicator_diff_orthogonal_pair_lattice_steps φ).is_valid_path I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [extend_by_zero_positive_eq φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [extend_by_zero_positive_eq φ hs, extend_by_zero_positive_eq φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (extend_by_zero_positive_eq φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [extend_by_zero_positive_eq φ ht, extend_by_zero_positive_eq φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [extend_by_zero_positive_eq φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [path_x.mv_to_adjoin, neg t ht, bot_sup_eq, agreement_relations_complementary]

def gen_set_at_j (I : Finset N) (x : path_x N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ entropy_entropy_decomposition_determinant I (x t)}

theorem level_set_bounded_by_top_time (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ gen_set_at_j I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, entropy_of_top_partition_zero] at h₂
  exact absurd hr h₂.not_gt

theorem level_set_bdd_above (h : x.is_valid_path I) {r : ℝ} (hr : 0 < r) : BddAbove (gen_set_at_j I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => level_set_bounded_by_top_time h.mono hT hr ht⟩

theorem level_set_sup_nonneg (r : ℝ) : 0 ≤ sSup (gen_set_at_j I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem eq_sSup_level_set (hx : x.shift_admissible_point) (h : x.is_valid_path I) {r : ℝ} (hr : 0 < r) : x.step_three I r = sSup (gen_set_at_j I x r) := by
  rw [path_x.step_three]
  rcases le_or_gt r (entropy_entropy_decomposition_determinant I (setoid_ker_on_subset I)) with hle | hgt
  · have h_set_eq_singleton : {t | r ≤ entropy_entropy_decomposition_determinant I (x.mv_to_adjoin I t)} = Set.Iic 0 ∪ gen_set_at_j I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [extension_is_bot_for_nonpositive hx ht, hle, ht]
      · simp [restriction_eq_on_I h ht, gen_set_at_j, ht]
    rw [h_set_eq_singleton]
    rcases (gen_set_at_j I x r).eq_empty_or_nonempty with he | kernel_nonzero_3
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (level_set_bdd_above h hr) kernel_nonzero_3, csSup_Iic]
      exact max_eq_right (level_set_sup_nonneg r)
  · congr 1
    ext t
    have h₁ : entropy_entropy_decomposition_determinant I (x.mv_to_adjoin I t) < r := (entropy_antitone_in_partition I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [restriction_eq_on_I h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem scales_linearly (x : path_x N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.loc_scale ξ).step_three I r = ξ * x.step_three I r := by
  rw [path_x.step_three, path_x.step_three, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem F_additive_on_pairwise_related (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hw : w.shift_admissible_point) (hx : x.shift_admissible_point) (hy : y.shift_admissible_point) (slice_by_bool : comparable_admissible_path_inner_product I w x)
    (weight_value_nonzero_at : comparable_admissible_path_inner_product I w y) (image_of_X_in_quotient : comparable_admissible_path_inner_product I x y)
    (h : ∀ r, 0 < r → w.step_three I r = x.step_three I r + y.step_three I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 m.mass is_closed_entropy_decomposition_determinant_2 m.normal
  have key : ∀ {x y : path_x N}, x.shift_admissible_point → y.shift_admissible_point → comparable_admissible_path_inner_product I w x → comparable_admissible_path_inner_product I x y →
      (∀ r, 0 < r → w.step_three I r = x.step_three I r + y.step_three I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy slice_by_bool image_of_X_in_quotient h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have between_points_inequality := (slice_by_bool.loc_scale one_pos two_pos).1
    rw [path_x.scalar_one_action_id] at between_points_inequality
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (is_closed_entropy_decomposition_determinant_2.scale hx two_pos) between_points_inequality).2.1,
      (two I _ _ hx hy image_of_X_in_quotient).2.1, distance_x, distance_x]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (nonneg_ultrafilter_limit_functionals_2 _ _)] at hr
    rw [scales_linearly x two_pos, h r hr.1]
    push_cast
    ring
  refine normed_smul_metric_space.midpoint_characterization_entropy_decomposition_determinant_2 (key hx hy slice_by_bool image_of_X_in_quotient h) ?_
  rw [key hy hx weight_value_nonzero_at image_of_X_in_quotient.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem monotone_w_reindexing_order (hw : Monotone w) (hx : x.shift_admissible_point) (hy : y.shift_admissible_point) (h_valid_path : x.is_valid_path I) (h_y_valid_path : y.is_valid_path I)
    (scaled_card_term : ∀ t, 0 < t → ∃ s, x t = w s) (linearized_direction_value : ∀ t, 0 < t → ∃ s, y t = w s) : comparable_admissible_path_inner_product I x y := by
  refine ⟨h_valid_path, h_y_valid_path, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [extension_is_bot_for_nonpositive hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [extension_is_bot_for_nonpositive hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := scaled_card_term s hs
  obtain ⟨t', ht'⟩ := linearized_direction_value t ht
  rw [restriction_eq_on_I h_valid_path hs, restriction_eq_on_I h_y_valid_path ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def lower_step_map (a : ℝ) (x : path_x N) : path_x N := step_indicator_diff_orthogonal_pair_lattice_steps fun t => x (t + a)

theorem shift_preserves_properties_approximation_probability_convergence (h : x.is_valid_path I) {a : ℝ} (ha : 0 ≤ a) : (lower_step_map a x).shift_admissible_point ∧ (lower_step_map a x).is_valid_path I := by
  refine extend_by_zero_preserves_properties (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem valuation_step_function_value (Y : tree_node_tree_pullback_submodule N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (path_x.F Y).loc_scale a t = if t ≤ a then Y else ⊤ := by
  simp only [path_x.loc_scale, path_x.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem sup_additivity_decomposition (h : x.is_valid_path I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (gen_set_at_j I x r) = sSup (gen_set_at_j I ((path_x.F (x a)).loc_scale a) r) + sSup (gen_set_at_j I (lower_step_map a x) r) := by
  have update_preserves_independent_measurability : ∀ t, t ∈ gen_set_at_j I (lower_step_map a x) r ↔ 0 < t ∧ r ≤ entropy_entropy_decomposition_determinant I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [lower_step_map, extend_by_zero_positive_eq _ ht]
  have gen_set_iff : ∀ t, t ∈ gen_set_at_j I ((path_x.F (x a)).loc_scale a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ entropy_entropy_decomposition_determinant I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [valuation_step_function_value _ ha ht]
    split_ifs with hypotheses_imply_all_satisfying
    · simp [hypotheses_imply_all_satisfying]
    · simp [hypotheses_imply_all_satisfying, entropy_of_top_partition_zero, hr]
  rcases le_or_gt r (entropy_entropy_decomposition_determinant I (x a)) with hle | hgt
  · have head : gen_set_at_j I ((path_x.F (x a)).loc_scale a) r = Set.Ioc 0 a := by
      ext t; simp [gen_set_iff, hle]
    have ha' : a ∈ gen_set_at_j I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with hypotheses_imply_all_satisfying | hypotheses_imply_all_satisfying
      · linarith [level_set_sup_nonneg (I := I) (x := lower_step_map a x) r]
      · have : t - a ∈ gen_set_at_j I (lower_step_map a x) r := (update_preserves_independent_measurability _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (level_set_bdd_above (shift_preserves_properties_approximation_probability_convergence h ha.le).2 hr) this]
    · have bdd := level_set_bdd_above h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [update_preserves_independent_measurability] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → entropy_entropy_decomposition_determinant I (x t) < r := fun t ht => by
      rcases le_or_gt t a with hypotheses_imply_all_satisfying | hypotheses_imply_all_satisfying
      · rwa [first t ht hypotheses_imply_all_satisfying]
      · exact (entropy_antitone_in_partition I (h.mono hypotheses_imply_all_satisfying.le)).trans_lt hgt
    have e₁ : gen_set_at_j I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : gen_set_at_j I ((path_x.F (x a)).loc_scale a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((gen_set_iff t).1 ht).2
    have e₃ : gen_set_at_j I (lower_step_map a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((update_preserves_independent_measurability t).1 ht).2
    simp [e₁, e₂, e₃]

theorem filtration_decomposition_approximation_probability_convergence (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hx : x.shift_admissible_point) (h : x.is_valid_path I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (path_x.F (x a))) ⊞₂ m.F (lower_step_map a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((path_x.F (x a)).loc_scale a).shift_admissible_point := is_closed_entropy_decomposition_determinant_2.scale (F_preserves_property_admissible_path_inner_product hY) ha'
  have scale_step := (F_preserves_support hY).loc_scale ha'
  obtain ⟨tail, h_tail_exists⟩ := shift_preserves_properties_approximation_probability_convergence h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (path_x.F (x a)).loc_scale a t = x s := fun t ht => by
    rw [valuation_step_function_value _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, lower_step_map a x t = x s := fun t ht => ⟨t + a, extend_by_zero_positive_eq _ ht⟩
  rw [← ((intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 m.mass is_closed_entropy_decomposition_determinant_2 m.normal).2.1 _ (F_preserves_property_admissible_path_inner_product hY)).2.2.2 a ha.ne']
  refine F_additive_on_pairwise_related m hx head tail (monotone_w_reindexing_order h.mono hx head h scale_step v₀ v₁)
    (monotone_w_reindexing_order h.mono hx tail h h_tail_exists v₀ v₂)
    (monotone_w_reindexing_order h.mono head tail scale_step h_tail_exists v₁ v₂) fun r hr => ?_
  rw [eq_sSup_level_set hx h hr, eq_sSup_level_set head scale_step hr, eq_sSup_level_set tail h_tail_exists hr, sup_additivity_decomposition h ha' first hr]

end entropy_decomposition_determinant.approximation_probability_convergence
