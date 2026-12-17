module
public import Proofs.empty_module_6
public import Proofs.agreement_on_index_sets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace entropy_decomposition_determinant.approximation_probability_convergence
open normed_smul_metric_space path_x
set_option warn.classDefReducibility false

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x y w : path_x N}

omit [DecidableEq N] in
theorem restriction_eq_on_I (h : x.is_valid_path I) {t : ℝ} (ht : 0 < t) : x.for_large_Z_power I t = x t := by
  rw [path_x.for_large_Z_power]; exact sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem extension_is_bot_for_nonpositive (hx : x.filtration_data_field_galois_approximation) {t : ℝ} (ht : t ≤ 0) : x.for_large_Z_power I t = rescaled_eta I := by
  rw [path_x.for_large_Z_power, hx.2 t ht, bot_sup_eq]

theorem inf_eq_bot_2 (I : Finset N) : rescaled_eta I ⊓ sqrt_2 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [nonzero_eval_subtype.agree_on_finset.1 e.1 n hn, nonzero_eval_subtype.agree_outside_finset.1 e.2 n hn]

def step_indicator_diff_orthogonal_pair_lattice_steps (φ : ℝ → tree_node_tree_pullback_submodule N) : path_x N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem apply_eq_x (φ : ℝ → tree_node_tree_pullback_submodule N) {t : ℝ} (ht : 0 < t) : step_indicator_diff_orthogonal_pair_lattice_steps φ t = φ t := by simp [step_indicator_diff_orthogonal_pair_lattice_steps, ht.not_ge]

theorem properties_approximation_probability_convergence_2 {φ : ℝ → tree_node_tree_pullback_submodule N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).is_pull_family I) : (step_indicator_diff_orthogonal_pair_lattice_steps φ).filtration_data_field_galois_approximation ∧ (step_indicator_diff_orthogonal_pair_lattice_steps φ).is_valid_path I := by
  have neg : ∀ t, t ≤ 0 → step_indicator_diff_orthogonal_pair_lattice_steps φ t = ⊥ := fun t ht => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, ht]
  obtain ⟨T, hT⟩ := high
  have on : (step_indicator_diff_orthogonal_pair_lattice_steps φ).is_valid_path I :=
    { mono := fun s t hst => by
        unfold step_indicator_diff_orthogonal_pair_lattice_steps
        split_ifs <;> first | exact bot_le | exact mono hst | linarith
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t => by
        unfold step_indicator_diff_orthogonal_pair_lattice_steps
        split_ifs
        exacts [.inl rfl, .inr ⟨t, rfl⟩]
      left := fun t => by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨ε, hε, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
        rw [apply_eq_x φ (by linarith [hs.1, min_le_right ε t]), apply_eq_x φ ht]
        exact e s ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [apply_eq_x φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht => by rw [apply_eq_x φ ht]; exact pos t ht
      neg := fun t ht => by rw [path_x.for_large_Z_power, neg t ht, bot_sup_eq, inf_eq_bot_2] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

def gen_set_at_j (I : Finset N) (x : path_x N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ main_entropy_bound_existence I (x t)}

private theorem mem_iff_lift_mem {r t : ℝ} : t ∈ gen_set_at_j I x r ↔ 0 < t ∧ r ≤ main_entropy_bound_existence I (x t) := Iff.rfl

theorem mem_bounded_by_top (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ gen_set_at_j I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt => ?_
  have := (mem_iff_lift_mem.1 ht).2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), top_eq_zero_adapted_process_renaming] at this
  linarith

theorem bdd_above_approximation_probability_convergence (h : x.is_valid_path I) {r : ℝ} (hr : 0 < r) : BddAbove (gen_set_at_j I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht => mem_bounded_by_top h.mono hT hr ht⟩

theorem sSup_nonneg_2 (r : ℝ) : 0 ≤ sSup (gen_set_at_j I x r) :=
  Real.sSup_nonneg fun _ ht => (mem_iff_lift_mem.1 ht).1.le

theorem eq_sSup (hx : x.filtration_data_field_galois_approximation) (h : x.is_valid_path I) {r : ℝ} (hr : 0 < r) : x.threshold_time I r = sSup (gen_set_at_j I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ main_entropy_bound_existence I (x.for_large_Z_power I t) ↔ t ∈ gen_set_at_j I x r) := fun t ht => by
    simp [mem_iff_lift_mem, restriction_eq_on_I h ht, ht]
  have ub : ∀ t, r ≤ main_entropy_bound_existence I (x.for_large_Z_power I t) → t ≤ sSup (gen_set_at_j I x r) := fun t ht =>
    (le_or_gt t 0).elim (·.trans (sSup_nonneg_2 r)) fun h0 => le_csSup (bdd_above_approximation_probability_convergence h hr) ((mem t h0).1 ht)
  have zero : 0 ≤ sSup {t | r ≤ main_entropy_bound_existence I (x.for_large_Z_power I t)} := by
    by_cases e : r ≤ main_entropy_bound_existence I (x.for_large_Z_power I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht => (le_or_gt 0 t).resolve_right fun h0 => e ?_
    rwa [extension_is_bot_for_nonpositive hx le_rfl, ← extension_is_bot_for_nonpositive (I := I) hx h0.le]
  exact le_antisymm (Real.sSup_le ub (sSup_nonneg_2 r))
    (Real.sSup_le (fun t ht => le_csSup ⟨_, ub⟩ ((mem t (mem_iff_lift_mem.1 ht).1).2 ht)) zero)

theorem scaled_derivative_linearity (x : path_x N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.scaling ξ).threshold_time I r = ξ * x.threshold_time I r := by
  show sSup {t | r ≤ main_entropy_bound_existence I (x.for_large_Z_power I (t / ξ))} = ξ * sSup {t | r ≤ main_entropy_bound_existence I (x.for_large_Z_power I t)}
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    div_eq_inv_mul]

theorem F_additive (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hw : w.filtration_data_field_galois_approximation) (hx : x.filtration_data_field_galois_approximation) (hy : y.filtration_data_field_galois_approximation) (slice_by_bool : comparable_admissible_path_inner_product I w x)
    (weight_value_nonzero_at : comparable_admissible_path_inner_product I w y) (image_of_X_in_quotient : comparable_admissible_path_inner_product I x y)
    (h : ∀ r, 0 < r → w.threshold_time I r = x.threshold_time I r + y.threshold_time I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, facts, pair⟩ := intersection_formula.std_consequences m.mass is_entropy_decomposition_determinant_2 m.normal
  have LT_no_boundary_negative_pair : ∀ z : path_x N, z.filtration_data_field_galois_approximation → comparable_admissible_path_inner_product I w z →
      (∀ r, 0 < r → (w.threshold_time I r - 2 * z.threshold_time I r) ^ 2 = (x.threshold_time I r - y.threshold_time I r) ^ 2) →
      dist (m.F w) ((2 : ℝ≥0) • m.F z) = dist (m.F x) (m.F y) := by
    intro z hz wz hl
    rw [← (facts z hz).2.2.2 2 two_ne_zero, (pair I x y hx hy image_of_X_in_quotient).2.1, (pair I w (z.scaling ((2 : ℝ≥0) : ℝ)) hw
      (is_entropy_decomposition_determinant_2.scale hz (by norm_num)) ⟨wz.1, wz.2.1.scaling (by norm_num), fun s t => wz.2.2 s _⟩).2.1]
    unfold path_x.distance_x
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (weight_nonneg_entropy_decomposition_determinant I _)] at hr
    show (w.threshold_time I r - (z.scaling ((2 : ℝ≥0) : ℝ)).threshold_time I r) ^ 2 = (x.threshold_time I r - y.threshold_time I r) ^ 2
    rw [scaled_derivative_linearity z (by norm_num) r]
    exact_mod_cast hl r hr.1
  exact midpoint_characterization_entropy_decomposition_determinant_3 (LT_no_boundary_negative_pair x hx slice_by_bool fun r hr => by rw [h r hr]; ring)
    (LT_no_boundary_negative_pair y hy weight_value_nonzero_at fun r hr => by rw [h r hr]; ring)

omit [DecidableEq N] in
theorem disjoint_from_factorization (hw : Monotone w) (hx : x.filtration_data_field_galois_approximation) (hy : y.filtration_data_field_galois_approximation) (h_valid_path : x.is_valid_path I) (h_y_valid_path : y.is_valid_path I)
    (scaled_card_term : ∀ t, 0 < t → ∃ s, x t = w s) (linearized_direction_value : ∀ t, 0 < t → ∃ s, y t = w s) : comparable_admissible_path_inner_product I x y := by
  refine ⟨h_valid_path, h_y_valid_path, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left; rw [extension_is_bot_for_nonpositive hx hs]; exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right; rw [extension_is_bot_for_nonpositive hy ht]; exact le_sup_right
  obtain ⟨a, idempotent_commutes_with_a⟩ := scaled_card_term s hs
  obtain ⟨b, matrix_dim⟩ := linearized_direction_value t ht
  rw [restriction_eq_on_I h_valid_path hs, restriction_eq_on_I h_y_valid_path ht, idempotent_commutes_with_a, matrix_dim]
  exact (le_total a b).imp (hw ·) (hw ·)

def shift_erase (a : ℝ) (x : path_x N) : path_x N := step_indicator_diff_orthogonal_pair_lattice_steps fun t => x (t + a)

theorem properties_approximation_probability_convergence_3 (h : x.is_valid_path I) {a : ℝ} (ha : 0 ≤ a) : (shift_erase a x).filtration_data_field_galois_approximation ∧ (shift_erase a x).is_valid_path I := by
  obtain ⟨T, hT⟩ := h.high
  refine properties_approximation_probability_convergence_2 (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_)
    ⟨T - a, by rw [sub_add_cancel]; exact hT⟩ fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨t + a, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

omit [DecidableEq N] in
theorem F_indicator_apply (Y : tree_node_tree_pullback_submodule N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (path_x.F Y).scaling a t = if t ≤ a then Y else ⊤ := by
  show (if t / a ≤ 0 then ⊥ else if t / a ≤ 1 then Y else ⊤) = _
  simp [(div_pos ht ha).not_ge, div_le_one ha]

theorem sSup_decomposition (h : x.is_valid_path I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (gen_set_at_j I x r) = sSup (gen_set_at_j I ((path_x.F (x a)).scaling a) r) + sSup (gen_set_at_j I (shift_erase a x) r) := by
  have gen_set_char : ∀ t, t ∈ gen_set_at_j I (shift_erase a x) r ↔ 0 < t ∧ r ≤ main_entropy_bound_existence I (x (t + a)) := fun t =>
    mem_iff_lift_mem.trans (and_congr_right fun ht => by simp [shift_erase, apply_eq_x _ ht])
  have sieve_vector_construction : ∀ t, t ∈ gen_set_at_j I ((path_x.F (x a)).scaling a) r ↔ t ∈ Set.Ioc 0 a ∧ r ≤ main_entropy_bound_existence I (x a) :=
    fun t => by
    rw [mem_iff_lift_mem]
    by_cases ht : 0 < t
    · rw [F_indicator_apply _ ha ht]
      split_ifs with hypotheses_imply_all_satisfying <;> simp [ht, hypotheses_imply_all_satisfying, top_eq_zero_adapted_process_renaming, hr.not_ge]
    · simp [ht]
  have low : ∀ t, 0 < t → main_entropy_bound_existence I (x t) ≤ main_entropy_bound_existence I (x a) := fun t ht => by
    rcases le_total t a with hypotheses_imply_all_satisfying | hypotheses_imply_all_satisfying
    · rw [first t ht hypotheses_imply_all_satisfying]
    · exact antitone_in_Y I (h.mono hypotheses_imply_all_satisfying)
  by_cases hY : r ≤ main_entropy_bound_existence I (x a)
  swap
  · have none (S : Set ℝ) (hS : ∀ t ∈ S, r ≤ main_entropy_bound_existence I (x a)) : sSup S = 0 := by
      rw [Set.eq_empty_of_forall_notMem fun t ht => hY (hS t ht), Real.sSup_empty]
    rw [none (gen_set_at_j I x r) fun t ht => (mem_iff_lift_mem.1 ht).2.trans (low t (mem_iff_lift_mem.1 ht).1),
      none _ fun t ht => ((sieve_vector_construction t).1 ht).2,
      none _ fun t ht => ((gen_set_char t).1 ht).2.trans (low _ (by linarith [((gen_set_char t).1 ht).1])), add_zero]
  rw [show gen_set_at_j I ((path_x.F (x a)).scaling a) r = Set.Ioc 0 a from
    Set.ext fun t => (sieve_vector_construction t).trans (and_iff_left hY), csSup_Ioc ha]
  have relation_implies_domain_membership : ∀ t, 0 < t → t ≤ a → t ∈ gen_set_at_j I x r := fun t ht hypotheses_imply_all_satisfying => ⟨ht, by rwa [first t ht hypotheses_imply_all_satisfying]⟩
  have shift : ∀ t, a < t → t ∈ gen_set_at_j I x r → t - a ∈ gen_set_at_j I (shift_erase a x) r := fun t hypotheses_imply_all_satisfying ht =>
    (gen_set_char _).2 ⟨by linarith, by simpa using (mem_iff_lift_mem.1 ht).2⟩
  have level_set_bdd := bdd_above_approximation_probability_convergence h hr
  have mem_bot_filter := le_csSup level_set_bdd (relation_implies_domain_membership a ha le_rfl)
  have nn := sSup_nonneg_2 (I := I) (x := shift_erase a x) r
  refine le_antisymm (Real.sSup_le (fun t ht => ?_) (by linarith)) ?_
  · rcases le_or_gt t a with hypotheses_imply_all_satisfying | hypotheses_imply_all_satisfying
    · linarith
    · linarith [le_csSup (bdd_above_approximation_probability_convergence (properties_approximation_probability_convergence_3 h ha.le).2 hr) (shift t hypotheses_imply_all_satisfying ht)]
  have : sSup (gen_set_at_j I (shift_erase a x) r) ≤ sSup (gen_set_at_j I x r) - a := Real.sSup_le (fun c hc => by
    obtain ⟨hc, e⟩ := (gen_set_char c).1 hc
    linarith [le_csSup level_set_bdd (show c + a ∈ gen_set_at_j I x r from ⟨by linarith, e⟩)]) (by linarith)
  linarith

theorem F_decomposition_approximation_probability_convergence (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hx : x.filtration_data_field_galois_approximation) (h : x.is_valid_path I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (path_x.F (x a))) ⊞₂ m.F (shift_erase a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY : tree_node_tree_pullback_submodule.is_pull_family (x a) I := h.pos a ha'
  have step : ((path_x.F (x a)).scaling a).filtration_data_field_galois_approximation := is_entropy_decomposition_determinant_2.scale (map_F_has_property hY) ha'
  have scale_step_valid : ((path_x.F (x a)).scaling a).is_valid_path I := (map_F_preserves_support hY).scaling ha'
  obtain ⟨h_approx_convergence, h_approx_conv⟩ := properties_approximation_probability_convergence_3 h ha'.le
  obtain ⟨-, facts, -⟩ := intersection_formula.std_consequences m.mass is_entropy_decomposition_determinant_2 m.normal
  obtain ⟨T, hT⟩ := h.high
  have h_path_scale_step : ∀ t, 0 < t → ∃ s, (path_x.F (x a)).scaling a t = x s := fun t ht => by
    rw [F_indicator_apply _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, ⟨T, hT.symm⟩]
  have h_complement_exists : ∀ t, 0 < t → ∃ s, shift_erase a x t = x s := fun t ht => ⟨t + a, apply_eq_x _ ht⟩
  rw [← (facts _ (map_F_has_property hY)).2.2.2 a ha.ne']
  refine F_additive m hx step h_approx_convergence
    (disjoint_from_factorization h.mono hx step h scale_step_valid (fun t _ => ⟨t, rfl⟩) h_path_scale_step)
    (disjoint_from_factorization h.mono hx h_approx_convergence h h_approx_conv (fun t _ => ⟨t, rfl⟩) h_complement_exists)
    (disjoint_from_factorization h.mono step h_approx_convergence scale_step_valid h_approx_conv h_path_scale_step h_complement_exists) fun r hr => ?_
  rw [eq_sSup hx h hr, eq_sSup step scale_step_valid hr, eq_sSup h_approx_convergence h_approx_conv hr]
  exact sSup_decomposition h ha' first hr

end entropy_decomposition_determinant.approximation_probability_convergence
