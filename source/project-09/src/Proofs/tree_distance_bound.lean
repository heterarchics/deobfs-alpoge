module

public import Proofs.zero_extension_level_sets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.approximation_probability_convergence
open normed_smul_metric_space path_x

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x x' : path_x N}

def distance_p1X_2L (I : Finset N) (Y Y' : tree_node_tree_pullback_submodule N) : ℝ := √(entropy_entropy_decomposition_determinant I (Y ⊓ Y') - entropy_entropy_decomposition_determinant I Y') + √(entropy_entropy_decomposition_determinant I (Y ⊓ Y') - entropy_entropy_decomposition_determinant I Y)

theorem tree_distance_bound_nonneg (I : Finset N) (Y Y' : tree_node_tree_pullback_submodule N) : 0 ≤ distance_p1X_2L I Y Y' := by unfold distance_p1X_2L; positivity

theorem tree_distance_bound_self_zero (I : Finset N) (Y : tree_node_tree_pullback_submodule N) : distance_p1X_2L I Y Y = 0 := by simp [distance_p1X_2L]

theorem dist_on_chain_eq_sqrt (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {Z Y : tree_node_tree_pullback_submodule N} (morphism_evaluation_at_points : Z.is_pull_family I) (le : Z ≤ Y) :
    dist (m.F (path_x.F Z)) (m.F (path_x.F Y)) = √(entropy_entropy_decomposition_determinant I Z - entropy_entropy_decomposition_determinant I Y) := by
  have hY : Y.is_pull_family I := morphism_evaluation_at_points.trans le
  rw [((intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 m.mass is_closed_entropy_decomposition_determinant_2 m.normal).2.2 I _ _ (F_preserves_property_admissible_path_inner_product morphism_evaluation_at_points) (F_preserves_property_admissible_path_inner_product hY)
    (inner_monotone_and_decomposition morphism_evaluation_at_points le).1).2.1]
  have sq := inner_polarization_admissible_path_inner_product (F_preserves_support morphism_evaluation_at_points) (F_preserves_support hY)
  rw [(inner_monotone_and_decomposition morphism_evaluation_at_points le_rfl).2, (inner_monotone_and_decomposition hY le_rfl).2, (inner_monotone_and_decomposition morphism_evaluation_at_points le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ distance_x I (path_x.F Z) (path_x.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring

theorem dist_bound_via_meet (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I) :
    dist (m.F (path_x.F Y)) (m.F (path_x.F Y')) ≤ distance_p1X_2L I Y Y' := by
  have morphism_evaluation_at_points : (Y ⊓ Y').is_pull_family I := le_inf hY hY'
  rw [distance_p1X_2L, ← dist_on_chain_eq_sqrt m morphism_evaluation_at_points inf_le_left, ← dist_on_chain_eq_sqrt m morphism_evaluation_at_points inf_le_right, add_comm]
  exact dist_triangle_left _ _ _

def locally_constant_on_gaps (x : path_x N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem locally_constant_on_gaps.mono {B B' : Finset ℝ} (h : locally_constant_on_gaps x B) (le : B ⊆ B') : locally_constant_on_gaps x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')

omit [DecidableEq N] in
theorem exists_finite_breakpoint_set (h : x.is_valid_path I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ locally_constant_on_gaps x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt : ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun pred_trace => ne (le_antisymm (h.mono hst) ((h.mono pred_trace).trans hr.le))
  have bdd : BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have quadratic_form_bound_by_rank : s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le quadratic_form_bound_by_rank⟩) with hlt | hle
  · exact hlt.not_ge quadratic_form_bound_by_rank
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, h_lt_cssup⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨h_lt_cssup, (lt r hr).le⟩))

omit [DecidableEq N] in
theorem locally_constant_on_gaps.lower_step_map {B : Finset ℝ} (h : locally_constant_on_gaps x B) {a : ℝ} (ha : 0 ≤ a) :
    locally_constant_on_gaps (lower_step_map a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [approximation_probability_convergence.lower_step_map, extend_by_zero_positive_eq _ hs, extend_by_zero_positive_eq _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b h_bounded_height_3n => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b - a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, h_bounded_height_3n⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith

omit [DecidableEq N] in
theorem locally_constant_on_gaps.regulated_empty_breakpoints_implies_top (h : locally_constant_on_gaps x ∅) (on : x.is_valid_path I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))

theorem integral_periodic_decomposition {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have eq₁ : Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂ : Set.EqOn g (fun t => f (t + a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁ : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂ : IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]

theorem dist_integrable_bound (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (n : ℕ) : ∀ {x x' : path_x N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.shift_admissible_point → x'.shift_admissible_point → x.is_valid_path I → x'.is_valid_path I → locally_constant_on_gaps x B → locally_constant_on_gaps x' B →
    IntegrableOn (fun t => distance_p1X_2L I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, distance_p1X_2L I (x t) (x' t) := by
  have base : ∀ {x x' : path_x N}, x.shift_admissible_point → x'.shift_admissible_point → x.is_valid_path I → x'.is_valid_path I → locally_constant_on_gaps x ∅ → locally_constant_on_gaps x' ∅ →
      IntegrableOn (fun t => distance_p1X_2L I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, distance_p1X_2L I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have : x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.regulated_empty_breakpoints_implies_top h ht, hB'.regulated_empty_breakpoints_implies_top h' ht]
    simp [this, tree_distance_bound_self_zero]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha : 0 < a := pos a mem
    have first : ∀ {y : path_x N}, locally_constant_on_gaps y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht hypotheses_imply_all_satisfying =>
      hy t a ht hypotheses_imply_all_satisfying fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (shift_preserves_properties_approximation_probability_convergence h ha.le).1 (shift_preserves_properties_approximation_probability_convergence h' ha.le).1 (shift_preserves_properties_approximation_probability_convergence h ha.le).2 (shift_preserves_properties_approximation_probability_convergence h' ha.le).2
      (hB.lower_step_map ha.le) (hB'.lower_step_map ha.le)
    obtain ⟨pair_snd_has_int_bound, eq⟩ := integral_periodic_decomposition (f := fun t => distance_p1X_2L I (x t) (x' t)) (c := distance_p1X_2L I (x a) (x' a)) ha
      (fun t ht hypotheses_imply_all_satisfying => by rw [first hB t ht hypotheses_imply_all_satisfying, first hB' t ht hypotheses_imply_all_satisfying])
      (fun t ht => by rw [lower_step_map, lower_step_map, extend_by_zero_positive_eq _ ht, extend_by_zero_positive_eq _ ht]) int
    refine ⟨pair_snd_has_int_bound, ?_⟩
    rw [eq, filtration_decomposition_approximation_probability_convergence m hx h (a := ⟨a, ha.le⟩) ha (first hB), filtration_decomposition_approximation_probability_convergence m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (shift_isometry _ _ _ _).trans (add_le_add ?_ le)
    exact (normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (dist_bound_via_meet m (h.pos a ha) (h'.pos a ha)) ha.le)

theorem tree_dist_le_step_dist (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hx : x.shift_admissible_point) (hx' : x'.shift_admissible_point) (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, distance_p1X_2L I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := exists_finite_breakpoint_set h
  obtain ⟨B', pos', hB'⟩ := exists_finite_breakpoint_set h'
  exact (dist_integrable_bound m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2

theorem dist_le_tail_bound (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hx : x.shift_admissible_point) (hx' : x'.shift_admissible_point) (h : x.is_valid_path I) (h' : x'.is_valid_path I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → distance_p1X_2L I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (tree_dist_le_step_dist m hx hx' h h').trans ?_
  have le : ∫ t in Set.Ioi 0, distance_p1X_2L I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => tree_distance_bound_nonneg _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, tree_distance_bound_self_zero]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]

end entropy_decomposition_determinant.approximation_probability_convergence
