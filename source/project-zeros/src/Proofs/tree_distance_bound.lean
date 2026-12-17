module
public import Proofs.entropy_level_sets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.approximation_probability_convergence
open normed_smul_metric_space path_x

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x x' : path_x N}

def distance_p1X_2L (I : Finset N) (Y Y' : tree_node_tree_pullback_submodule N) : ℝ := √(main_entropy_bound_existence I (Y ⊓ Y') - main_entropy_bound_existence I Y') + √(main_entropy_bound_existence I (Y ⊓ Y') - main_entropy_bound_existence I Y)

theorem shifted_abs_nonneg (I : Finset N) (Y Y' : tree_node_tree_pullback_submodule N) : 0 ≤ distance_p1X_2L I Y Y' :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem tree_distance_bound_self_zero (I : Finset N) (Y : tree_node_tree_pullback_submodule N) : distance_p1X_2L I Y Y = 0 := by simp [distance_p1X_2L]

theorem dist_eq_sqrt_difference (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {Z Y : tree_node_tree_pullback_submodule N} (one_point_weighted_sum_probabilistic_independence_bounds : Z.is_pull_family I) (le : Z ≤ Y) :
    dist (m.F (path_x.F Z)) (m.F (path_x.F Y)) = √(main_entropy_bound_existence I Z - main_entropy_bound_existence I Y) := by
  obtain ⟨hc, morphism_eq_z⟩ := F_monotonicity one_point_weighted_sum_probabilistic_independence_bounds le
  have sq : dist (m.F (path_x.F Z)) (m.F (path_x.F Y)) ^ 2 = main_entropy_bound_existence I Z - main_entropy_bound_existence I Y := by
    rw [m.rep.dist_via_support is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property (map_F_has_property one_point_weighted_sum_probabilistic_independence_bounds) (map_F_has_property (one_point_weighted_sum_probabilistic_independence_bounds.trans le)) hc, squared_expansion_admissible_path_inner_product hc.1 hc.2.1,
      (F_monotonicity one_point_weighted_sum_probabilistic_independence_bounds le_rfl).2, (F_monotonicity (one_point_weighted_sum_probabilistic_independence_bounds.trans le) le_rfl).2, morphism_eq_z]
    ring
  rw [← sq, Real.sqrt_sq dist_nonneg]

theorem dist_bound_energy_triangle (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I) :
    dist (m.F (path_x.F Y)) (m.F (path_x.F Y')) ≤ distance_p1X_2L I Y Y' := by
  have hm : (Y ⊓ Y').is_pull_family I := le_inf hY hY'
  refine (dist_triangle_left _ _ (m.F (path_x.F (Y ⊓ Y')))).trans_eq ?_
  rw [dist_eq_sqrt_difference m hm inf_le_left, dist_eq_sqrt_difference m hm inf_le_right, distance_p1X_2L, add_comm]

def locally_constant_on_gaps (x : path_x N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem locally_constant_on_gaps.mono {B B' : Finset ℝ} (h : locally_constant_on_gaps x B) (le : B ⊆ B') : locally_constant_on_gaps x B' :=
  fun s t hs hst hB => h s t hs hst fun b hb => hB b (le hb)

omit [DecidableEq N] in
theorem exists_positive_finset (h : x.is_valid_path I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ locally_constant_on_gaps x B := by
  classical
  obtain ⟨mono, fin, left, -, -, -, -⟩ := h
  refine ⟨(fin.toFinset.image fun v => sSup {u | x u = v}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hB => ?_⟩
  by_contra kernel_nonzero_2
  set S : Set ℝ := {u | x u = x s}
  have below : ∀ u ∈ S, u < t := fun u hu =>
    lt_of_not_ge fun hut => kernel_nonzero_2 (le_antisymm (mono hst) (hu ▸ mono hut))
  have ne : S.Nonempty := ⟨s, rfl⟩
  have ub : t ∈ upperBounds S := fun u hu => (below u hu).le
  have hs' : s ≤ sSup S := le_csSup ⟨t, ub⟩ rfl
  have lt : sSup S < t := by
    refine (csSup_le ne ub).lt_of_ne fun e => ?_
    obtain ⟨ε, hε, hc⟩ := left t
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ne (show t - ε < sSup S by linarith)
    exact kernel_nonzero_2 (hu.symm.trans (hc u ⟨hut, ub hu⟩))
  rcases hB _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, fin.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩,
    hs.trans_le hs'⟩) with h1 | h1 <;> linarith

omit [DecidableEq N] in
theorem locally_constant_on_gaps.shift_erase {B : Finset ℝ} (h : locally_constant_on_gaps x B) {a : ℝ} (ha : 0 ≤ a) :
    locally_constant_on_gaps (shift_erase a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hB
  show step_indicator_diff_orthogonal_pair_lattice_steps (fun t => x (t + a)) s = step_indicator_diff_orthogonal_pair_lattice_steps (fun t => x (t + a)) t
  rw [apply_eq_x _ hs, apply_eq_x _ (hs.trans_le hst)]
  refine h (s + a) (t + a) (by linarith) (by linarith) fun b hb => ?_
  rcases eq_or_ne b a with rfl | hba
  · left; linarith
  rcases hB (b - a) (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩) with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

omit [DecidableEq N] in
theorem locally_constant_on_gaps.empty_implies_top (h : locally_constant_on_gaps x ∅) (on : x.is_valid_path I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left t T) (by simp)]
  exact top_unique (hT ▸ on.mono (le_max_right t T))

theorem integrable_shift_decomposition {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have h1 : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => (first t ht.1 ht.2).symm) measurableSet_Ioc
  have shift : (Set.Ioi a).indicator f = fun t => (Set.Ioi 0).indicator g (t - a) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos]
    split_ifs with ht
    · rw [tail _ (sub_pos.2 ht), sub_add_cancel]
    · rfl
  have h2 : IntegrableOn f (Set.Ioi a) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, shift]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hg).comp_sub_right a
  have split : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha.le
  refine ⟨split ▸ h1.union h2, ?_⟩
  rw [← split, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc fun t ht => first t ht.1 ht.2, setIntegral_const,
    ← integral_indicator measurableSet_Ioi, shift, integral_sub_right_eq_self (fun t => (Set.Ioi 0).indicator g t) a,
    integral_indicator measurableSet_Ioi, split]
  simp [measureReal_def, ha.le]

theorem dist_bound_by_integral_with_finite_set (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (n : ℕ) : ∀ {x x' : path_x N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.filtration_data_field_galois_approximation → x'.filtration_data_field_galois_approximation → x.is_valid_path I → x'.is_valid_path I → locally_constant_on_gaps x B → locally_constant_on_gaps x' B →
      IntegrableOn (fun t => distance_p1X_2L I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, distance_p1X_2L I (x t) (x' t) := by
  induction n with
  | zero =>
    intro x x' B hB _ hx hx' h h' b b'
    obtain rfl : B = ∅ := by simpa using hB
    obtain rfl : x = x' := funext fun t => (le_or_gt t 0).elim (fun ht => by rw [hx.2 t ht, hx'.2 t ht])
      fun ht => by rw [b.empty_implies_top h ht, b'.empty_implies_top h' ht]
    simp [tree_distance_bound_self_zero]
  | succ n ih =>
    intro x x' B hB pos hx hx' h h' b b'
    rcases B.eq_empty_or_nonempty with rfl | kernel_nonzero_2
    · exact ih ∅ (by simp) pos hx hx' h h' b b'
    set a := B.min' kernel_nonzero_2
    have ha : 0 < a := pos a (B.min'_mem kernel_nonzero_2)
    have first : ∀ {y : path_x N}, locally_constant_on_gaps y B → ∀ t : ℝ, 0 < t → t ≤ a → y t = y a :=
      fun hy t ht hypotheses_imply_all_satisfying => hy t a ht hypotheses_imply_all_satisfying fun c hc => Or.inr (B.min'_le c hc)
    have card : ((B.erase a).image (· - a)).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (B.min'_mem kernel_nonzero_2)]; omega)
    have pos' : ∀ c ∈ (B.erase a).image (· - a), 0 < c := by
      simp only [Finset.forall_mem_image, Finset.mem_erase, sub_pos]
      exact fun c ⟨hca, hc⟩ => (B.min'_le c hc).lt_of_ne' hca
    obtain ⟨rc, residue_ring_hom_residue_ring_homomorphism⟩ := properties_approximation_probability_convergence_3 h ha.le
    obtain ⟨complexity_class_axioms_instance, rh'⟩ := properties_approximation_probability_convergence_3 h' ha.le
    obtain ⟨int, le⟩ := ih _ card pos' rc complexity_class_axioms_instance residue_ring_hom_residue_ring_homomorphism rh' (b.shift_erase ha.le) (b'.shift_erase ha.le)
    obtain ⟨fint, implication⟩ := integrable_shift_decomposition (f := fun t => distance_p1X_2L I (x t) (x' t)) (c := distance_p1X_2L I (x a) (x' a)) ha
      (fun t ht hypotheses_imply_all_satisfying => by simp only [first b t ht hypotheses_imply_all_satisfying, first b' t ht hypotheses_imply_all_satisfying])
      (fun t ht => by simp only [approximation_probability_convergence.shift_erase, apply_eq_x _ ht]) int
    refine ⟨fint, ?_⟩
    rw [F_decomposition_approximation_probability_convergence m hx h (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b),
      F_decomposition_approximation_probability_convergence m hx' h' (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b'), implication]
    refine (op_lipschitz _ _ _ _).trans (add_le_add ?_ le)
    erw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (dist_bound_energy_triangle m (h.pos a ha) (h'.pos a ha)) ha.le

theorem limit_is_lipschitz (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation) (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, distance_p1X_2L I (x t) (x' t) := by
  obtain ⟨B, hB, bounded_function_finset⟩ := exists_positive_finset h
  obtain ⟨B', hB', h_finite_breakpoints⟩ := exists_positive_finset h'
  exact (dist_bound_by_integral_with_finite_set m _ (B ∪ B') le_rfl
    (fun b hb => (Finset.mem_union.1 hb).elim (hB b) (hB' b)) hx hx' h h'
    (bounded_function_finset.mono Finset.subset_union_left) (h_finite_breakpoints.mono Finset.subset_union_right)).2

theorem dist_bound_by_tail_epsilon (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation) (h : x.is_valid_path I) (h' : x'.is_valid_path I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → distance_p1X_2L I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (limit_is_lipschitz m hx hx' h h').trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 T) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_]
  · refine (Real.le_norm_self _).trans <|
      (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t ht => ?_).trans_eq
        (by simp [measureReal_def, hT, mul_comm])
    rw [Real.norm_of_nonneg (shifted_abs_nonneg I _ _)]
    exact close t ht.1
  · rw [top t (lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩), tree_distance_bound_self_zero]

end entropy_decomposition_determinant.approximation_probability_convergence
