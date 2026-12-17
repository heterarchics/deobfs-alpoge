module

public import Proofs.height_function_structure
public import Proofs.quotient_seminorm_projection
public import Proofs.submodule_measure_validity
public import Proofs.shifted_distance_inner_product
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.step_function_integration
public import Proofs.joint_measure_shifts

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

def supported_by_K (h : Ext L) (K : Finset pair_index_type_entropy_decomposition_determinant) : Set h.W.M.F := {x | is_nonpositive_on_special_set x ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x}

def supported_by_K_only (h : Ext L) (K : Finset pair_index_type_entropy_decomposition_determinant) : Set h.W.M.F := {x | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x}

theorem supported_by_K_is_submodule (K : Finset pair_index_type_entropy_decomposition_determinant) : convex_cone_with_addition (supported_by_K h K) where
  zero := ⟨fun p _ => (normed_smul_metric_space.zero_cone_shift_subtraction_properties p).le, (indexed_fixed_set_nonempty_closed K).1.zero⟩
  smul c x hx := ⟨hx.1.smul c, (indexed_fixed_set_nonempty_closed K).1.smul c x hx.2⟩
  box x hx y hy := ⟨(Ext.norm_add_nonneg_smul h).2.1 x y hx.1 hy.1, (indexed_fixed_set_nonempty_closed K).1.box x hx.2 y hy.2⟩

theorem supported_by_K_only_is_submodule (K : Finset pair_index_type_entropy_decomposition_determinant) : convex_cone_with_addition (supported_by_K_only h K) := (indexed_fixed_set_nonempty_closed K).1

theorem support_monotone_support_decomposition_orthogonality {K K' : Finset pair_index_type_entropy_decomposition_determinant} (hK : K ⊆ K') {x : h.W.M.F} (hx : x ∈ supported_by_K h K) : x ∈ supported_by_K h K' :=
  ⟨hx.1, hx.2.mono hK⟩

theorem vanishing_of_convolution_over_number_field {K K' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint K K') : ∀ x ∈ supported_by_K h K, ∀ y ∈ supported_by_K_only h K', inner_product_form x y = 0 := by
  haveI := h.is_dense_field_ext
  intro x hx y hy
  exact inner_disjoint_support_zero hd hx.1 hx.2 hy

theorem prod_finite {K K' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint K K') {x x' y y' : h.W.M.F} (hx : x ∈ supported_by_K h K)
    (hx' : x' ∈ supported_by_K h K) (hy : y ∈ supported_by_K_only h K') (hy' : y' ∈ supported_by_K_only h K') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  orthogonal_decomposition_pythagorean (supported_by_K_is_submodule K) (supported_by_K_only_is_submodule K') (vanishing_of_convolution_over_number_field hd) hx hx' hy hy'

theorem zero_add_left (x : h.W.M.F) : (0 : h.W.M.F) ⊞₂ x = x := by
  rw [op_commutativity, op_zero_right]

theorem group_action_preserves_norm_group_action_properties_3 (g : equiv_relabeling_as_monodromy_matrix) (x : h.W.M.F) : norm_from_origin (g • x) = norm_from_origin x := by
  unfold norm_from_origin
  conv_lhs => rw [← smul_zero_eq_zero_indexed_family_kernel_3 (X := h.W.M.F) g]
  exact _root_.dist_smul g x 0

structure decomposition_data_support_decomposition_orthogonality (h : Ext L) (I' : Finset pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) where
  σ : ℕ → equiv_relabeling_as_monodromy_matrix
  J : ℕ → Finset pair_index_type_entropy_decomposition_determinant
  line_condition : ∀ j, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J j) (σ j • y)
  off : ∀ j, Disjoint (J j) I'
  disjoint_spans_preserved : Pairwise fun j j' => Disjoint (J j) (J j')
  reindex_2 : ∀ j, ∃ K : Finset pair_index_type_entropy_decomposition_determinant, Renaming (σ j).1 K ∧ Disjoint I' K

theorem exists_power_r_divisors {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {y : h.W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    Nonempty (decomposition_data_support_decomposition_orthogonality h I' y) := by
  obtain ⟨σ, J, hc, -⟩ := flat_measure_construction (I := I') (I₁ := I) hd.symm ∅
  have left_kernel_of_one_minus_eps : ∀ j, Disjoint (J j) I' := fun j =>
    Finset.disjoint_of_subset_right Finset.subset_union_left (hc.entropy_dual_neg j)
  refine ⟨⟨σ, J, fun j => ?_, left_kernel_of_one_minus_eps, hc.disjoint_spans_preserved, fun j => ⟨I ∪ J j, (related_by_perm_on_finset.renaming (hc.H_property j)).1, ?_⟩⟩⟩
  · have := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property (I := ∅) (by rwa [Finset.empty_union]) (hc.H_property j) (Finset.disjoint_empty_left _)
    rwa [Finset.empty_union] at this
  · exact Finset.disjoint_union_right.2 ⟨hc.disjoint_i_i1, (left_kernel_of_one_minus_eps j).symm⟩

namespace decomposition_data_support_decomposition_orthogonality
variable {I' : Finset pair_index_type_entropy_decomposition_determinant} {y : h.W.M.F} (F : decomposition_data_support_decomposition_orthogonality h I' y)

theorem span_implies {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {x : X} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' x) (j : ℕ) : F.σ j • x = x := by
  obtain ⟨K, hK, hd⟩ := F.reindex_2 j
  exact hx (F.σ j) K hK hd

def c (j : ℕ) : h.W.M.F := F.σ j • y

def K (n : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := (Finset.range n).biUnion F.J

def P (n : ℕ) : h.W.M.F := probabilistic_independence_bounds.average_in_convex_set F.c n

def s (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.P n ⊞₂ (n : ℝ≥0) • z

def a (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.c n ⊞₂ z

theorem P_zero_eq_zero : F.P 0 = 0 := rfl

theorem P_succ_recurrence (n : ℕ) : F.P (n + 1) = F.P n ⊞₂ F.c n := rfl

theorem K_succ_union (n : ℕ) : F.K (n + 1) = F.J n ∪ F.K n := by
  unfold K
  rw [Finset.range_add_one, Finset.biUnion_insert]

theorem K_monotone (n : ℕ) : F.K n ⊆ F.K (n + 1) := by
  rw [K_succ_union]; exact Finset.subset_union_right

theorem J_subset_K_succ (n : ℕ) : F.J n ⊆ F.K (n + 1) := by
  rw [K_succ_union]; exact Finset.subset_union_left

theorem K_disjoint_I (n : ℕ) : Disjoint (F.K n) I' :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => F.off j

theorem K_disjoint_J (n : ℕ) : Disjoint (F.K n) (F.J n) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j hj => F.disjoint_spans_preserved (Finset.mem_range.1 hj).ne

theorem c_norm_eq_y_norm (n : ℕ) : norm_from_origin (F.c n) = norm_from_origin y := group_action_preserves_norm_group_action_properties_3 _ _

theorem c_n_in_supported_by_K_only_at_J_n (n : ℕ) : F.c n ∈ supported_by_K_only h (F.J n) := F.line_condition n

variable (h_13 : is_nonpositive_on_special_set y)
include h_13

theorem c_n_in_supported_by_K_at_J_n (n : ℕ) : F.c n ∈ supported_by_K h (F.J n) := ⟨h_13.g (F.σ n), F.line_condition n⟩

theorem cone_construction_forms_cone (n : ℕ) : F.P n ∈ supported_by_K h (F.K n) := by
  induction n with
  | zero => exact (supported_by_K_is_submodule _).zero
  | succ n ih =>
    rw [P_succ_recurrence]
    exact (supported_by_K_is_submodule _).box _ (support_monotone_support_decomposition_orthogonality (F.K_monotone n) ih) _ (support_monotone_support_decomposition_orthogonality (F.J_subset_K_succ n) (F.c_n_in_supported_by_K_at_J_n h_13 n))

theorem P_norm_squared_eq_n_times_y (n : ℕ) : norm_from_origin (F.P n) ^ 2 = n * norm_from_origin y ^ 2 := by
  induction n with
  | zero => simp [P_zero_eq_zero, norm_from_origin]
  | succ n ih =>
    have := (prod_finite (F.K_disjoint_J n) (F.cone_construction_forms_cone h_13 n) (F.cone_construction_forms_cone h_13 n) (F.c_n_in_supported_by_K_only_at_J_n n) (F.c_n_in_supported_by_K_only_at_J_n n)).2.1
    rw [← norm_sq_eq_sq_norm, P_succ_recurrence]
    change inner_product_form (F.P n ⊞₂ F.c n) (F.P n ⊞₂ F.c n) = _
    rw [this, norm_sq_eq_sq_norm, norm_sq_eq_sq_norm, ih, F.c_norm_eq_y_norm]
    push_cast; ring

variable {z : h.W.M.F} (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' z)
include hz

theorem s_succ_recurrence (n : ℕ) : F.s z (n + 1) = F.s z n ⊞₂ F.a z n := by
  have hd := F.K_disjoint_I (n + 1)
  have e := (prod_finite hd (support_monotone_support_decomposition_orthogonality (F.K_monotone n) (F.cone_construction_forms_cone h_13 n)) (support_monotone_support_decomposition_orthogonality (F.J_subset_K_succ n) (F.c_n_in_supported_by_K_at_J_n h_13 n))
    ((supported_by_K_only_is_submodule I').smul (n : ℝ≥0) z hz) hz).2.2
  unfold s a
  rw [e, ← P_succ_recurrence]
  congr 1
  rw [show ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; ring, ← op_smul_add, one_smul]

theorem s_a_inner_product (n : ℕ) : inner_product_form (F.s z n) (F.a z n) = n * norm_from_origin z ^ 2 := by
  have hd := F.K_disjoint_I (n + 1)
  have e := (prod_finite hd (support_monotone_support_decomposition_orthogonality (F.K_monotone n) (F.cone_construction_forms_cone h_13 n)) (support_monotone_support_decomposition_orthogonality (F.J_subset_K_succ n) (F.c_n_in_supported_by_K_at_J_n h_13 n))
    ((supported_by_K_only_is_submodule I').smul (n : ℝ≥0) z hz) hz).2.1
  unfold s a
  rw [e, vanishing_of_convolution_over_number_field (F.K_disjoint_J n) _ (F.cone_construction_forms_cone h_13 n) _ (F.c_n_in_supported_by_K_only_at_J_n n), inner_smul_left_nnreal, norm_sq_eq_sq_norm]
  simp

theorem peel (n : ℕ) (t : ℝ≥0) : F.P (n + 1) ⊞₂ t • z = F.c n ⊞₂ (F.P n ⊞₂ t • z) := by
  have hd := F.K_disjoint_I (n + 1)
  have e := (prod_finite hd (support_monotone_support_decomposition_orthogonality (F.J_subset_K_succ n) (F.c_n_in_supported_by_K_at_J_n h_13 n)) (support_monotone_support_decomposition_orthogonality (F.K_monotone n) (F.cone_construction_forms_cone h_13 n))
    (supported_by_K_only_is_submodule I').zero ((supported_by_K_only_is_submodule I').smul t z hz)).2.2
  rw [op_zero_right, zero_add_left] at e
  rw [e, op_commutativity (F.c n), P_succ_recurrence]

theorem filter_membership_union_scaled (n : ℕ) (t : ℝ≥0) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (F.K n ∪ I') (F.P n ⊞₂ t • z) :=
  (indexed_fixed_set_nonempty_closed _).1.box _ ((F.cone_construction_forms_cone h_13 n).2.mono Finset.subset_union_left) _
    (((supported_by_K_only_is_submodule I').smul t z hz).mono Finset.subset_union_right)

theorem dist_scaled_squared_formula (N : ℕ) : dist (F.s z N) ((N : ℝ≥0) • z) ^ 2 = N * norm_from_origin y ^ 2 := by
  have e := (prod_finite (F.K_disjoint_I N) (F.cone_construction_forms_cone h_13 N) (supported_by_K_is_submodule _).zero
    ((supported_by_K_only_is_submodule I').smul (N : ℝ≥0) z hz) ((supported_by_K_only_is_submodule I').smul (N : ℝ≥0) z hz)).1
  rw [zero_add_left, dist_self] at e
  unfold s
  rw [e, ← F.P_norm_squared_eq_n_times_y h_13 N]
  simp [norm_from_origin]

omit h_13 in
theorem a_equals_sigma_shifted (n : ℕ) : F.a z n = F.σ n • (y ⊞₂ z) := by
  rw [smul_add_distributive, F.span_implies hz]; rfl

omit h_13 hz in
theorem s_one_equals_a_zero (z : h.W.M.F) : F.s z 1 = F.a z 0 := by
  unfold s a
  rw [show F.P 1 = F.P 0 ⊞₂ F.c 0 from rfl, P_zero_eq_zero, zero_add_left]
  simp

omit h_13 hz in
theorem scaled_s_membership {z : h.W.M.F} {r o : ℝ} (r_eq_aeval_ratio : approximable_within_error h r o y) (h_witness_12 : approximable_within_error h r o z) {n : ℕ} (hn : 1 ≤ n) :
    approximable_within_error h (2 * r) (2 * o) (((n : ℝ≥0)⁻¹) • F.s z n) := by
  obtain ⟨y₀, hy₀, hdy⟩ := r_eq_aeval_ratio
  obtain ⟨z₀, hz₀, det_nonzero⟩ := h_witness_12
  set Q : ℕ → h.W.M.F := probabilistic_independence_bounds.average_in_convex_set fun j => F.σ j • y₀ with hQ
  have hQR : ∀ k : ℕ, step_function_threshold_probabilistic_independence_bounds (Q k) (k * r) := by
    intro k
    induction k with
    | zero =>
      have := hy₀.smul 0
      rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at this
      simpa [hQ, probabilistic_independence_bounds.average_in_convex_set] using this
    | succ k ih =>
      have hk : step_function_threshold_probabilistic_independence_bounds (F.σ k • y₀) r := by
        rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact submodule_measure_validity.action_preserves_rat_bound h _ hy₀
      have := ih.box hk
      rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
      exact this
  have hq_exists : ∀ k : ℕ, dist (F.P k) (Q k) ≤ k * o := by
    intro k
    induction k with
    | zero => simp [P_zero_eq_zero, hQ, probabilistic_independence_bounds.average_in_convex_set]
    | succ k ih =>
      calc dist (F.P (k + 1)) (Q (k + 1)) ≤ dist (F.P k) (Q k) + dist (F.c k) (F.σ k • y₀) :=
            op_lipschitz _ _ _ _
        _ ≤ k * o + o := by
            have : dist (F.c k) (F.σ k • y₀) = dist y y₀ := _root_.dist_smul _ _ _
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * o := by push_cast; ring
  have quadratic_form_real_part_nonnegativity : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨((n : ℝ≥0)⁻¹) • (Q n ⊞₂ (n : ℝ≥0) • z₀), ?_, ?_⟩
  · have := ((hQR n).box (hz₀.smul (n : ℝ≥0))).smul ((n : ℝ≥0)⁻¹)
    convert this using 1
    push_cast
    field_simp
    ring
  · rw [normed_smul_metric_space.dist_smul_nnreal]
    have h1 : dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀) ≤ n * o + n * o := by
      unfold s
      calc _ ≤ dist (F.P n) (Q n) + dist ((n : ℝ≥0) • z) ((n : ℝ≥0) • z₀) := op_lipschitz _ _ _ _
        _ ≤ n * o + n * o := by
            rw [normed_smul_metric_space.dist_smul_nnreal]
            have := hq_exists n
            push_cast
            nlinarith [dist_nonneg (x := z) (y := z₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀)
        ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * o + n * o) := by gcongr
      _ = 2 * o := by push_cast; field_simp; ring

end decomposition_data_support_decomposition_orthogonality

end spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality
