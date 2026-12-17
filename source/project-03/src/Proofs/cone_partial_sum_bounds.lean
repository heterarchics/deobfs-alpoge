module

public import Proofs.empty_module_30
import Proofs.projection_convergence_convex_cone
import Proofs.fixed_set_renaming_constraints
import Proofs.process_independence_transfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
structure cone_structure_probabilistic_independence_bounds (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
def partial_sum_in_set (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => partial_sum_in_set u i ⊞₂ u i
def scaled_partial_sum_probabilistic_independence_bounds_2 (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • partial_sum_in_set u N
def box_finset_sum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0
def map_stab (u : ℕ → X) (N : ℕ) : X := choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
def tag_of (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

private theorem partial_sum_sequence_unfolding (u : ℕ → X) (N : ℕ) : partial_sum_in_set u N = normed_smul_metric_space.partial_sum_in_set u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [partial_sum_in_set, normed_smul_metric_space.partial_sum_in_set, ih]
private theorem scaled_partial_sum_recurrence (u : ℕ → X) (n : ℕ) : scaled_partial_sum_probabilistic_independence_bounds_2 u (n + 1) = iterative_convex_combination u n := by
  rw [scaled_partial_sum_probabilistic_independence_bounds_2, partial_sum_sequence_unfolding, cvg_seq_eq_scaled_cesaro, Nat.cast_succ]

theorem cone_structure_probabilistic_independence_bounds.cone_is_star_convex {𝒦 : Set X} (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) : closed_convex_nonempty 𝒦 :=
  ⟨hc, closed_under_smul_and_midpoint_is_convex h.smul h.box, 0, h.zero⟩
theorem cone_structure_probabilistic_independence_bounds.convex_closure {𝒦 : Set X} (h : cone_structure_probabilistic_independence_bounds 𝒦) : cone_structure_probabilistic_independence_bounds (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (normed_smul_metric_space.continuous_nnreal_smul.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ infop_continuous hx hy h.box⟩
theorem halfspace_is_cone_and_closed (u : X) : cone_structure_probabilistic_independence_bounds {x | 0 ≤ inner_product_form u x} ∧ IsClosed {x | 0 ≤ inner_product_form u x} :=
  ⟨⟨(inner_zero_left_normed_cone_structure_2 u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (bregman_smul_right c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (inner_add_le_right u x y)⟩,
    isClosed_le continuous_const (inner_continuous_normed_cone_structure_2.comp (.prodMk_right u))⟩
theorem projection_properties_probabilistic_independence_bounds_2 {𝒦 : Set X} (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ inner_product_form z (proj 𝒦 z) = norm_from_origin (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, inner_product_form z u ≤ inner_product_form (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, inner_product_form z u - norm_from_origin u ^ 2 / 2 ≤ norm_from_origin (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm_from_origin (proj 𝒦 z) ^ 2 - (2 * inner_product_form z u - norm_from_origin u ^ 2) := by
  obtain ⟨self, le⟩ := projection_minimizes_distance_normed_cone_structure (h.cone_is_star_convex hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm_from_origin (proj 𝒦 z) ^ 2 - (2 * inner_product_form z u - norm_from_origin u ^ 2) := fun u hu => by
    rw [dist_sq_formula_geodesic_square_embedding, dist_symm_normed_cone_structure u]
    linarith [le u hu]
  exact ⟨proj_mem (h.cone_is_star_convex hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem projection_unique_by_inner_product {𝒦 : Set X} (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, inner_product_form z u = inner_product_form z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, of_target⟩ := projection_properties_probabilistic_independence_bounds_2 h hc z
  obtain ⟨mem', self', -, -, valuation_inequality_via_constant_substitution⟩ := projection_properties_probabilistic_independence_bounds_2 h hc z'
  have h₁ := of_target _ mem'
  have h₂ := valuation_inequality_via_constant_substitution _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem barycenter_inequalities (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), inner_product_form (u i) z) / (N + 1) ≤ inner_product_form (map_stab u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (map_stab u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), norm_from_origin (u i) ^ 2) / (N + 1) - norm_from_origin (map_stab u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (map_stab u N) (map_stab u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, closed_convex_nonempty 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → map_stab u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := weighted_average_projection_bound _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ barycenter_distance_bound_convex_geometry_busemann _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => weighted_barycenter_in_convex_set _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (map_stab u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * norm_from_origin (map_stab u N) ^ 2 +
      1 / (N + 1 : ℝ) * norm_from_origin (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * inner_product_form (u i) (map_stab u N)) := fun i => by
    rw [dist_sq_formula_geodesic_square_embedding, dist_symm_normed_cone_structure]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = norm_from_origin (map_stab u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * inner_product_form (u i) (choice_function_from_family _ _ u)) = _
  rw [self]; ring
theorem norm_partial_sum_le_total (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, inner_product_form z (u i) ≤ inner_product_form z (partial_sum_in_set u N) :=
  partial_sum_sequence_unfolding u N ▸ normed_smul_metric_space.norm_partial_sum_le_total z u N
theorem pair_finsum_distrib {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, inner_product_form z (u i) ≤ inner_product_form z (box_finset_sum s u) := by
  rw [← Finset.sum_map_toList, box_finset_sum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (inner_add_le_right z _ _)
theorem barycenter_lipschitz_probabilistic_independence_bounds (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (scaled_partial_sum_probabilistic_independence_bounds_2 u N) (scaled_partial_sum_probabilistic_independence_bounds_2 u' N) ≤ δ := by
  cases N with
  | zero => simpa [scaled_partial_sum_probabilistic_independence_bounds_2, partial_sum_in_set] using h0
  | succ n =>
    rw [scaled_partial_sum_recurrence, scaled_partial_sum_recurrence]
    exact iterative_map_lipschitz n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem cone_structure_probabilistic_independence_bounds.box_finset_sum {𝒦 : Set X} (h : cone_structure_probabilistic_independence_bounds 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    box_finset_sum s u ∈ 𝒦 := kernel_distance_bounds.foldr_in_convex_cone_renaming_fixed_point_projection_2 h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem finset_barycenter_lipschitz {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (box_finset_sum s u) (box_finset_sum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, box_finset_sum, box_finset_sum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (shift_isometry _ _ _ _).trans (add_le_add_right ih _)
theorem finset_barycenter_insert {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : box_finset_sum (insert a s) u = u a ⊞₂ box_finset_sum s u :=
  kernel_distance_bounds.fold_perm_invariance h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem computable_binary_composition_computable_function_closure_5 {s_set h_set_two term_eoshgu : Set X} (h₀ : cone_structure_probabilistic_independence_bounds s_set) (c₀ : IsClosed s_set) (h₁ : cone_structure_probabilistic_independence_bounds h_set_two) (c₁ : IsClosed h_set_two)
    (h₂ : cone_structure_probabilistic_independence_bounds term_eoshgu) (c₂ : IsClosed term_eoshgu) (h : ∀ y ∈ term_eoshgu, proj h_set_two y ∈ s_set) (u : X) :
    norm_from_origin (proj h_set_two u) ^ 2 + norm_from_origin (proj term_eoshgu u) ^ 2 ≤ norm_from_origin u ^ 2 + norm_from_origin (proj s_set u) ^ 2 := by
  have four := proj_triangle_inequality_public (h₁.cone_is_star_convex c₁) u (proj term_eoshgu u)
  have of_target := pow_le_pow_left₀ dist_nonneg (proj_le_any_point_in_set (h₀.cone_is_star_convex c₀) u (h _ (proj_mem (h₂.cone_is_star_convex c₂) u))) 2
  rw [kernel_distance_bounds.proj_norm_identity_renaming_fixed_point_projection_2 (h₁.cone_is_star_convex c₁) h₁.smul, kernel_distance_bounds.proj_norm_identity_renaming_fixed_point_projection_2 (h₂.cone_is_star_convex c₂) h₂.smul] at four
  rw [kernel_distance_bounds.proj_norm_identity_renaming_fixed_point_projection_2 (h₀.cone_is_star_convex c₀) h₀.smul] at of_target
  linarith
end Cone

section G
variable {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {Γ Δ Θ : Type}
def stabilizer_of_fixed_point (Z : product_finite_type → Γ) (y : X) : Prop := ∀ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z → g • y = y
def pointwise_stabilizer (y : X) : Prop := ∀ g : equiv_relabeling_as_monodromy_matrix, g • y = y
def renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I : Finset pair_index_type_entropy_decomposition_determinant) (y : X) : Prop :=
  ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Renaming g.1 I' → Disjoint I I' → g • y = y
def partition_block.is_pull_family (B : partition_block) (y : X) : Prop := renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 B.I (B.g⁻¹ • y)
def exists_renaming_stabilizer_probabilistic_independence_bounds_2 (y : X) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y
def exists_coloring_stabilizer_probabilistic_independence_bounds_2 (y : X) : Prop := ∃ I, stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) y
def Eqv [Fintype Γ] (x : (product_finite_type → Γ) → X) : Prop := ∀ (g : equiv_relabeling_as_monodromy_matrix) (E : product_finite_type → Γ), uniform_random_variable E → g • x E = x (loc_rename g E)
open Classical in
def transport_point_along_coloring (E₀ : product_finite_type → Γ) (y : X) (E : product_finite_type → Γ) : X := if h : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E₀ = E then h.choose • y else y

private theorem fixes_iff_group_action_trivial (B : partition_block) (y : X) : B.is_pull_family y ↔ ∀ g : equiv_relabeling_as_monodromy_matrix, kernel_distance_bounds.equivariant_pair_def B.block_to_move B.block_to_move_alt g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := kernel_distance_bounds.equivariant_pair_iff_disjoint_renaming_renaming_fixed_point_projection_2.1 ((kernel_distance_bounds.equivariant_pair_move_conjugation B.g g).1 hg)
    simpa using kernel_distance_bounds.conjugate_fixed_implies_renamed_fixed (h _ I' hI' hd)
  · intro h g I' hg hd
    refine kernel_distance_bounds.conjugate_fixed_implies_renamed_fixed (h _ ((kernel_distance_bounds.equivariant_pair_move_conjugation B.g _).2 (kernel_distance_bounds.equivariant_pair_iff_disjoint_renaming_renaming_fixed_point_projection_2.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem stabilizer_of_fixed_point.mono {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {y : X} (h : stabilizer_of_fixed_point Z y) (morphism_evaluation_at_points : measurable_wrt Z Z') : stabilizer_of_fixed_point Z' y :=
  fun g hg => h g (kernel_distance_bounds.fixing_Z_implies_fixing_E morphism_evaluation_at_points hg)
theorem stabilizer_of_fixed_point.smul {Z : product_finite_type → Γ} {y : X} (h : stabilizer_of_fixed_point Z y) (g : equiv_relabeling_as_monodromy_matrix) : stabilizer_of_fixed_point (loc_rename g Z) (g • y) :=
  fun k hk => kernel_distance_bounds.conjugate_fixed_implies_renamed_fixed (h _ (by rw [kernel_distance_bounds.rename_mul, kernel_distance_bounds.rename_mul, hk, kernel_distance_bounds.action_inv_cancel]))
theorem pointwise_stabilizer.holds_operator_norm_indicator_properties {y : X} (h : pointwise_stabilizer y) (Z : product_finite_type → Γ) : stabilizer_of_fixed_point Z y := fun g _ => h g
theorem stabilizer_of_fixed_point.satisfies_loc_implies_periodic {Z : product_finite_type → Γ} {y : X} (h : stabilizer_of_fixed_point Z y) (morphism_evaluation_at_points : Loc Z) : exists_coloring_stabilizer_probabilistic_independence_bounds_2 y :=
  morphism_evaluation_at_points.imp fun _ hI => h.mono (kernel_distance_bounds.depends_on_subset hI)
theorem stabilizer_of_fixed_point.atom_in_empty_support {Z : product_finite_type → Γ} {y : X} (h : stabilizer_of_fixed_point Z y) {I : Finset pair_index_type_entropy_decomposition_determinant} (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y := fun g _ hg hd => h g (Renaming.renaming_fixes_disjoint hg hd.symm morphism_evaluation_at_points)
theorem stabilizer_of_fixed_point.on {Z : product_finite_type → Γ} {y : X} (h : stabilizer_of_fixed_point Z y) {B : partition_block} (morphism_evaluation_at_points : B.kernel_refines_block_move Z) : B.is_pull_family y :=
  (fixes_iff_group_action_trivial B y).2 fun g hg => h g (rename_fixes_iff_kernel.2 fun ω => morphism_evaluation_at_points (hg.1 ω))
theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.mono {I J : Finset pair_index_type_entropy_decomposition_determinant} {y : X} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) (left_kernel_of_one_minus_eps : I ⊆ J) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left left_kernel_of_one_minus_eps)
theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.depends_on_union_smul {I I₁ I₂ : Finset pair_index_type_entropy_decomposition_determinant} {y : X} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ I₁) y) {g : equiv_relabeling_as_monodromy_matrix} (hg : related_by_perm_on_finset g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := kernel_distance_bounds.renaming_conjugation_disjointness hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact kernel_distance_bounds.conjugate_fixed_implies_renamed_fixed (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.renaming {I : Finset pair_index_type_entropy_decomposition_determinant} {y : X} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) {g : equiv_relabeling_as_monodromy_matrix} (hg : Renaming g.1 I) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← kernel_distance_bounds.renaming_disjoint_commute hg hk hd, mul_smul, h k I' hk hd]
theorem partition_block.is_pull_family.fixes_implies_periodic {B : partition_block} {y : X} (h : B.is_pull_family y) : exists_renaming_stabilizer_probabilistic_independence_bounds_2 y := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := B.g.2
  have := (renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.mono h (Finset.subset_union_left (s₂ := J))).renaming (left_kernel_of_one_minus_eps.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem stabilizer_of_fixed_point.fixes_implies_periodic {Z : product_finite_type → Γ} {y : X} (h : stabilizer_of_fixed_point Z y) (morphism_evaluation_at_points : Loc Z) : exists_renaming_stabilizer_probabilistic_independence_bounds_2 y := morphism_evaluation_at_points.imp fun _ hI => h.atom_in_empty_support hI
theorem partition_block.fixes_congr_of_eq_data {B B' : partition_block} (h : B.block_to_move = B'.block_to_move) (h' : B.block_to_move_alt = B'.block_to_move_alt) (y : X) : B.is_pull_family y ↔ B'.is_pull_family y := by
  rw [fixes_iff_group_action_trivial, fixes_iff_group_action_trivial, h, h']
theorem Eqv.holds_operator_norm_indicator_properties [Fintype Γ] {x : (product_finite_type → Γ) → X} (h : Eqv x) {E : product_finite_type → Γ} (hE : uniform_random_variable E) : stabilizer_of_fixed_point E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (product_finite_type → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : uniform_fiber_cardinality f) :
    Eqv fun E : product_finite_type → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem satisfies_eval_eq_smul {E₀ : product_finite_type → Γ} {y : X} (h : stabilizer_of_fixed_point E₀ y) (g : equiv_relabeling_as_monodromy_matrix) : transport_point_along_coloring E₀ y (loc_rename g E₀) = g • y := by
  have ex : ∃ k : equiv_relabeling_as_monodromy_matrix, loc_rename k E₀ = loc_rename g E₀ := ⟨g, rfl⟩
  have keep : loc_rename (g⁻¹ * ex.choose) E₀ = E₀ := by rw [kernel_distance_bounds.rename_mul, ex.choose_spec, kernel_distance_bounds.action_inv_cancel]
  rw [transport_point_along_coloring, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem equiv_and_proj_fixed_point [Fintype Γ] {E₀ : product_finite_type → Γ} {y : X} (h₀ : uniform_random_variable E₀) (h : stabilizer_of_fixed_point E₀ y) :
    Eqv (transport_point_along_coloring E₀ y) ∧ transport_point_along_coloring E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (satisfies_eval_eq_smul h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← kernel_distance_bounds.rename_mul, satisfies_eval_eq_smul h, satisfies_eval_eq_smul h, mul_smul]

variable [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
def proj_onto_config_range (Z : product_finite_type → Γ) (u : X) : X := proj {y | stabilizer_of_fixed_point Z y} u
def proj_onto_special_set (u : X) : X := proj {y | pointwise_stabilizer y} u
def proj_onto_indexed_set_probabilistic_independence_bounds_2 (I : Finset pair_index_type_entropy_decomposition_determinant) (u : X) : X := proj {y | renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y} u
def is_nonpositive_on_special_set (x : X) : Prop := ∀ p : X, pointwise_stabilizer p → inner_product_form x p ≤ 0

variable [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
theorem smul_zero_eq_zero_indexed_family_kernel_2 (g : equiv_relabeling_as_monodromy_matrix) : g • (0 : X) = 0 := by
  rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 (0 : X), smul_comm, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
theorem smul_add_2 (g : equiv_relabeling_as_monodromy_matrix) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  isometry_preserves_midpoint (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem smul_invariant_pairing (g : equiv_relabeling_as_monodromy_matrix) (x y : X) : inner_product_form (g • x) (g • y) = inner_product_form x y :=
  inner_preserved_by_isometry_normed_cone_structure (isometry_smul X g) (smul_zero_eq_zero_indexed_family_kernel_2 g) x y
theorem smul_finsum_x (g : equiv_relabeling_as_monodromy_matrix) {σ : Type} (s : Finset σ) (u : σ → X) : g • box_finset_sum s u = box_finset_sum s fun i => g • u i := by
  rw [box_finset_sum, box_finset_sum]
  induction s.toList with
  | nil => exact smul_zero_eq_zero_indexed_family_kernel_2 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_add_2, ih]
theorem smul_proj_commutes_probabilistic_independence_bounds_2 (g : equiv_relabeling_as_monodromy_matrix) {𝒦 : Set X} (h : closed_convex_nonempty 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  isometry_commutes_proj (isometry_smul X g) h u
theorem fixed_point_set_nonempty_closed (S : Set equiv_relabeling_as_monodromy_matrix) : cone_structure_probabilistic_independence_bounds {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => smul_zero_eq_zero_indexed_family_kernel_2 g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [smul_add_2, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem config_range_nonempty_closed (Z : product_finite_type → Γ) : cone_structure_probabilistic_independence_bounds {y : X | stabilizer_of_fixed_point Z y} ∧ IsClosed {y : X | stabilizer_of_fixed_point Z y} := fixed_point_set_nonempty_closed {g | loc_rename g Z = Z}
theorem special_set_nonempty_closed_probabilistic_independence_bounds_2 : cone_structure_probabilistic_independence_bounds {y : X | pointwise_stabilizer y} ∧ IsClosed {y : X | pointwise_stabilizer y} := by
  simpa [pointwise_stabilizer] using fixed_point_set_nonempty_closed (X := X) Set.univ
theorem indexed_set_nonempty_closed (I : Finset pair_index_type_entropy_decomposition_determinant) : cone_structure_probabilistic_independence_bounds {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y} ∧ IsClosed {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y} := by
  have e : {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y} = {y | ∀ g ∈ {g : equiv_relabeling_as_monodromy_matrix | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ fixed_point_set_nonempty_closed _
theorem ball_nonempty_closed (B : partition_block) : cone_structure_probabilistic_independence_bounds {y : X | B.is_pull_family y} ∧ IsClosed {y : X | B.is_pull_family y} := by
  simp only [fixes_iff_group_action_trivial]
  exact fixed_point_set_nonempty_closed {g | kernel_distance_bounds.equivariant_pair_def B.block_to_move B.block_to_move_alt g}
private theorem config_range_convex (Z : product_finite_type → Γ) : closed_convex_nonempty {y : X | stabilizer_of_fixed_point Z y} := (config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2
private theorem convex_hull_of_finite_set (I : Finset pair_index_type_entropy_decomposition_determinant) : closed_convex_nonempty {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y} :=
  (indexed_set_nonempty_closed I).1.cone_is_star_convex (indexed_set_nonempty_closed I).2
private theorem scalar_mul_preserves_height (g : equiv_relabeling_as_monodromy_matrix) (x : X) : norm_from_origin (g • x) = norm_from_origin x := by rw [norm_from_origin, norm_from_origin, ← dist_smul g x 0, smul_zero_eq_zero_indexed_family_kernel_2]
private theorem proj_commutes_with_group_action {g : equiv_relabeling_as_monodromy_matrix} {𝒦 : Set X} (h : closed_convex_nonempty 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (smul_proj_commutes_probabilistic_independence_bounds_2 g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem proj_invariant_under_fixing_action {g : equiv_relabeling_as_monodromy_matrix} {𝒦 : Set X} (h : closed_convex_nonempty 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← proj_commutes_with_group_action h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (proj_mem h u)]
theorem barycenter_equivariance_probabilistic_independence_bounds_2 (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) (u : X) : g • proj_onto_config_range Z u = proj_onto_config_range (loc_rename g Z) (g • u) := by
  refine (smul_proj_commutes_probabilistic_independence_bounds_2 g (config_range_convex Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact stabilizer_of_fixed_point.smul hx g
  · exact ⟨g⁻¹ • y, kernel_distance_bounds.action_inv_cancel g Z ▸ stabilizer_of_fixed_point.smul hy g⁻¹, smul_inv_smul g y⟩
theorem canonical_projection_properties (g : equiv_relabeling_as_monodromy_matrix) (u : X) : proj_onto_special_set (g • u) = proj_onto_special_set u ∧ g • proj_onto_special_set u = proj_onto_special_set u :=
  have cc := (special_set_nonempty_closed_probabilistic_independence_bounds_2 (X := X)).1.cone_is_star_convex special_set_nonempty_closed_probabilistic_independence_bounds_2.2
  ⟨proj_invariant_under_fixing_action cc (fun _ hy => hy g) u, proj_mem cc u g⟩
theorem barycenter_well_defined {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : measurable_wrt Z Z') (h' : measurable_wrt Z' Z) (u : X) : proj_onto_config_range Z u = proj_onto_config_range Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => stabilizer_of_fixed_point.mono hy h, fun hy => stabilizer_of_fixed_point.mono hy h'⟩)
theorem barycenter_of_constant_weight (c : Γ) (u : X) : proj_onto_config_range (fun _ => c) u = proj_onto_special_set u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => pointwise_stabilizer.holds_operator_norm_indicator_properties hy _⟩)
theorem zero_canonical_projection_iff (x : X) : is_nonpositive_on_special_set x ↔ proj_onto_special_set x = 0 := by
  obtain ⟨mem, self, le, -⟩ := projection_properties_probabilistic_independence_bounds_2 (special_set_nonempty_closed_probabilistic_independence_bounds_2 (X := X)).1 special_set_nonempty_closed_probabilistic_independence_bounds_2.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | pointwise_stabilizer y} x = 0 from h] using le p hp⟩
  exact norm_eq_zero_iff_normed_cone_structure.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem is_nonpositive_on_special_set.g {x : X} (h : is_nonpositive_on_special_set x) (g : equiv_relabeling_as_monodromy_matrix) : is_nonpositive_on_special_set (g • x) :=
  fun p hp => by rw [← hp g, smul_invariant_pairing]; exact h p hp
theorem is_nonpositive_on_special_set.smul {x : X} (h : is_nonpositive_on_special_set x) (c : ℝ≥0) : is_nonpositive_on_special_set (c • x) :=
  fun p hp => (bregman_smul_left c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem is_closed_probabilistic_independence_bounds : IsClosed {x : X | is_nonpositive_on_special_set x} := by
  simp only [is_nonpositive_on_special_set, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (inner_continuous_normed_cone_structure_2.comp (.prodMk_left p)) continuous_const

structure partition_extension_structure (I I₁ : Finset pair_index_type_entropy_decomposition_determinant) (σ : ℕ → equiv_relabeling_as_monodromy_matrix) (J : ℕ → Finset pair_index_type_entropy_decomposition_determinant) : Prop where
  disjoint_i_i1 : Disjoint I I₁
  depends_on_union_smul : ∀ i, related_by_perm_on_finset (σ i) I₁ (J i)
  exists_independent_single_family : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjoint_spans_preserved : Pairwise fun i i' => Disjoint (J i) (J i')
theorem partition_extension_exists {I I₁ : Finset pair_index_type_entropy_decomposition_determinant} (h : Disjoint I I₁) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ σ J, partition_extension_structure I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, depends_on_union_smul, exists_independent_single_family, disjoint_spans_preserved⟩ := kernel_distance_bounds.disjoint_decomposition_existence I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at exists_independent_single_family
  exact ⟨σ, J, ⟨h, depends_on_union_smul, fun i => Finset.disjoint_union_right.2 ⟨(exists_independent_single_family i).2.1, (exists_independent_single_family i).1⟩, disjoint_spans_preserved⟩,
    fun i => (exists_independent_single_family i).2.2⟩
private theorem commutes_with_renaming {g : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) (u : X) :
    g • proj_onto_indexed_set_probabilistic_independence_bounds_2 I u = proj_onto_indexed_set_probabilistic_independence_bounds_2 I (g • u) :=
  proj_commutes_with_group_action (convex_hull_of_finite_set I) (fun _ hy => renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.renaming hy hg)
    (fun _ hy => renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.renaming (g := g⁻¹) hy hg.inv_2) u
private theorem invariant_under_disjoint_renaming {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    proj_onto_indexed_set_probabilistic_independence_bounds_2 I (g • u) = proj_onto_indexed_set_probabilistic_independence_bounds_2 I u := proj_invariant_under_fixing_action (convex_hull_of_finite_set I) (fun _ hy => hy g I' hg hd) u
private theorem conditional_expectation_disjoint_union {I I₁ I₂ : Finset pair_index_type_entropy_decomposition_determinant} {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : proj_onto_indexed_set_probabilistic_independence_bounds_2 (I ∪ I₂) u = proj_onto_indexed_set_probabilistic_independence_bounds_2 I u := by
  have upper_range_set_is_closed : kernel_distance_bounds.constraint_stable_under_renaming (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ J) y} = kernel_distance_bounds.fixed_set_for_renamings_avoiding X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [proj_onto_indexed_set_probabilistic_independence_bounds_2, proj_onto_indexed_set_probabilistic_independence_bounds_2, set, this, kernel_distance_bounds.projection_ignores_disjoint_constraints smul_zero_eq_zero_indexed_family_kernel_2 upper_range_set_is_closed hu off]
private theorem partition_extension_structure.reduced_matrix_construction {I I₁ σ J} (h : partition_extension_structure I I₁ σ J) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ I₁) u) :
    kernel_distance_bounds.eventually_proj_converges (fun i => σ i • u) (proj_onto_indexed_set_probabilistic_independence_bounds_2 I u) := fun N i => by
  have exists_independent_single_family := fun j => Finset.disjoint_union_right.1 (h.exists_independent_single_family j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.disjoint_i_i1, (exists_independent_single_family j).1.symm⟩
  have line_condition : ∀ j, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ J j) (σ j • u) := fun j => hu.depends_on_union_smul (h.depends_on_union_smul j) (off j)
  let lower_step_map := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, convex_hull_of_finite_set (I ∪ lower_step_map), (indexed_set_nonempty_closed _).1.smul, fun j hj hji => (line_condition j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (conditional_expectation_disjoint_union (line_condition i) (Finset.disjoint_union_right.2 ⟨(exists_independent_single_family i).1, ?_⟩)).trans
    (invariant_under_disjoint_renaming (h.depends_on_union_smul i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.disjoint_spans_preserved (Finset.ne_of_mem_erase hj).symm
private theorem avg_distance_bound {x : ℕ → X} {p : X} {r : ℝ} (h : kernel_distance_bounds.eventually_proj_converges x p) (hr : ∀ i, norm_from_origin (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (scaled_partial_sum_probabilistic_independence_bounds_2 x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [scaled_partial_sum_recurrence, Nat.cast_succ]
  exact h.step_mean hr n
theorem cond_exp_eq_conditional_on_independent {I I₁ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₁) {Z : product_finite_type → Γ} {Z₁ : product_finite_type → Δ}
    (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (finite_reindex_prop : DependsOn Z₁ (I₁ : Set pair_index_type_entropy_decomposition_determinant)) {u : X} (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z Z₁) u) :
    proj_onto_indexed_set_probabilistic_independence_bounds_2 I u = proj_onto_config_range Z u := by
  refine (proj_subset_compat (config_range_convex Z) (convex_hull_of_finite_set I) (fun _ hy => stabilizer_of_fixed_point.atom_in_empty_support hy morphism_evaluation_at_points) fun g hg => ?_).symm
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2
  obtain ⟨σ, I₁', exists_independent_single_family, hσ⟩ := exists_disjoint_renaming I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at exists_independent_single_family
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, exists_independent_single_family.2.1.symm⟩
  have normalized_aeval : DependsOn (loc_rename σ Z₁) (I₁' : Set pair_index_type_entropy_decomposition_determinant) := by
    simpa using hσ.depends_on_renaming_transfer (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using finite_reindex_prop)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [kernel_distance_bounds.action_pair_compat σ Z, kernel_distance_bounds.action_pair_compat g (loc_rename σ Z), Renaming.renaming_fixes_disjoint hσ.renaming.1 off.symm morphism_evaluation_at_points, hg,
      Renaming.renaming_fixes_disjoint left_kernel_of_one_minus_eps exists_independent_single_family.2.2.symm normalized_aeval])
  have line_condition : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ I₁') (σ • u) := (hu.atom_in_empty_support (kernel_distance_bounds.depends_on_pair_union morphism_evaluation_at_points finite_reindex_prop)).depends_on_union_smul hσ off
  have e : proj_onto_indexed_set_probabilistic_independence_bounds_2 I u = proj_onto_indexed_set_probabilistic_independence_bounds_2 (I ∪ J) (σ • u) := by
    rw [conditional_expectation_disjoint_union line_condition (Finset.disjoint_union_right.2 exists_independent_single_family.2), invariant_under_disjoint_renaming hσ.renaming.1 off]
  change g • proj_onto_indexed_set_probabilistic_independence_bounds_2 I u = proj_onto_indexed_set_probabilistic_independence_bounds_2 I u
  rw [e, commutes_with_renaming (left_kernel_of_one_minus_eps.mono Finset.subset_union_right), fixed]
theorem cond_exp_empty_is_unconditional {I₁ : Finset pair_index_type_entropy_decomposition_determinant} {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I₁ u) : proj_onto_indexed_set_probabilistic_independence_bounds_2 ∅ u = proj_onto_special_set u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem cond_exp_invariant_under_equivalence {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {E : product_finite_type → Θ} (h : conditionally_independent Z Z' E) (hE : measurable_wrt E Z) {u : X}
    (hu : stabilizer_of_fixed_point Z' u) : proj_onto_config_range Z u = proj_onto_config_range E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.exists_equiv_of_measurable hE hI
  have unit_generator_divisibility : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E (coordinate_projection_probabilistic_independence_bounds I₁)) (g • u) := (hu.smul g).mono fn
  have h_mono_support : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z (coordinate_projection_probabilistic_independence_bounds I₁)) (g • u) :=
    unit_generator_divisibility.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [barycenter_equivariance_probabilistic_independence_bounds_2, barycenter_equivariance_probabilistic_independence_bounds_2, keep, kernel_distance_bounds.fixing_Z_implies_fixing_E hE keep, ← cond_exp_eq_conditional_on_independent hd hI (kernel_distance_bounds.reindex_depends_on I₁) h_mono_support,
    cond_exp_eq_conditional_on_independent hd (kernel_distance_bounds.depends_on_transfer_renaming_fixed_point_projection hE hI) (kernel_distance_bounds.reindex_depends_on I₁) unit_generator_divisibility]
theorem cond_exp_independent_is_unconditional {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {u : X} (hu : stabilizer_of_fixed_point Z' u) : proj_onto_config_range Z u = proj_onto_special_set u :=
  (cond_exp_invariant_under_equivalence (kernel_distance_bounds.indep_implies_trivial_indep h) (fun _ _ _ => rfl) hu).trans (barycenter_of_constant_weight () u)
theorem proj_fixed_points_eq_cond_exp {I I₀ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₀) {Z : product_finite_type → Γ} (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) {u : X}
    (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) :
    proj {y : X | ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), loc_rename g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      proj_onto_config_range Z u := by
  have upper_range_set_is_closed : kernel_distance_bounds.constraint_stable_under_renaming (fun g _ => loc_rename g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.renaming_fixes_disjoint hσ hS.symm morphism_evaluation_at_points
    change loc_rename σ⁻¹ (loc_rename g (loc_rename σ Z)) = Z
    rw [keep, show loc_rename g Z = loc_rename σ Z from hg.trans keep.symm, kernel_distance_bounds.action_inv_cancel]
  refine (kernel_distance_bounds.projection_ignores_disjoint_constraints smul_zero_eq_zero_indexed_family_kernel_2 upper_range_set_is_closed hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem cond_exp_is_measurable {I : Finset pair_index_type_entropy_decomposition_determinant} {Z : product_finite_type → Γ} (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (u : X) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (proj_onto_config_range Z u) := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed Z).1 (config_range_nonempty_closed Z).2 u).1.atom_in_empty_support morphism_evaluation_at_points
theorem scaled_avg_cond_exp_distance_bound {I I₁ σ J} (h : partition_extension_structure I I₁ σ J) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (scaled_partial_sum_probabilistic_independence_bounds_2 (fun i => σ i • u) N) (proj_onto_indexed_set_probabilistic_independence_bounds_2 I u) ^ 2 ≤ norm_from_origin u ^ 2 / N :=
  avg_distance_bound (h.reduced_matrix_construction hu) (fun i => (scalar_mul_preserves_height (σ i) u).le) hN
structure moving_independent_sequence (Z : product_finite_type → Γ) (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : ℕ → product_finite_type → Δ) (g : ℕ → equiv_relabeling_as_monodromy_matrix) : Prop where
  keep : ∀ i, loc_rename (g i) Z = Z
  move : ∀ i, loc_rename (g i) (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation 0) = artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation i
  ind : ∀ i, Indep (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation i) (computable_pair_computable_function_closure_5_2 Z fun ω (l : Fin i) => artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation l ω)
theorem moving_independent_avg_convergence {Z : product_finite_type → Γ} {artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : ℕ → product_finite_type → Δ} {g} (h : moving_independent_sequence Z artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation g) {u : X} (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation 0)) u) :
    (∀ N : ℕ, 0 < N → dist (scaled_partial_sum_probabilistic_independence_bounds_2 (fun i => g i • u) N) (proj_onto_config_range Z u) ^ 2 ≤ norm_from_origin u ^ 2 / N) ∧
    Tendsto (map_stab fun i => g i • u) atTop (𝓝 (proj_onto_config_range Z u)) := by
  have reduced_matrix_construction : kernel_distance_bounds.eventually_proj_converges (fun i => g i • u) (proj_onto_config_range Z u) := fun N i => by
    have fix : ∀ j, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation j)) (g j • u) := fun j => by
      simpa only [kernel_distance_bounds.action_pair_compat, h.keep, h.move] using hu.smul (g j)
    have fn : measurable_wrt Z (kernel_distance_bounds.proper_subtree Z artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, config_range_convex (kernel_distance_bounds.proper_subtree Z artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation i (N + 1)), (config_range_nonempty_closed _).1.smul,
      fun j hj hji => (fix j).mono (kernel_distance_bounds.measurable_wrt_pair_process (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (cond_exp_invariant_under_equivalence (kernel_distance_bounds.independence_transfer_renaming_fixed_point_projection_2 (kernel_distance_bounds.indep_from_prior_family h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact proj_invariant_under_fixing_action (config_range_convex Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => avg_distance_bound reduced_matrix_construction (fun i => (scalar_mul_preserves_height (g i) u).le) hN,
    reduced_matrix_construction.avg_converges_to_center fun i => (scalar_mul_preserves_height (g i) u).le⟩
theorem finite_group_avg_bound (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (scaled_partial_sum_probabilistic_independence_bounds_2 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ norm_from_origin u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := fixed_point_set_nonempty_closed (X := X) (S : Set equiv_relabeling_as_monodromy_matrix)
  have of_target := proj_le_any_point_in_set (cone.1.cone_is_star_convex cone.2) u cone.1.zero
  simp only [scaled_partial_sum_recurrence, e]
  refine (group_action_fixed_point_bound (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact of_target
theorem local_cond_exp_approximation {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z → Renaming g.1 I' → g • y = y} u) (proj_onto_config_range Z u) ≤ ε := by
  have cc : ∀ I : Finset pair_index_type_entropy_decomposition_determinant, closed_convex_nonempty {y : X | ∀ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := fixed_point_set_nonempty_closed (X := X) {g | loc_rename g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.cone_is_star_convex cone.2
  have e : ⋂ I : Finset pair_index_type_entropy_decomposition_determinant, {y : X | ∀ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z → Renaming g.1 I → g • y = y} = {y | stabilizer_of_fixed_point Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := proj_tendsto_intersection cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (config_range_convex Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end entropy_decomposition_determinant.probabilistic_independence_bounds
