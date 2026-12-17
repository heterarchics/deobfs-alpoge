module

public import Proofs.empty_module_18

import Proofs.convex_cone_projection

import Proofs.renaming_fixed_point_projection

import Proofs.independent_family_construction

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

structure convex_cone_with_addition (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦

def average_in_convex_set (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => average_in_convex_set u i ⊞₂ u i

def scaled_partial_sum_probabilistic_independence_bounds_3 (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • average_in_convex_set u N

def span_of_finset_pairwise {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0

def conjugate_tau (u : ℕ → X) (N : ℕ) : X := choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u

def tag_of (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

theorem convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty {𝒦 : Set X} (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) : closed_convex_nonempty 𝒦 :=
  ⟨hc, normed_smul_metric_space.convex_cone_closed_under_midpoint_sum h.smul h.box, ⟨0, h.zero⟩⟩

theorem convex_cone_with_addition.convex_closure {𝒦 : Set X} (h : convex_cone_with_addition 𝒦) : convex_cone_with_addition (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.comp (continuous_const.prodMk
    continuous_id)) hx fun y hy => h.smul c y hy
  box x hx y hy := map_mem_closure₂ (f := fun a b : X => normed_smul_metric_space.box a b)
    (normed_smul_metric_space.op_continuous.comp (continuous_fst.prodMk continuous_snd)) hx hy h.box

theorem halfspace_is_convex_cone_closed (u : X) : convex_cone_with_addition {x | 0 ≤ fin_sum_inclusion u x} ∧ IsClosed {x | 0 ≤ fin_sum_inclusion u x} := by
  refine ⟨⟨by simp, fun c x hx => ?_, fun x hx y hy => ?_⟩, isClosed_le
    continuous_const (normed_smul_metric_space.continuous_inner_product_identities_2.comp (continuous_const.prodMk continuous_id))⟩
  · simp only [Set.mem_ofPred_eq, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at hx ⊢; exact mul_nonneg c.2 hx
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢; linarith [normed_smul_metric_space.additive_pairing u x y]

theorem projection_properties_probabilistic_independence_bounds_3 {𝒦 : Set X} (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ fin_sum_inclusion z (proj 𝒦 z) = p_adic_norm_formula (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, fin_sum_inclusion z u ≤ fin_sum_inclusion (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, fin_sum_inclusion z u - p_adic_norm_formula u ^ 2 / 2 ≤ p_adic_norm_formula (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ p_adic_norm_formula (proj 𝒦 z) ^ 2 - (2 * fin_sum_inclusion z u - p_adic_norm_formula u ^ 2) := by
  obtain ⟨h₁, h₂⟩ := normed_smul_metric_space.proj_norm_and_minimizer (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty h hc) h.smul z
  have hd : ∀ u ∈ 𝒦, dist u (katet_metric_space.proj 𝒦 z) ^ 2 ≤
      normed_smul_metric_space.p_adic_norm_formula (katet_metric_space.proj 𝒦 z) ^ 2 - (2 * normed_smul_metric_space.fin_sum_inclusion z u - normed_smul_metric_space.p_adic_norm_formula u ^ 2) := fun u hu => by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.hermitian_trace_form_symmetric]; linarith [h₂ u hu]
  exact ⟨katet_metric_space.proj_mem (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty h hc) z, h₁, h₂,
    fun u hu => by nlinarith [hd u hu, sq_nonneg (dist u (katet_metric_space.proj 𝒦 z))], hd⟩

private theorem partial_sum_lipschitz_probabilistic_independence_bounds (u u' : ℕ → X) {δ : ℝ} :
    ∀ N : ℕ, (∀ i < N, dist (u i) (u' i) ≤ δ) → dist (average_in_convex_set u N) (average_in_convex_set u' N) ≤ N * δ
  | 0, _ => by simp [show average_in_convex_set u 0 = 0 from rfl, show average_in_convex_set u' 0 = 0 from rfl]
  | N + 1, h => (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (average_in_convex_set u N) (u N) (average_in_convex_set u' N) (u' N)).trans <| by
      push_cast
      linarith [partial_sum_lipschitz_probabilistic_independence_bounds u u' N fun i hi => h i (Nat.lt_succ_of_lt hi), h N N.lt_succ_self]

private theorem finset_sum_lipschitz {σ : Type} (u u' : σ → X) : ∀ l : List σ,
    dist ((l.map u).foldr normed_smul_metric_space.box 0) ((l.map u').foldr normed_smul_metric_space.box 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum
  | [] => by simp
  | i :: l => (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add le_rfl (finset_sum_lipschitz u u' l))

private theorem renaming_stabilizer_and_projections.projection_uniqueness {𝒦 : Set X} (hK : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦)
    {z u : X} (hu : u ∈ 𝒦)
    (hle : ∀ v ∈ 𝒦, fin_sum_inclusion z v ≤ fin_sum_inclusion u v) (hn : p_adic_norm_formula u ^ 2 ≤ fin_sum_inclusion z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := projection_properties_probabilistic_independence_bounds_3 hK hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure]; linarith [hle _ hp, h₂ u hu, normed_smul_metric_space.hermitian_trace_form_symmetric (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

private theorem renaming_stabilizer_and_projections.projection_pythagorean {𝒦 : Set X} (hK : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) (z : X) :
    p_adic_norm_formula z ^ 2 = p_adic_norm_formula (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure]; linarith [(projection_properties_probabilistic_independence_bounds_3 hK hc z).2.1]

theorem projection_depends_only_on_inner_products {𝒦 : Set X} (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, fin_sum_inclusion z u = fin_sum_inclusion z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨hp, h₁, h₂, -⟩ := projection_properties_probabilistic_independence_bounds_3 h hc z'
  exact renaming_stabilizer_and_projections.projection_uniqueness h hc hp (fun v boolean_component_weight => (e v boolean_component_weight).trans_le (h₂ v boolean_component_weight))
    (h₁.symm.trans (e _ hp).symm).le

open Finset in
theorem weighted_average_properties (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), fin_sum_inclusion (u i) z) / (N + 1) ≤ fin_sum_inclusion (conjugate_tau u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (conjugate_tau u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), p_adic_norm_formula (u i) ^ 2) / (N + 1) - p_adic_norm_formula (conjugate_tau u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (conjugate_tau u N) (conjugate_tau u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, closed_convex_nonempty 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → conjugate_tau u N ∈ 𝒦 := by
  have h0 : ∀ i ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ range (N + 1), (1 / (N + 1 : ℝ)) = 1 := by simp; field_simp
  have hip := weighted_barycenter_properties (range (N + 1)) _ u h0 h1
  refine ⟨fun z => ?_, ?_, fun u' => ?_, fun 𝒦 cone_indep_bounds hu => katet_metric_space.weighted_barycenter_in_convex_set _ _ u h0 h1 cone_indep_bounds
    fun i hi => hu i (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · simpa [← mul_sum, div_eq_inv_mul, probabilistic_independence_bounds.conjugate_tau] using hip.1 z
  · unfold probabilistic_independence_bounds.conjugate_tau
    set b := katet_metric_space.choice_function_from_family (range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
    have hS : ∑ i ∈ range (N + 1), fin_sum_inclusion b (u i) = (N + 1) * p_adic_norm_formula b ^ 2 := by
      simp_rw [hermitian_trace_form_symmetric b]; rw [← mul_sum] at hip; rw [← hip.2]; field_simp
    simp_rw [dist_sq_expansion_normed_cone_structure, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]
    simp; field_simp; ring
  · have := katet_metric_space.barycenter_lipschitz_convex_geometry_busemann _ _ u h0 h1 u'
    simpa [← mul_sum, div_eq_inv_mul, probabilistic_independence_bounds.conjugate_tau] using this

theorem sum_dist_le_dist_midpoint (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, fin_sum_inclusion z (u i) ≤ fin_sum_inclusion z
    (average_in_convex_set u N) := by
  convert normed_smul_metric_space.sum_dist_le_dist_midpoint z u N using 2
  induction N with
  | zero => rfl
  | succ n ih => simp only [probabilistic_independence_bounds.average_in_convex_set, normed_smul_metric_space.average_in_convex_set, ih]

theorem pairing_finset_sum {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, fin_sum_inclusion z (u i) ≤ fin_sum_inclusion z
    (span_of_finset_pairwise s u) := by
  suffices ∀ l : List X, (l.map (fin_sum_inclusion z)).sum ≤ fin_sum_inclusion z (l.foldr (· ⊞₂ ·) 0) by
    have h := this (s.toList.map u); rwa [List.map_map, Finset.sum_map_toList] at h
  intro l
  induction l with
  | nil => simp [inner_zero_right_normed_cone_structure_3]
  | cons a l ih => simpa using by linarith [additive_pairing z a (l.foldr (· ⊞₂ ·) 0)]

theorem partial_sum_dist_bound (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (scaled_partial_sum_probabilistic_independence_bounds_3 u N) (scaled_partial_sum_probabilistic_independence_bounds_3 u' N) ≤ δ := by
  rw [scaled_partial_sum_probabilistic_independence_bounds_3, scaled_partial_sum_probabilistic_independence_bounds_3, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using h0
  · simpa using (inv_mul_le_iff₀ (by exact_mod_cast hN)).2 (partial_sum_lipschitz_probabilistic_independence_bounds u u' N h)

theorem convex_cone_with_addition.span_of_finset_pairwise {𝒦 : Set X} (h : convex_cone_with_addition 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    span_of_finset_pairwise s u ∈ 𝒦 :=
  kernel_distance_bounds.cone_list_foldr_in_cone h.zero h.box
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem dist_weighted_avg_le_sum_dist {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList]
  exact finset_sum_lipschitz u u' s.toList

theorem weighted_avg_insert_decompose {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : span_of_finset_pairwise (insert a s) u = u a ⊞₂ span_of_finset_pairwise s u :=
  kernel_distance_bounds.foldr_perm_invariant h (l' := (a :: s.toList).map u)
    (((Finset.cons_eq_insert a s ha) ▸ Finset.toList_cons ha).map u)
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem iterate_R_ge_two {s_set h_set_two term_niyyyf : Set X} (h₀ : convex_cone_with_addition s_set) (c₀ : IsClosed s_set) (h₁ : convex_cone_with_addition h_set_two)
    (c₁ : IsClosed h_set_two)
    (h₂ : convex_cone_with_addition term_niyyyf) (c₂ : IsClosed term_niyyyf) (h : ∀ y ∈ term_niyyyf, proj h_set_two y ∈ s_set) (u : X) :
    p_adic_norm_formula (proj h_set_two u) ^ 2 + p_adic_norm_formula (proj term_niyyyf u) ^ 2 ≤ p_adic_norm_formula u ^ 2 + p_adic_norm_formula (proj s_set u) ^ 2 := by
  have : dist u (proj s_set u) ^ 2 ≤ dist u (proj h_set_two (proj term_niyyyf u)) ^ 2 := by
    gcongr; exact proj_minimizes_distance_convex_geometry_busemann (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty h₀ c₀) u (h _ (proj_mem (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty h₂ c₂) u))
  linarith [projection_triangle_inequality_convex_geometry_busemann (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty h₁ c₁) u (proj term_niyyyf u), renaming_stabilizer_and_projections.projection_pythagorean h₀ c₀ u,
    renaming_stabilizer_and_projections.projection_pythagorean h₁ c₁ u, renaming_stabilizer_and_projections.projection_pythagorean h₂ c₂ u]

end Cone

section G

variable {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {Γ Δ Θ : Type}

def stabilizer_of_coloring (Z : saturation_set → Γ) (y : X) : Prop := ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → g • y = y

def global_stabilizer (y : X) : Prop := ∀ g : equiv_relabeling_as_monodromy_matrix, g • y = y

def renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I : Finset pair_index_type_entropy_decomposition_determinant) (y : X) : Prop :=
  ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Renaming g.1 I' → Disjoint I I' → g • y = y

def partition_block.is_pull_family (B : partition_block) (y : X) : Prop := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 B.I (B.g⁻¹ • y)

def exists_renaming_stabilizer_probabilistic_independence_bounds_3 (y : X) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y

def exists_coloring_stabilizer_probabilistic_independence_bounds_3 (y : X) : Prop := ∃ I, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) y

def Eqv [Fintype Γ] (x : (saturation_set → Γ) → X) : Prop := ∀ (g : equiv_relabeling_as_monodromy_matrix)
    (E : saturation_set → Γ), proper_analytic_action_data E → g • x E = x (loc_action g E)

open Classical in
def transport_y_along_coloring (E₀ : saturation_set → Γ) (y : X) (E : saturation_set → Γ) : X := if h : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E₀ = E then
    h.choose • y else y

theorem stabilizer_of_coloring.mono {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {y : X} (h : stabilizer_of_coloring Z y) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z') : stabilizer_of_coloring Z' y :=
  fun g hg => h g (funext fun ω => one_point_weighted_sum_probabilistic_independence_bounds _ _ (congrFun hg ω))

theorem stabilizer_of_coloring.smul {Z : saturation_set → Γ} {y : X} (h : stabilizer_of_coloring Z y) (g : equiv_relabeling_as_monodromy_matrix) : stabilizer_of_coloring (loc_action g Z)
    (g • y) := fun k hh => by
  have hk := h (g⁻¹ * k * g) (funext fun ω => by
    have := congrFun hh (g.1 ω)
    simp only [loc_action, Function.comp_apply, Equiv.symm_apply_apply] at this
    exact this)
  nth_rw 2 [← hk]
  simp [smul_smul, mul_assoc]

theorem global_stabilizer.span_implies {y : X} (h : global_stabilizer y) (Z : saturation_set → Γ) : stabilizer_of_coloring Z y :=
  fun g _ => h g

theorem stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer {Z : saturation_set → Γ} {y : X} (h : stabilizer_of_coloring Z y) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : exists_coloring_stabilizer_probabilistic_independence_bounds_3 y :=
  one_point_weighted_sum_probabilistic_independence_bounds.imp fun _ hI => stabilizer_of_coloring.mono h fun _ _ h => hI fun n hn => congrFun h ⟨n, hn⟩

theorem stabilizer_of_coloring.indep_implies_determined {Z : saturation_set → Γ} {y : X} (h : stabilizer_of_coloring Z y) {I : Finset pair_index_type_entropy_decomposition_determinant}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y :=
  fun g _ hg hd => h g (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hg hd.symm one_point_weighted_sum_probabilistic_independence_bounds)

theorem stabilizer_of_coloring.on {Z : saturation_set → Γ} {y : X} (h : stabilizer_of_coloring Z y) {B : partition_block} (one_point_weighted_sum_probabilistic_independence_bounds : B.kernel_refines_block_move Z) : B.is_pull_family y := by
  refine stabilizer_of_coloring.indep_implies_determined (h.smul B.g⁻¹) ?_
  rw [depends_on_iff_ker_partition, ker_action_eq_move, entropy_decomposition_determinant.tree_node_tree_pullback_submodule.is_pull_family, Setoid.le_def]
  exact fun hab => one_point_weighted_sum_probabilistic_independence_bounds (show entropy_decomposition_determinant.submodule_family_from_aux B.I _ _ by simpa [Equiv.Perm.inv_def] using hab)

theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.mono {I J : Finset pair_index_type_entropy_decomposition_determinant} {y : X} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (left_kernel_of_one_minus_eps : I ⊆ J) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J y :=
  fun g I' hg hd => h g I' hg (Disjoint.mono_left left_kernel_of_one_minus_eps hd)

theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property {I I₁ I₂ : Finset pair_index_type_entropy_decomposition_determinant} {y : X} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ I₁) y) {g : equiv_relabeling_as_monodromy_matrix}
    (hg : related_by_perm_on_finset g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ I₂) (g • y) := by
  intro k I' hh hd'
  rw [Finset.disjoint_union_left] at hd'
  obtain ⟨I'', h_height_bound_41, h₁, h₂⟩ := kernel_distance_bounds.renaming_conjugate_disjoint_existence hg hh
  simpa [smul_smul, mul_assoc] using congrArg (g • ·) (h _ I'' h_height_bound_41
    (Finset.disjoint_union_left.2 ⟨h₂ I hd hd'.1, (h₁ hd'.2.symm).symm⟩))

private theorem mask_eq_zero_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {a b : saturation_set} : identity_lift_in_equivalence_class I a b ↔ ∀ n, n ∉ I → a n = b n := by
  unfold identity_lift_in_equivalence_class; rw [Setoid.ker_def, funext_iff]; simp

private theorem agree_on_set_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {a b : saturation_set} : submodule_family_from_aux I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold submodule_family_from_aux; rw [Setoid.ker_def, funext_iff]; simp

private theorem opaque_move_equiv {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {q : Equiv.Perm saturation_set}
    (h : Y.move q = Y') (a b : saturation_set) :
    Y a b ↔ Y' (q a) (q b) := by
  subst h; show _ ↔ Y (q.symm (q a)) (q.symm (q b)); simp

private theorem sdiff_eq_inf (A I : Finset pair_index_type_entropy_decomposition_determinant) : identity_lift_in_equivalence_class (A \ I) = submodule_family_from_aux I ⊓ identity_lift_in_equivalence_class A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, agree_on_set_iff, mask_eq_zero_iff, Finset.mem_sdiff]; grind

private theorem renaming_preserves_agree_on {g : Equiv.Perm saturation_set} {I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g I')
    {u v : saturation_set} (h : submodule_family_from_aux I' (g u) (g v)) : submodule_family_from_aux I' u v := by
  let w : saturation_set := fun n => if n ∈ I' then u n else v n
  have hw := agree_on_set_iff.1 (hg.2 u w (agree_on_set_iff.2 fun n hn => by simp [w, hn]))
  have := agree_on_set_iff.1 h; have := mask_eq_zero_iff.1 (hg.1 w); have := mask_eq_zero_iff.1 (hg.1 v)
  have hwv : w = v := g.injective (funext fun n => by grind)
  exact agree_on_set_iff.2 fun n hn => by simpa [w, hn] using congrFun hwv n

private theorem renaming_preserves_agree_outside {g : Equiv.Perm saturation_set} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (hg : Renaming g I') (hd : Disjoint I I') (u v : saturation_set) : identity_lift_in_equivalence_class I u v ↔ identity_lift_in_equivalence_class I (g u) (g v) := by
  have := mask_eq_zero_iff.1 (hg.1 u); have := mask_eq_zero_iff.1 (hg.1 v); have hd' := Finset.disjoint_right.1 hd
  simp only [mask_eq_zero_iff]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have := agree_on_set_iff.1 (hg.2 u v (agree_on_set_iff.2 fun n hn => h n (hd' hn))); grind
  · have := agree_on_set_iff.1 (renaming_preserves_agree_on hg (agree_on_set_iff.2 fun n hn => h n (hd' hn))); grind

private theorem renaming_fixes_complement_relation {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming (↑g) I')
    (hd : Disjoint I I') : tree_node_tree_pullback_submodule.move (↑g) (identity_lift_in_equivalence_class I) = identity_lift_in_equivalence_class I :=
  Setoid.ext fun ω ω' => (renaming_preserves_agree_outside hg hd _ _).trans <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem renaming_restrict_to_complement {k : Equiv.Perm saturation_set} {J I : Finset pair_index_type_entropy_decomposition_determinant} (hk : Renaming k J)
    (hfix : ∀ a, submodule_family_from_aux I (k a) a) (hoff : ∀ a b, identity_lift_in_equivalence_class I a b → identity_lift_in_equivalence_class I (k a) (k b)) :
    Renaming k (J \ I) := by
  refine ⟨fun a => by rw [sdiff_eq_inf]; exact ⟨hfix a, hk.1 a⟩,
    fun a b hab => agree_on_set_iff.2 fun n hn => ?_⟩
  let c : saturation_set := fun m => if m ∈ I then b m else a m
  refine (mask_eq_zero_iff.1 (hoff a c (mask_eq_zero_iff.2 fun m hm => by simp [c, hm])) n
    (Finset.mem_sdiff.1 hn).2).trans (agree_on_set_iff.1 (hk.2 c b (agree_on_set_iff.2 fun m hm => ?_)) n
    (Finset.mem_sdiff.1 hn).1)
  by_cases h_def_5 : m ∈ I
  · simp [c, h_def_5]
  · simpa [c, h_def_5] using agree_on_set_iff.1 hab m (Finset.mem_sdiff.2 ⟨hm, h_def_5⟩)

private theorem opaque_finset_pred_move {I I' : Finset pair_index_type_entropy_decomposition_determinant} {z : X} (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z) {q : equiv_relabeling_as_monodromy_matrix}
    (h_move_eq_2 : (submodule_family_from_aux I).move (q : Equiv.Perm saturation_set) = submodule_family_from_aux I')
    (hoff : (identity_lift_in_equivalence_class I).move (q : Equiv.Perm saturation_set) = identity_lift_in_equivalence_class I') : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (q • z) := by
  intro h J hh hd
  set k : equiv_relabeling_as_monodromy_matrix := q⁻¹ * h * q
  have q_in_weight_submodule : ∀ a, (q : Equiv.Perm saturation_set) ((k : Equiv.Perm saturation_set) a) =
      (h : Equiv.Perm saturation_set) ((q : Equiv.Perm saturation_set) a) := fun a => by simp [k]
  have hm := renaming_fixes_complement_relation hh hd
  obtain ⟨J₀, hJ₀⟩ := (k.2 : is_renaming_perm (k : Equiv.Perm saturation_set))
  have hk := renaming_restrict_to_complement (I := I) hJ₀ (fun a => (opaque_move_equiv h_move_eq_2 _ _).2 (by
      rw [q_in_weight_submodule, agree_on_set_iff]; exact fun m hm => mask_eq_zero_iff.1 (hh.1 _) m (Finset.disjoint_left.1 hd hm)))
    fun a b hab => by
      rw [opaque_move_equiv hoff, q_in_weight_submodule, q_in_weight_submodule, ← opaque_move_equiv hm]
      exact (opaque_move_equiv hoff a b).1 hab
  exact inv_smul_eq_iff.1 (by simpa [k, mul_smul] using hz k _ hk Finset.disjoint_sdiff)

theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.renaming {I : Finset pair_index_type_entropy_decomposition_determinant} {y : X} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) {g : equiv_relabeling_as_monodromy_matrix}
    (hg : Renaming g.1 I) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (g • y) :=
  opaque_finset_pred_move h hg.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.1 hg.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2

theorem partition_block.is_pull_family.field_ext_property_implies {B : partition_block} {y : X} (h : B.is_pull_family y) : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (B.g.2 : is_renaming_perm (B.g : Equiv.Perm saturation_set))
  exact ⟨B.I ∪ J, smul_inv_smul B.g y ▸ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.renaming (y := B.g⁻¹ • y)
    (fun g I' hg hd => h g I' hg (Disjoint.mono_left Finset.subset_union_left hd))
    (left_kernel_of_one_minus_eps.mono Finset.subset_union_right)⟩

theorem stabilizer_of_coloring.field_ext_property_implies {Z : saturation_set → Γ} {y : X} (h : stabilizer_of_coloring Z y) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y :=
  ⟨_, stabilizer_of_coloring.indep_implies_determined h one_point_weighted_sum_probabilistic_independence_bounds.choose_spec⟩

private theorem boundary_relation_well_defined {B B' : partition_block} (boolean_component_weight : B.projection_2 = B'.projection_2) (hc : B.block_to_move_alt = B'.block_to_move_alt) {y : X}
    (hy : B.is_pull_family y) : B'.is_pull_family y := by
  have e : ∀ Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, Y.move (B.g : Equiv.Perm saturation_set) = Y'.move (B'.g : Equiv.Perm saturation_set) →
      Y.move ((B'.g⁻¹ * B.g : equiv_relabeling_as_monodromy_matrix) : Equiv.Perm saturation_set) = Y' := fun Y Y' h => by
    rw [Subgroup.coe_mul, tree_node_tree_pullback_submodule.move_mul, h, ← tree_node_tree_pullback_submodule.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  simpa [partition_block.is_pull_family, mul_smul] using opaque_finset_pred_move hy (e _ _ boolean_component_weight) (e _ _ hc)

theorem partition_block.boundary_relation_iff {B B' : partition_block} (h : B.projection_2 = B'.projection_2) (h' : B.block_to_move_alt = B'.block_to_move_alt)
    (y : X) : B.is_pull_family y ↔ B'.is_pull_family y :=
  ⟨boundary_relation_well_defined h h', boundary_relation_well_defined h.symm h'.symm⟩

theorem Eqv.span_implies [Fintype Γ] {x : (saturation_set → Γ) → X} (h : Eqv x) {E : saturation_set → Γ}
    (hE : proper_analytic_action_data E) : stabilizer_of_coloring E (x E) :=
  fun g hg => (h g E hE).trans (by rw [hg])

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (saturation_set → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : uniform_fiber_cardinality f) :
    Eqv fun E : saturation_set → Γ => x (f ∘ E) :=
  fun g E hE => h g (f ∘ E) (proper_analytic_action_data.comp hE hf)

theorem section_action_gives_group_action {E₀ : saturation_set → Γ} {y : X} (h : stabilizer_of_coloring E₀ y) (g : equiv_relabeling_as_monodromy_matrix) : transport_y_along_coloring E₀ y
    (loc_action g E₀) = g • y := by
  have hex : ∃ g', loc_action g' E₀ = loc_action g E₀ := ⟨g, rfl⟩
  simp only [transport_y_along_coloring, hex, dite_true]
  have hfix : loc_action (g⁻¹ * hex.choose) E₀ = E₀ := (congrArg (loc_action g⁻¹) hex.choose_spec).trans
    (show loc_action (g⁻¹ * g) E₀ = E₀ by rw [inv_mul_cancel]; rfl)
  calc hex.choose • y = g • (g⁻¹ * hex.choose) • y := by rw [smul_smul, mul_inv_cancel_left]
    _ = g • y := by rw [h _ hfix]

theorem section_action_is_equiv_and_identity [Fintype Γ] {E₀ : saturation_set → Γ} {y : X} (h₀ : proper_analytic_action_data E₀) (h : stabilizer_of_coloring E₀ y) :
    Eqv (transport_y_along_coloring E₀ y) ∧ transport_y_along_coloring E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (section_action_gives_group_action h 1).trans (one_smul _ _)⟩
  obtain ⟨g', rfl⟩ := conj' h₀.1 hE.1
    (independent_family_measure.independent_implies h₀ hE)
  rw [section_action_gives_group_action h, show loc_action g (loc_action g' E₀) = loc_action (g * g') E₀ from rfl, section_action_gives_group_action h,
    mul_smul]

variable [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

def preserves_truncation (Z : saturation_set → Γ) (u : X) : X := proj {y | stabilizer_of_coloring Z y} u

def proj_onto_set (u : X) : X := proj {y | global_stabilizer y} u

def proj_onto_indexed_set_probabilistic_independence_bounds_3 (I : Finset pair_index_type_entropy_decomposition_determinant) (u : X) : X := proj {y | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y} u

def is_nonpositive_on_special_set (x : X) : Prop := ∀ p : X, global_stabilizer p → fin_sum_inclusion x p ≤ 0

variable [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]

theorem smul_zero_eq_zero_indexed_family_kernel_3 (g : equiv_relabeling_as_monodromy_matrix) : g • (0 : X) = 0 := by
  rw [← normed_smul_metric_space.zero_smul' (0 : X), smul_comm, normed_smul_metric_space.zero_smul', normed_smul_metric_space.zero_smul']

theorem smul_add_distributive (g : equiv_relabeling_as_monodromy_matrix) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [box, mid]
  rw [smul_comm, geodesic_smul_comm g x y ⟨by norm_num, by norm_num⟩]

theorem smul_preserves_distance (g : equiv_relabeling_as_monodromy_matrix) (x y : X) : fin_sum_inclusion (g • x) (g • y) = fin_sum_inclusion x y := by
  simp only [fin_sum_inclusion, p_adic_norm_formula]
  conv_lhs => rw [← smul_zero_eq_zero_indexed_family_kernel_3 (X := X) g]
  simp only [_root_.dist_smul]

theorem smul_finite_sum (g : equiv_relabeling_as_monodromy_matrix) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => g • u i := by
  change g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact smul_zero_eq_zero_indexed_family_kernel_3 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_add_distributive, ih]

theorem smul_proj_commutes_probabilistic_independence_bounds_3 (g : equiv_relabeling_as_monodromy_matrix) {𝒦 : Set X} (h : closed_convex_nonempty 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := by
  exact katet_metric_space.isometry_commutes_with_projection_convex_geometry_busemann (isometry_smul X g) h u

private theorem midpoint_equivariance (g : equiv_relabeling_as_monodromy_matrix) (x y : X) : g • katet_metric_space.mid x y = katet_metric_space.mid
    (g • x) (g • y) := by
  have hm := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann (g • x) (g • y) (g • katet_metric_space.mid x y)
  have hx := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann x y x
  have hy := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann x y y
  simp only [_root_.dist_smul, dist_self] at hm hx hy
  rw [dist_comm x, dist_comm y, dist_comm y x] at *
  exact dist_le_zero.mp (by
    nlinarith [@dist_nonneg X _ (g • katet_metric_space.mid x y) (katet_metric_space.mid (g • x) (g • y))])

private theorem image_fixed_set_eq_shifted (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) :
    (g • · : X → X) '' {y | stabilizer_of_coloring Z y} = {y | stabilizer_of_coloring (loc_action g Z) y} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact stabilizer_of_coloring.smul hx g
  · have h := stabilizer_of_coloring.smul hy g⁻¹
    rwa [show loc_action g⁻¹ (loc_action g Z) = Z from funext fun i => by simp [loc_action, Equiv.Perm.inv_def]] at h

theorem common_fixed_set_nonempty_closed (S : Set equiv_relabeling_as_monodromy_matrix) : convex_cone_with_addition {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => ?_, fun c x hx g hg => ?_, fun x hx y hy g hg => ?_⟩, ?_⟩
  · rw [← normed_smul_metric_space.zero_smul' (0 : X), smul_comm, normed_smul_metric_space.zero_smul', normed_smul_metric_space.zero_smul']
  · rw [smul_comm, hx g hg]
  · rw [normed_smul_metric_space.box, smul_comm, midpoint_equivariance, hx g hg, hy g hg]
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem fixed_set_of_cocycle_nonempty_closed (Z : saturation_set → Γ) : convex_cone_with_addition {y : X | stabilizer_of_coloring Z y} ∧ IsClosed {y : X | stabilizer_of_coloring Z y} :=
  common_fixed_set_nonempty_closed fun g => loc_action g Z = Z

theorem special_set_nonempty_closed_probabilistic_independence_bounds_3 : convex_cone_with_addition {y : X | global_stabilizer y} ∧ IsClosed {y : X | global_stabilizer y} := by
  simpa only [global_stabilizer, Set.mem_univ, forall_const] using common_fixed_set_nonempty_closed (X := X) Set.univ

theorem indexed_fixed_set_nonempty_closed (I : Finset pair_index_type_entropy_decomposition_determinant) : convex_cone_with_addition {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y} ∧ IsClosed
    {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y} := by
  simpa only [renaming_disjoint_stabilizer_probabilistic_independence_bounds_3, Set.mem_ofPred_eq, forall_exists_index, and_imp] using
    common_fixed_set_nonempty_closed (X := X) {g | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}

theorem bounded_fixed_set_nonempty_closed (B : partition_block) : convex_cone_with_addition {y : X | B.is_pull_family y} ∧ IsClosed {y : X | B.is_pull_family y} := by
  obtain ⟨hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := indexed_fixed_set_nonempty_closed (X := X) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.preimage (continuous_const_smul B.g⁻¹)⟩
  · exact (congrArg (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 B.I) (smul_zero_eq_zero_indexed_family_kernel_3 B.g⁻¹)).mpr hc.zero
  · exact (congrArg (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 B.I) (smul_comm B.g⁻¹ c x)).mpr (hc.smul c _ hx)
  · exact (congrArg (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 B.I) (smul_add_distributive B.g⁻¹ x y)).mpr (hc.box _ hx _ hy)

theorem barycenter_equivariance_probabilistic_independence_bounds_3 (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) (u : X) : g • preserves_truncation Z u = preserves_truncation (loc_action g Z) (g • u) := by
  have hS : convex_cone_with_addition {y : X | stabilizer_of_coloring Z y} ∧ IsClosed {y : X | stabilizer_of_coloring Z y} :=
    common_fixed_set_nonempty_closed {h | loc_action h Z = Z}
  have h := katet_metric_space.isometry_commutes_with_projection_convex_geometry_busemann (isometry_smul X g) (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty hS.1 hS.2) u
  rwa [image_fixed_set_eq_shifted] at h

theorem projection_idempotent_invariant (g : equiv_relabeling_as_monodromy_matrix) (u : X) : proj_onto_set (g • u) = proj_onto_set u ∧ g • proj_onto_set u = proj_onto_set u := by
  obtain ⟨hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := X)
  have hfix : g • proj_onto_set u = proj_onto_set u := (projection_properties_probabilistic_independence_bounds_3 hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation u).1 g
  have h_zero_locus_prop : (fun x : X => g • x) '' {y | global_stabilizer y} = {y | global_stabilizer y} :=
    Set.ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact show global_stabilizer (g • x) by rw [hx g]; exact hx,
      fun hy => ⟨y, hy, hy g⟩⟩
  have hg := smul_proj_commutes_probabilistic_independence_bounds_3 g (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation) u
  rw [h_zero_locus_prop] at hg
  exact ⟨hg.symm.trans hfix, hfix⟩

theorem barycenter_eq_of_equivalent {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : measurable_wrt Z Z') (h' : measurable_wrt Z' Z)
    (u : X) : preserves_truncation Z u = preserves_truncation Z' u := by
  unfold preserves_truncation
  congr 1
  exact Set.ext fun _ => ⟨fun hy => stabilizer_of_coloring.mono hy h, fun hy => stabilizer_of_coloring.mono hy h'⟩

theorem barycenter_constant_eq_projection (c : Γ) (u : X) : preserves_truncation (fun _ => c) u = proj_onto_set u := by
  unfold preserves_truncation proj_onto_set
  congr 1
  exact Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy g _ => hy g⟩

theorem zero_iff_projection_zero (x : X) : is_nonpositive_on_special_set x ↔ proj_onto_set x = 0 := by
  obtain ⟨hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := X)
  obtain ⟨hmem, homogeneous_component_id, hle, -⟩ := projection_properties_probabilistic_independence_bounds_3 hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation x
  refine ⟨fun hx => ?_, fun h0 p hp => (hle p hp).trans_eq (by
    rw [show proj {y : X | global_stabilizer y} x = 0 from h0, zero_cone_shift_subtraction_properties])⟩
  have hsq : p_adic_norm_formula (proj_onto_set x) ^ 2 = 0 := le_antisymm (homogeneous_component_id ▸ hx _ hmem) (sq_nonneg _)
  exact norm_eq_zero_iff_normed_cone_structure.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

theorem is_nonpositive_on_special_set.g {x : X} (h : is_nonpositive_on_special_set x) (g : equiv_relabeling_as_monodromy_matrix) : is_nonpositive_on_special_set (g • x) := fun p hp =>
  (congrArg (fin_sum_inclusion (g • x)) (hp g)).symm.trans (smul_preserves_distance g x p) ▸ h p hp

theorem is_nonpositive_on_special_set.smul {x : X} (h : is_nonpositive_on_special_set x) (c : ℝ≥0) : is_nonpositive_on_special_set (c • x) := fun p hp => by
  rw [inner_smul_left_nnreal]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem zero_projection_set_is_closed : IsClosed {x : X | is_nonpositive_on_special_set x} := by
  have h_set_eq_singleton : {x : X | is_nonpositive_on_special_set x} = ⋂ p ∈ {p : X | global_stabilizer p}, {x | fin_sum_inclusion x p ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [h_set_eq_singleton]
  exact isClosed_biInter fun p _ => isClosed_le (by unfold normed_smul_metric_space.fin_sum_inclusion normed_smul_metric_space.p_adic_norm_formula; fun_prop)
    continuous_const

structure disjoint_partition_structure (I I₁ : Finset pair_index_type_entropy_decomposition_determinant) (σ : ℕ → equiv_relabeling_as_monodromy_matrix) (J : ℕ → Finset pair_index_type_entropy_decomposition_determinant) : Prop where
  disjoint_i_i1 : Disjoint I I₁
  H_property : ∀ i, related_by_perm_on_finset (σ i) I₁ (J i)
  entropy_dual_neg : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjoint_spans_preserved : Pairwise fun i i' => Disjoint (J i) (J i')

theorem flat_measure_construction {I I₁ : Finset pair_index_type_entropy_decomposition_determinant} (h : Disjoint I I₁) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ σ J, disjoint_partition_structure I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, hex, left_kernel_of_one_minus_eps, h_submodule_pow_le⟩ := kernel_distance_bounds.existence_of_disjoint_families I₁ (I ∪ I₀)
  exact ⟨σ, J, ⟨h, hex, fun i => (left_kernel_of_one_minus_eps i).mono_right (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right) Finset.subset_union_left), h_submodule_pow_le⟩,
    fun i => (left_kernel_of_one_minus_eps i).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩

private def disjoint_renaming_subgroup (Z : saturation_set → Γ) (I : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup equiv_relabeling_as_monodromy_matrix where
  carrier := {g | loc_action g Z = Z ∧ ∃ I', entropy_decomposition_determinant.Renaming (g : Equiv.Perm saturation_set) I' ∧ Disjoint I' I}
  mul_mem' := fun ⟨hg, I₁, hr₁, hd₁⟩ ⟨hh, I₂, hr₂, hd₂⟩ =>
    ⟨show loc_action _ (loc_action _ Z) = Z by rw [hh, hg], I₁ ∪ I₂,
      Renaming.mul (hr₁.mono Finset.subset_union_left) (hr₂.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hd₁, hd₂⟩⟩
  one_mem' := ⟨rfl, ∅, Renaming.one_2 ∅, Finset.disjoint_empty_left I⟩
  inv_mem' := fun {g} ⟨hg, I', hr, hd⟩ =>
    ⟨by simpa [hg] using kernel_distance_bounds.inverse_action_cancellation g Z, I', by simpa using hr.action_preserves_membership, hd⟩

private theorem fixedPoints_is_compact (S : Set equiv_relabeling_as_monodromy_matrix) : closed_convex_nonempty {y : X | ∀ g ∈ S, g • y = y} :=
  convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (common_fixed_set_nonempty_closed S).1 (common_fixed_set_nonempty_closed S).2

private theorem proj_fixed_set_in_convex_probabilistic_independence_bounds (H : Subgroup equiv_relabeling_as_monodromy_matrix) {C : Set X} (hC : closed_convex_nonempty C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ g ∈ H, g • y = y} u ∈ C := by
  set C₀ := ⋂ h : H, {x : X | (h : equiv_relabeling_as_monodromy_matrix)⁻¹ • x ∈ C}
  have hmem : ∀ {x}, x ∈ C₀ ↔ ∀ h ∈ H, h⁻¹ • x ∈ C := by simp [C₀]
  have h_u0_le_u : u ∈ C₀ := hmem.2 fun h hh => hu _ (H.inv_mem hh)
  have hC₀ : closed_convex_nonempty C₀ := by
    refine closed_convex_nonempty.convex_set_iInter (fun h => ⟨hC.closed.preimage (continuous_const_smul _), fun x hx y
        hy t ht => ?_,
      ⟨(h : equiv_relabeling_as_monodromy_matrix) • u, by simpa using hu 1 H.one_mem⟩⟩) ⟨u, h_u0_le_u⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hC.convex _ hx _ hy t ht using 1
    exact geodesic_smul_comm _ x y ht
  set y := proj {y : X | ∀ g ∈ H, g • y = y} u
  have primitive_recursive_primitive_recursive_approximation_3 : ∀ g ∈ H, g • y = y := proj_mem (fixedPoints_is_compact H) u
  have hy' : ∀ g ∈ H, g • proj C₀ y = proj C₀ y := fun g hg => by
    refine proj_unique_by_distance hC₀ (hmem.2 fun h hh => ?_) (le_of_eq ?_)
    · rw [smul_smul]
      simpa [mul_inv_rev] using hmem.1 (proj_mem hC₀ y) (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    rw [← _root_.dist_smul g y (proj C₀ y), primitive_recursive_primitive_recursive_approximation_3 g hg]
  have hle : dist u (proj C₀ y) ≤ dist u y := by
    simpa [proj_of_mem_eq_self hC₀ h_u0_le_u] using (proj_is_lipschitz_one hC₀).dist_le_mul u y
  have hy₀ : y ∈ C₀ := (show proj C₀ y = y from proj_unique_by_distance (fixedPoints_is_compact H) hy' hle) ▸
      proj_mem hC₀ y
  simpa using hmem.1 hy₀ 1 H.one_mem

private theorem proj_fixed_set_equals_averaging (Z : saturation_set → Γ) (H : Subgroup equiv_relabeling_as_monodromy_matrix) {F : Set X}
    (hF : ∀ y, y ∈ F ↔ ∀ g ∈ H, g • y = y) (hH : ∀ g ∈ H, loc_action g Z = Z) {K : Finset pair_index_type_entropy_decomposition_determinant → Set X}
    (hK : ∀ A, closed_convex_nonempty (K A)) (hmono : Monotone K) (u : X) (hu : ∀ h ∈ H, ∃ A, h • u ∈ K A)
    (hk : ∀ k : equiv_relabeling_as_monodromy_matrix, loc_action k Z = Z → ∀ A, ∀ z ∈ K A, ∀ y : X, (∀ g ∈ H, g • y = y) →
      dist (k • y) y ≤ 4 * dist y z) :
    proj F u = preserves_truncation Z u := by
  obtain rfl : F = {y | ∀ g ∈ (H : Set equiv_relabeling_as_monodromy_matrix), g • y = y} := Set.ext hF
  set F := {y : X | ∀ g ∈ (H : Set equiv_relabeling_as_monodromy_matrix), g • y = y}
  obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, -⟩ := proj_monotone_tendsto hK hmono u
  have hy : proj F u ∈ _ := proj_fixed_set_in_convex_probabilistic_independence_bounds H nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation fun h hh => subset_closure
      (Set.mem_iUnion.2 (hu h hh))
  refine (proj_subset_compat (fixedPoints_is_compact {g | loc_action g Z = Z}) (fixedPoints_is_compact H)
      (fun _ hy g hg => hy g (hH g hg))
    fun k h_k_z_eq => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  obtain ⟨A, hz⟩ := Set.mem_iUnion.1 hz
  linarith [hk k h_k_z_eq A z hz (proj F u) (proj_mem (fixedPoints_is_compact H) u)]

private theorem depends_on_monotone_comparison (Z : saturation_set → Γ) {W : saturation_set → Δ} {I B : Finset pair_index_type_entropy_decomposition_determinant}
    (hW : DependsOn W (I : Set pair_index_type_entropy_decomposition_determinant)) (hIB : I ⊆ B) : measurable_wrt (pair_height_add Z W) (pair_height_add Z (coordinate_projection_probabilistic_independence_bounds B)) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1
    (hW fun n hn => congrFun (Prod.ext_iff.1 h).2 ⟨n, hIB hn⟩)

theorem proj_disjoint_decomposition_eq_averaging {I I₁ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₁) {Z : saturation_set → Γ} {Z₁ : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (finite_reindex_prop : DependsOn Z₁ (I₁ : Set pair_index_type_entropy_decomposition_determinant)) {u : X}
                                                              (hu : stabilizer_of_coloring (pair_height_add Z Z₁) u) :
    proj_onto_indexed_set_probabilistic_independence_bounds_3 I u = preserves_truncation Z u := by
  have h_disjoint_complement := hd
  refine proj_fixed_set_equals_averaging Z (disjoint_renaming_subgroup Z I)
    (by exact fun y => ⟨fun h g ⟨_, I', hr, hd⟩ => h g I' hr hd.symm,
    fun h g I' hr hd => h g ⟨Renaming.renaming_fixes_independent_probabilistic_independence_bounds hr hd.symm one_point_weighted_sum_probabilistic_independence_bounds, I', hr, hd.symm⟩⟩)
    (fun g hg => hg.1) (K := fun A => {z | stabilizer_of_coloring (pair_height_add Z (coordinate_projection_probabilistic_independence_bounds (A \ I))) z})
        (fun A => fixedPoints_is_compact {g | loc_action g (pair_height_add Z (coordinate_projection_probabilistic_independence_bounds (A \ I))) = _})
    (fun A A' hA z hz => stabilizer_of_coloring.mono hz (depends_on_monotone_comparison Z
      (independent_family_measure.depends_on_projection _) (Finset.sdiff_subset_sdiff hA le_rfl))) u
    (fun h ⟨z_fourth_power_bound, I', hr, hd⟩ => ⟨I₁ ∪ I', ?_⟩) fun k hk A z hz y hy => ?_
  · have hfix := stabilizer_of_coloring.smul hu h
    rw [kernel_distance_bounds.map_preserves_join_of_evals, z_fourth_power_bound] at hfix
    show stabilizer_of_coloring _ _
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.2 ⟨h_disjoint_complement.symm, hd⟩)]
    exact stabilizer_of_coloring.mono hfix (depends_on_monotone_comparison Z (independent_family_measure.depends_on_preserved_under_move
      (hr.mono Finset.subset_union_right) (finite_reindex_prop.mono (by simp))) le_rfl)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := k.2
  obtain ⟨π, A', hA', hex⟩ := exists_disjoint_extension (A \ I) (I ∪ J)
  have h_graded_reduction_3 := (related_by_perm_on_finset.renaming hex).1
  have h_span_annihilated : Disjoint (A \ I ∪ A') I := Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
    hA'.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)⟩
  have generic_point_mem := Renaming.renaming_fixes_independent_probabilistic_independence_bounds h_graded_reduction_3 h_span_annihilated one_point_weighted_sum_probabilistic_independence_bounds
  have not_indep_x : DependsOn (loc_action π (coordinate_projection_probabilistic_independence_bounds (A \ I))) (A' : Set pair_index_type_entropy_decomposition_determinant) := by
    simpa using related_by_perm_on_finset.depends_on_transfer_disjoint hex (J := ∅) (by simp)
      (by simpa using independent_family_measure.depends_on_projection (A \ I))
  have h_k_lt_z : k • π • z = π • z := by
    have hfz := stabilizer_of_coloring.smul hz π
    rw [kernel_distance_bounds.map_preserves_join_of_evals, generic_point_mem] at hfz
    refine hfz k ?_
    rw [kernel_distance_bounds.map_preserves_join_of_evals, hk, Renaming.renaming_fixes_independent_probabilistic_independence_bounds left_kernel_of_one_minus_eps
      (hA'.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)).symm not_indep_x]
  calc dist (k • y) y ≤ dist (k • y) (k • π • z) + dist (k • π • z) y := dist_triangle _ _ _
    _ = 2 * dist (π • y) (π • z) := by
      rw [hy π ⟨generic_point_mem, _, h_graded_reduction_3, h_span_annihilated⟩, _root_.dist_smul, h_k_lt_z, dist_comm (π • z)]; ring
    _ ≤ 4 * dist y z := by rw [_root_.dist_smul]; linarith [dist_nonneg (x := y) (y := z)]

theorem empty_support_proj_eq_base {I₁ : Finset pair_index_type_entropy_decomposition_determinant} {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₁ u) : proj_onto_indexed_set_probabilistic_independence_bounds_3 ∅ u = proj_onto_set u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g _ g.2.choose_spec
    (Finset.disjoint_empty_left _), fun h g _ _ _ => h g⟩)

theorem mapped_G_satisfies_condition {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {E : saturation_set → Θ} (h : conditionally_independent Z Z' E) (hE : measurable_wrt E Z) {u : X}
    (hu : stabilizer_of_coloring Z' u) : preserves_truncation Z u = preserves_truncation E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, h_disjoint_complement, h_u_mem_2, h_sum_elim_eq⟩ := conditionally_independent.equiv_basis_exists h hE hI
  have hT := independent_family_measure.depends_on_projection I₁
  have fixes_y : stabilizer_of_coloring (pair_height_add E (coordinate_projection_probabilistic_independence_bounds I₁)) (g • u) := stabilizer_of_coloring.mono (stabilizer_of_coloring.smul hu g) h_sum_elim_eq
  refine MulAction.injective g ?_
  show g • preserves_truncation Z u = g • preserves_truncation E u
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, barycenter_equivariance_probabilistic_independence_bounds_3, h_u_mem_2, kernel_distance_bounds.rename_invariant_implies_equal hE h_u_mem_2,
    ← proj_disjoint_decomposition_eq_averaging h_disjoint_complement hI hT (stabilizer_of_coloring.mono fixes_y fun ω ω' h => Prod.ext (hE ω ω' (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2), proj_disjoint_decomposition_eq_averaging h_disjoint_complement (independent_family_measure.depends_on_rename hI hE) hT fixes_y]

theorem independent_averaging_eq_base {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') {u : X}
    (hu : stabilizer_of_coloring Z' u) : preserves_truncation Z u = proj_onto_set u := by
  rw [mapped_G_satisfies_condition (kernel_distance_bounds.independence_trivial_target h) (fun _ _ _ => rfl) hu]
  exact congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g rfl, fun h g _ => h g⟩)

private theorem support_set_is_convex (I : Finset pair_index_type_entropy_decomposition_determinant) : closed_convex_nonempty {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y} :=
  convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (indexed_fixed_set_nonempty_closed I).1 (indexed_fixed_set_nonempty_closed I).2

theorem proj_renaming_fixed_eq_averaging {I I₀ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₀) {Z : saturation_set → Γ}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) {u : X}
    (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) :
    proj {y : X | ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), loc_action g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      preserves_truncation Z u := by
  have hQ : kernel_distance_bounds.constraint_stable_under_renaming (fun g _ => loc_action g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have h1 := Renaming.renaming_fixes_independent_probabilistic_independence_bounds hσ hS.symm one_point_weighted_sum_probabilistic_independence_bounds
    have h2 : loc_action σ⁻¹ Z = Z := by simpa [h1] using kernel_distance_bounds.inverse_action_cancellation σ Z
    show loc_action σ⁻¹ (loc_action g (loc_action σ Z)) = Z
    rw [h1, hg, h2]
  refine (kernel_distance_bounds.proj_invariance_under_renaming smul_zero_eq_zero_indexed_family_kernel_3 hQ hu hd.symm).trans
    (congrArg (proj · u) (Set.ext fun y => ⟨fun h g hg => ?_, fun h g _ hg _ _ => h g hg⟩))
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2
  exact h g J hg left_kernel_of_one_minus_eps (Finset.disjoint_empty_right J)

theorem averaging_satisfies_support {I : Finset pair_index_type_entropy_decomposition_determinant} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (u : X) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (preserves_truncation Z u) := fun g _ hr hd =>
  proj_mem (fixedPoints_is_compact {g | loc_action g Z = Z}) u g (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hr hd.symm one_point_weighted_sum_probabilistic_independence_bounds)

private theorem iteration_succ_step {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u : ℕ → X) (n : ℕ) :
    scaled_partial_sum_probabilistic_independence_bounds_3 u (n + 1) = katet_metric_space.iterative_convex_combination u n := by
  have h : ∀ n, probabilistic_independence_bounds.average_in_convex_set u n = normed_smul_metric_space.average_in_convex_set u n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show normed_smul_metric_space.box _ _ = normed_smul_metric_space.box _ _; rw [ih]
  rw [normed_smul_metric_space.avg_eq_smul_midpoint, scaled_partial_sum_probabilistic_independence_bounds_3, h]
  push_cast
  rfl

private theorem renaming_invariance_of_proj {σ : equiv_relabeling_as_monodromy_matrix} {I B : Finset pair_index_type_entropy_decomposition_determinant} (hσ : Renaming (↑σ) B) (hB : Disjoint I B)
    (u : X) : proj_onto_indexed_set_probabilistic_independence_bounds_3 I (σ • u) = proj_onto_indexed_set_probabilistic_independence_bounds_3 I u := by
  have hL := support_set_is_convex (X := X) I
  have hK : (σ • ·) '' {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y} = {y | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y} := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => by subst e; show σ • z ∈ _; rw [hz σ B hσ hB]; exact hz,
      fun hy => ⟨y, hy, hy σ B hσ hB⟩⟩
  rw [proj_onto_indexed_set_probabilistic_independence_bounds_3, ← hK, ← smul_proj_commutes_probabilistic_independence_bounds_3 σ hL]
  exact katet_metric_space.proj_mem hL u σ B hσ hB

private theorem proj_union_support_eq_restriction {I A F : Finset pair_index_type_entropy_decomposition_determinant} (hF : Disjoint F (I ∪ A)) {v : X}
    (boolean_component_weight : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ F) v) : katet_metric_space.proj {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ A) y} v = proj_onto_indexed_set_probabilistic_independence_bounds_3 I v := by
  have e : ∀ J, {y : X | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) y} = kernel_distance_bounds.fixed_set_for_renamings_avoiding X (fun _ I' => Disjoint I I') J :=
    fun J => Set.ext fun y => ⟨fun h g I' hI hr left_kernel_of_one_minus_eps => h g I' hr
        (Finset.disjoint_union_left.2 ⟨hI, left_kernel_of_one_minus_eps.symm⟩),
      fun h g I' hr hd => h g I' (Finset.disjoint_union_left.1 hd).1 hr
          (Finset.disjoint_union_left.1 hd).2.symm⟩
  have left_kernel_of_one_minus_eps : Disjoint (A \ I) (I ∪ F) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (Finset.disjoint_union_right.1 hF).2.symm.mono_left Finset.sdiff_subset⟩
  rw [proj_onto_indexed_set_probabilistic_independence_bounds_3, ← Finset.union_sdiff_self_eq_union, e, kernel_distance_bounds.proj_invariance_under_renaming smul_zero_eq_zero_indexed_family_kernel_3
    (fun _ _ _ _ _ _ _ hB h => hB I Finset.subset_union_left h) boolean_component_weight left_kernel_of_one_minus_eps, ← e, Finset.union_empty]

private theorem scaled_sequence_converges_to_averaged_value {I I₁ : Finset pair_index_type_entropy_decomposition_determinant} {σ : ℕ → equiv_relabeling_as_monodromy_matrix} {J : ℕ → Finset pair_index_type_entropy_decomposition_determinant}
    (hC : disjoint_partition_structure I I₁ σ J) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ I₁) u) :
    kernel_distance_bounds.approximable_by_cones (fun i => σ i • u) (proj_onto_indexed_set_probabilistic_independence_bounds_3 I u) := by
  have hdisj : ∀ i, Disjoint I (I₁ ∪ J i) := fun i => Finset.disjoint_union_right.2
    ⟨hC.disjoint_i_i1, (Finset.disjoint_union_right.1 (hC.entropy_dual_neg i)).1.symm⟩
  have w_mem : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J i) (σ i • u) := fun i => hu.H_property (hC.H_property i) (hdisj i)
  intro M i
  refine ⟨{y | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ ((Finset.range (M + 1)).erase i).biUnion J) y}, support_set_is_convex _,
    fun a y hy => (indexed_fixed_set_nonempty_closed _).1.smul a y hy, fun j hj hji => ?_, ?_⟩
  · exact (w_mem j).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J
      (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 (by omega)⟩)))
  · rw [proj_union_support_eq_restriction ?_ (w_mem i),
      renaming_invariance_of_proj (related_by_perm_on_finset.renaming (hC.H_property i)).1 (hdisj i)]
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 (hC.entropy_dual_neg i)).1,
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hC.disjoint_spans_preserved (Finset.ne_of_mem_erase hj).symm⟩

private theorem norm_smul_nnreal (g : equiv_relabeling_as_monodromy_matrix) (u : X) : p_adic_norm_formula (g • u) = p_adic_norm_formula u := by
  rw [normed_smul_metric_space.p_adic_norm_formula, normed_smul_metric_space.p_adic_norm_formula, ← _root_.dist_smul g u 0, smul_zero_eq_zero_indexed_family_kernel_3]

private theorem averaging_squared_error_bound {x : ℕ → X} {p u : X} (hA : kernel_distance_bounds.approximable_by_cones x p)
    (hr : ∀ i, p_adic_norm_formula (x i) ≤ p_adic_norm_formula u) {N : ℕ} (hN : 0 < N) : dist (scaled_partial_sum_probabilistic_independence_bounds_3 x N) p ^ 2 ≤ p_adic_norm_formula u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [iteration_succ_step]
  push_cast
  exact kernel_distance_bounds.approximable_by_cones.step_mean hA hr n

theorem scaled_averaging_squared_error_bound {I I₁ σ J} (h : disjoint_partition_structure I I₁ σ J) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => σ i • u) N) (proj_onto_indexed_set_probabilistic_independence_bounds_3 I u) ^ 2 ≤ p_adic_norm_formula u ^ 2 / N :=
  averaging_squared_error_bound (scaled_sequence_converges_to_averaged_value h hu) (fun i => (norm_smul_nnreal _ u).le) hN

structure independent_shift_structure (Z : saturation_set → Γ) (joint_eigenvector : ℕ → saturation_set → Δ) (g : ℕ → equiv_relabeling_as_monodromy_matrix) : Prop where
  keep : ∀ i, loc_action (g i) Z = Z
  move : ∀ i, loc_action (g i) (joint_eigenvector 0) = joint_eigenvector i
  ind : ∀ i, Indep (joint_eigenvector i) (pair_height_add Z fun ω (l : Fin i) => joint_eigenvector l ω)

theorem independent_shift_averaging_convergence {Z : saturation_set → Γ} {joint_eigenvector : ℕ → saturation_set → Δ} {g} (h : independent_shift_structure Z joint_eigenvector g) {u : X}
    (hu : stabilizer_of_coloring (pair_height_add Z (joint_eigenvector 0)) u) :
    (∀ N : ℕ, 0 < N → dist (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => g i • u) N) (preserves_truncation Z u) ^ 2 ≤ p_adic_norm_formula u ^ 2 / N) ∧
    Tendsto (conjugate_tau fun i => g i • u) atTop (𝓝 (preserves_truncation Z u)) := by
  have hx : ∀ j, stabilizer_of_coloring (pair_height_add Z (joint_eigenvector j)) (g j • u) := fun j => by
    have := stabilizer_of_coloring.smul hu (g j)
    rwa [kernel_distance_bounds.map_preserves_join_of_evals, h.keep j, h.move j] at this
  have one_point_weighted_sum_probabilistic_independence_bounds := fixed_set_of_cocycle_nonempty_closed (X := X) Z
  have hp : ∀ i, g i • preserves_truncation Z u = preserves_truncation Z u := fun i =>
    proj_mem (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty one_point_weighted_sum_probabilistic_independence_bounds.1 one_point_weighted_sum_probabilistic_independence_bounds.2) u (g i) (h.keep i)
  have hA : kernel_distance_bounds.approximable_by_cones (fun i => g i • u) (preserves_truncation Z u) := fun N i => by
    have hV := fixed_set_of_cocycle_nonempty_closed (X := X) (kernel_distance_bounds.proper_subtree Z joint_eigenvector i (N + 1))
    refine ⟨_, convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty hV.1 hV.2, hV.1.smul, fun j hj hji =>
      stabilizer_of_coloring.mono (hx j) (kernel_distance_bounds.component_independence_renaming_fixed_point_projection (by omega) hji), ?_⟩
    have hF : measurable_wrt Z (kernel_distance_bounds.proper_subtree Z joint_eigenvector i (N + 1)) := fun _ _ e => (Prod.ext_iff.1 e).1
    have := mapped_G_satisfies_condition (kernel_distance_bounds.independence_transfer_renaming_fixed_point_projection_3
        (kernel_distance_bounds.independence_of_component h.ind i (N + 1)) hF) hF (hx i)
    refine this.trans ?_
    have := barycenter_equivariance_probabilistic_independence_bounds_3 (g i) Z u
    rw [h.keep i, hp i] at this
    exact this.symm
  have hr : ∀ i, p_adic_norm_formula (g i • u) ≤ p_adic_norm_formula u := fun i => (norm_smul_nnreal _ u).le
  have : Nonempty X := ⟨0⟩
  exact ⟨fun N hN => averaging_squared_error_bound hA hr hN, kernel_distance_bounds.approximable_by_cones.uniform_avg_tendsto_limit hA hr⟩

theorem finite_subgroup_averaging_bound (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ p_adic_norm_formula u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : equiv_relabeling_as_monodromy_matrix)⟩
  have hfix : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  have hK := common_fixed_set_nonempty_closed (X := X) (S : Set equiv_relabeling_as_monodromy_matrix)
  have hn := renaming_stabilizer_and_projections.projection_pythagorean hK.1 hK.2 u
  simp only [iteration_succ_step, hfix]
  refine (katet_metric_space.group_averaging_contraction (G := S) u n).trans ?_
  rw [← hfix]
  push_cast
  exact div_le_div_of_nonneg_right (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)

theorem approximate_invariant_projection_convergence {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → Renaming g.1 I' → g • y = y} u)
        (preserves_truncation Z u) ≤ ε := by
  set K : Finset pair_index_type_entropy_decomposition_determinant → Set X := fun I => {y | ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → Renaming g.1 I → g • y = y}
  have hK I : convex_cone_with_addition (K I) ∧ IsClosed (K I) := by
    simpa [K, and_imp] using common_fixed_set_nonempty_closed (X := X) {g | loc_action g Z = Z ∧ Renaming g.1 I}
  have hI : ⋂ I, K I = {y | stabilizer_of_coloring Z y} := by
    ext y
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g hg => let ⟨I, hI⟩ := g.2; h I g hg hI, fun h _ g hg _ => h g hg⟩
  have ht := proj_antitone_tendsto (fun I => convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (hK I).1 (hK I).2)
    (fun _ _ h _ hy g hg hI => hy g hg (hI.mono h)) ⟨0, Set.mem_iInter.2 fun I => (hK I).1.zero⟩ u
  rw [hI] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  exact ⟨N ∪ I₀, Finset.subset_union_right, fun I' hI' => (hN I' (Finset.union_subset_left hI')).le⟩

end G

end entropy_decomposition_determinant.probabilistic_independence_bounds
