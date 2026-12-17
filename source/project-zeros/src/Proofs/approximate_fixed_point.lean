module
public import Proofs.convex_cone_partial_sums
public import Proofs.convex_projection_geometry_2
public import Proofs.group_action_distance_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

section valuation_filter_properties

variable {X : Type} [MetricSpace X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
  {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem approximate_fixed_point_4delta {I J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I J) {T : product_finite_type → Γ}
    (hT : (partition_block.identity_basis I).Is T) {A : product_finite_type → G} (hA : uniform_random_variable A) (a_prod_dvd_j : DependsOn A (J : Set pair_index_type_entropy_decomposition_determinant))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : equiv_relabeling_as_monodromy_matrix} (h_mono_5 : Renaming ς.1 (I ∪ J)) (h_reindexed_eq_3 : loc_action ς T = T)
    (h_reindex_eq_3 : loc_action ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : equiv_relabeling_as_monodromy_matrix} (hg : loc_action g T = T) : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨I₁, h_disjoint_complement, hg₁⟩ := renaming_permutation.exists_disjoint_complement hT hg
  obtain ⟨e, I₂, hd, he⟩ := exists_disjoint_extension I₁ (I ∪ J)
  have hI₂ : Disjoint I₂ (I ∪ I₁) := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  have disjoint_i_i2 : Disjoint I I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have disjoint_j_i2 : Disjoint J I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have heR := he.renaming
  have h_u_distinct : e • u = u := hu e (I₁ ∪ I₂) heR.1 (Finset.disjoint_union_right.2 ⟨h_disjoint_complement, disjoint_i_i2⟩)
  have key := renaming_permutation.commutator_metric_bound hIJ disjoint_i_i2 disjoint_j_i2 hT a_prod_dvd_j hι h_mono_5 h_reindex_eq_3 hu hδ (hg₁.conj h_disjoint_complement he hI₂)
  have e1 : dist ((e * g * e) • u) u = dist (g • u) u := by
    rw [mul_smul, mul_smul, h_u_distinct]
    have h := dist_smul e (g • u) u
    rwa [h_u_distinct] at h
  rw [← e1]
  exact key

theorem exact_fixed_point_implies_measurable {I J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I J) {T : product_finite_type → Γ}
    (hT : (partition_block.identity_basis I).Is T) {A : product_finite_type → G} (hA : uniform_random_variable A) (a_prod_dvd_j : DependsOn A (J : Set pair_index_type_entropy_decomposition_determinant))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : equiv_relabeling_as_monodromy_matrix} (h_mono_5 : Renaming ς.1 (I ∪ J)) (h_reindexed_eq_3 : loc_action ς T = T)
    (h_reindex_eq_3 : loc_action ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) (h : ς • u = u) : stabilizer_of_coloring T u := by
  intro g hg
  have h0 := approximate_fixed_point_4delta hIJ hT hA a_prod_dvd_j hι h_mono_5 h_reindexed_eq_3 h_reindex_eq_3 hu (δ := 0) (by simp [h]) hg
  exact dist_le_zero.mp (by simpa using h0)

end valuation_filter_properties

section corner_distance_structure

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
  [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X] {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem conditional_approximation_4delta {I J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I J) {T : product_finite_type → Γ}
    (hT : (partition_block.identity_basis I).Is T) {A : product_finite_type → G} (hA : uniform_random_variable A) (a_prod_dvd_j : DependsOn A (J : Set pair_index_type_entropy_decomposition_determinant))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : equiv_relabeling_as_monodromy_matrix} (h_mono_5 : Renaming ς.1 (I ∪ J)) (h_reindexed_eq_3 : loc_action ς T = T)
    (h_reindex_eq_3 : loc_action ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ) :
    dist u (preserves_truncation T u) ≤ 4 * δ := by
  let S : Subgroup equiv_relabeling_as_monodromy_matrix :=
    { carrier := {g | loc_action g T = T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        funext ω
        exact (congrFun hb (a.1.symm ω)).trans (congrFun ha ω)
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        funext ω
        rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        funext ω
        have h := congrFun ha (a.1 ω)
        simp only [loc_action, Function.comp_apply, Equiv.symm_apply_apply] at h
        exact h.symm }
  haveI : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : equiv_relabeling_as_monodromy_matrix)⟩
  obtain ⟨p, hp, hpu⟩ := katet_metric_space.exists_fixed_point_near_orbit (G := S) u (4 * δ) fun g =>
    approximate_fixed_point_4delta hIJ hT hA a_prod_dvd_j hι h_mono_5 h_reindexed_eq_3 h_reindex_eq_3 hu hδ g.2
  have hp_w : p ∈ {y : X | stabilizer_of_coloring T y} := fun g hg => hp ⟨g, hg⟩
  have hc := fixed_set_of_cocycle_nonempty_closed (X := X) T
  calc dist u (preserves_truncation T u) ≤ dist u p := katet_metric_space.proj_minimizes_distance_convex_geometry_busemann (hc.1.closed_convex_cone_implies_closed_convex_nonempty hc.2) u hp_w
    _ = dist p u := dist_comm _ _
    _ ≤ 4 * δ := hpu

end corner_distance_structure

end spectral_character_approximation.matrix_word_data
