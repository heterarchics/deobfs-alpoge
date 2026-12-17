module

public import Proofs.combinatorial_variance_structure
import Proofs.equivariant_step_morphism
import Proofs.lattice_valuation_preservation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

structure Core {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) where
  W' : admissible_structure_entropy_decomposition_determinant K
  dense : W'.IsDense
  φ : W'.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2
  log_cubed_bound : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := W.M) (φ.app ι S) = finite_strict_complete_distance.log_cubed_bound S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.approximable_set_matroid_filtration_valuation W.step_family ι
  F : ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → finite_strict_complete_distance.cone_maps_to_cone φ (log_cubed_bound Unit) (W'.F x) = W.F x
  g : ∀ (g : equiv_relabeling_as_monodromy_matrix) (y : W'.M.F), finite_strict_complete_distance.cone_maps_to_cone φ (log_cubed_bound Unit) (g • y) = g • finite_strict_complete_distance.cone_maps_to_cone φ (log_cubed_bound Unit) y
attribute [instance] Core.dense

theorem core_nonempty_probabilistic_independence_bounds_2 {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : admissible_structure_entropy_decomposition_determinant K) : Nonempty (Core W) := by
  obtain ⟨b, range⟩ := exists_chart_structure W
  exact ⟨{ W' := b.phi_lattice_hom_def
           dense := ⟨fun ι _ => b.chart_coverage_universal fun S => (range ι).le ⟨S, rfl⟩, hK⟩
           φ := b.φ
           log_cubed_bound := b.step_bound_transfer
           range := fun ι _ S => by rw [← range]; rfl
           F := b.map_F
           g := b.phi_action_commute }⟩

namespace Core
section Field
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {Γ : Type}
def map_2 (y : c.W'.M.F) : W.M.F := finite_strict_complete_distance.cone_maps_to_cone c.φ (c.log_cubed_bound Unit) y
theorem core_map_is_isometry : Isometry c.map_2 := finite_strict_complete_distance.isometry_is_isometry _ _
theorem map_preserves_addition_core_morphism_isometry_2 (x y : c.W'.M.F) : c.map_2 (x ⊞₂ y) = c.map_2 x ⊞₂ c.map_2 y := finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem map_preserves_nnneg_smul (t : ℝ≥0) (x : c.W'.M.F) : c.map_2 (t • x) = t • c.map_2 x := finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation _ _ t x
theorem map_preserves_zero_core_morphism_isometry_2 : c.map_2 0 = 0 := finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation _ _
theorem map_preserves_gram_and_norm (x y : c.W'.M.F) : inner_product_form (c.map_2 x) (c.map_2 y) = inner_product_form x y ∧ norm_from_origin (c.map_2 x) = norm_from_origin x :=
  ⟨finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation _ _ x y, by rw [norm_from_origin, ← c.map_preserves_zero_core_morphism_isometry_2, c.core_map_is_isometry.dist_eq, norm_from_origin]⟩
theorem map_preserves_components (x : c.W'.M.F) : (c.map_2 x).C_measure_equals = x.C_measure_equals ∧ (c.map_2 x).step_mean = x.step_mean :=
  ⟨finite_strict_complete_distance.map_preserves_first_component _ _ x, finite_strict_complete_distance.isometry_preserves_component _ _ x⟩
theorem map_preserves_group_smul (g : equiv_relabeling_as_monodromy_matrix) (x : c.W'.M.F) : c.map_2 (g • x) = g • c.map_2 x := c.g g x
theorem map_preserves_dilation (A : ℝ≥0) (x : c.W'.M.F) : c.map_2 (x.truncate_step A) = (c.map_2 x).truncate_step A := finite_strict_complete_distance.isometry_commutes_with_action _ _ A x
theorem map_commutes_with_locus {Z : product_finite_type → Γ} (h : Loc Z) : c.map_2 (kernel_quotient_path_construction c.W' Z) = kernel_quotient_path_construction W Z := c.F _ (kernel_F_is_valid_point h)
theorem range_characterization_core_morphism_isometry_2 (y : W.M.F) : y ∈ Set.range c.map_2 ↔ step_in_unit_submodule W y := by
  refine ⟨?_, fun h => finite_strict_complete_distance.surjective_functor_on_range _ _ fun t => (c.range Unit _).2 (h t)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨x.step t, rfl⟩
theorem map_preserves_condition (Z : product_finite_type → Γ) (x : c.W'.M.F) : stabilizer_of_fixed_point Z (c.map_2 x) ↔ stabilizer_of_fixed_point Z x :=
  forall₂_congr fun g _ => by rw [← c.map_preserves_group_smul, c.core_map_is_isometry.injective.eq_iff]
private theorem map_preserves_distance_core_morphism_isometry_2 (x y : c.W'.M.F) : dist (c.map_2 x) (c.map_2 y) = dist x y := c.core_map_is_isometry.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W)
private theorem range_factorization_core_morphism_isometry_2_2 {Γ : Type} {Z : product_finite_type → Γ} {y : W.M.F} : admissible_pair_probabilistic_independence_bounds W Z y ↔ ∃ x, admissible_pair_probabilistic_independence_bounds c.W' Z x ∧ c.map_2 x = y := by
  constructor
  · rintro ⟨hX, morphism_evaluation_at_points⟩
    obtain ⟨x, rfl⟩ := (c.range_characterization_core_morphism_isometry_2 y).2 hX
    exact ⟨x, ⟨fun t => (c.dense.dense Unit).ge trivial, (c.map_preserves_condition Z x).1 morphism_evaluation_at_points⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(c.range_characterization_core_morphism_isometry_2 _).1 ⟨x, rfl⟩, (c.map_preserves_condition Z x).2 hx.2⟩
private def lift_jungle_to_W [NeZero p] {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 c.W' n η Λ) : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ where
  comb E a := c.map_2 (𝒥.comb E a)
  construction_additive E a b h := by rw [𝒥.construction_additive E a b h, c.map_preserves_addition_core_morphism_isometry_2]
  construction_scalar_mul E t a h := by rw [𝒥.construction_scalar_mul E t a h, c.map_preserves_nnneg_smul]
  gram E a b h := by rw [(c.map_preserves_gram_and_norm _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  r_equivariance_under_sl2z E a g h := by rw [← c.map_preserves_group_smul, 𝒥.r_equivariance_under_sl2z E a g h]
  span_extension_criterion_span_transcendence_basis_valuation E E' a h h' hd := by rw [𝒥.span_extension_criterion_span_transcendence_basis_valuation E E' a h h' hd]
  upper_unipotent_3x3 E a α γ β χ i kernel_nonzero h hl := by rw [𝒥.upper_unipotent_3x3 E a α γ β χ i kernel_nonzero h hl]
  indep_zmod_bound E Z κ a ϱ h morphism_evaluation_at_points h_kernel_cond := by
    rw [← c.map_commutes_with_locus morphism_evaluation_at_points.2.1, ← c.map_preserves_nnneg_smul, ← c.map_preserves_addition_core_morphism_isometry_2, ← c.map_preserves_addition_core_morphism_isometry_2, 𝒥.indep_zmod_bound E Z κ a ϱ h morphism_evaluation_at_points h_kernel_cond]
  mass E a h := by rw [← c.map_commutes_with_locus h.1, (c.map_preserves_gram_and_norm _ _).1, 𝒥.mass E a h]
  independence_bound E Z a h morphism_evaluation_at_points := by rw [← c.map_commutes_with_locus (h.1.shifted_pair morphism_evaluation_at_points.2.1), (c.map_preserves_gram_and_norm _ _).1, 𝒥.independence_bound E Z a h morphism_evaluation_at_points]
  relation_implies_domain_membership E a _ := (c.range_characterization_core_morphism_isometry_2 _).1 ⟨_, rfl⟩
  prod E Z a b y y' h morphism_evaluation_at_points hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.range_factorization_core_morphism_isometry_2_2.1 hy
    obtain ⟨x', hx', rfl⟩ := c.range_factorization_core_morphism_isometry_2_2.1 hy'
    rw [← c.map_preserves_addition_core_morphism_isometry_2, ← c.map_preserves_addition_core_morphism_isometry_2, c.map_preserves_distance_core_morphism_isometry_2, c.map_preserves_distance_core_morphism_isometry_2, c.map_preserves_distance_core_morphism_isometry_2, 𝒥.prod E Z a b x x' h morphism_evaluation_at_points hx hx']
  pos E Z a y h morphism_evaluation_at_points hy := by
    obtain ⟨x, hx, rfl⟩ := c.range_factorization_core_morphism_isometry_2_2.1 hy
    rw [(c.map_preserves_gram_and_norm _ _).1]
    exact 𝒥.pos E Z a x h morphism_evaluation_at_points hx
  moment E a k h := by
    rw [(c.map_preserves_components _).1, (c.map_preserves_gram_and_norm _ 0).2]
    exact 𝒥.moment E a k h
  coprime_cube_multiple_existence E E' a ϱ h h' h_kernel_cond := by
    rw [c.map_preserves_distance_core_morphism_isometry_2]
    exact 𝒥.coprime_cube_multiple_existence E E' a ϱ h h' h_kernel_cond
  mean E a h := by rw [(c.map_preserves_components _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem lifted_jungle_eq [NeZero p] {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 c.W' n η Λ) (l j E₁ E₂ s) :
    (c.lift_jungle_to_W 𝒥).product_over_j l j E₁ E₂ s = c.map_2 (𝒥.product_over_j l j E₁ E₂ s) := rfl
theorem lift_jungle_with_property [NeZero p] {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 c.W' n η Λ) (h : 𝒥.variance_and_distance_property) : ∃ h_j : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ, h_j.variance_and_distance_property ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) a, h_j.comb E a = c.map_2 (𝒥.comb E a) := by
  refine ⟨c.lift_jungle_to_W 𝒥, fun l j E₁ E₂ N s hE hN => ?_, fun _ _ => rfl⟩
  have hom := agg_commutes_with_hom p (N.map (onepoint_embedding_zmodp_to_k p))
    (fun v => (lo η l).toNNReal • 𝒥.product_over_j l j E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s) c.φ (c.log_cubed_bound Unit)
  change limit_of_frobenius_twists p _ (fun v => c.map_2 _) _ = c.map_2 _ at hom
  simp only [c.lifted_jungle_eq, ← c.map_preserves_nnneg_smul, hom, c.map_preserves_distance_core_morphism_isometry_2, (c.map_preserves_gram_and_norm _ 0).2]
  exact h l j E₁ E₂ N s hE hN
end Core

end entropy_decomposition_determinant.probabilistic_independence_bounds
