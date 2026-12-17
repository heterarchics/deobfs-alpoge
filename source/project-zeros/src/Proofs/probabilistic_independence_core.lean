module

public import Proofs.combinatorial_variance_bound
import Proofs.morphism_filtration_compat
import Proofs.submodule_lattice_preserve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

structure Core {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) where
  W' : admissible_structure_entropy_decomposition_determinant K
  dense : W'.IsDense
  φ : W'.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4
  is_pow_of_succ : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := W.M) (φ.app ι S) = finite_strict_complete_distance.is_pow_of_succ S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.sub_approximation_closure W.step_family ι
  F : ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → finite_strict_complete_distance.lift_filter_from_submodule φ (is_pow_of_succ Unit) (W'.F x) = W.F x
  g : ∀ (g : equiv_relabeling_as_monodromy_matrix) (y : W'.M.F), finite_strict_complete_distance.lift_filter_from_submodule φ (is_pow_of_succ Unit) (g • y) = g • finite_strict_complete_distance.lift_filter_from_submodule φ (is_pow_of_succ Unit) y
attribute [instance] Core.dense

theorem core_nonempty_probabilistic_independence_bounds_3 {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : admissible_structure_entropy_decomposition_determinant K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := exists_phi_range_eq W
  exact ⟨⟨b.phi_lattice_hom_def, ⟨fun ι _ => b.M_is_univ fun S => (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.transitive_via,
    fun ι _ S => Set.ext_iff.1 (hb ι) S, b.map_F, b.phi_action_commute⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {Γ : Type}
def core_morphism_map (y : c.W'.M.F) : W.M.F := finite_strict_complete_distance.lift_filter_from_submodule c.φ (c.is_pow_of_succ Unit) y
theorem core_map_is_isometry : Isometry c.core_morphism_map := finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _
theorem additive_probabilistic_independence_bounds (x y : c.W'.M.F) : c.core_morphism_map (x ⊞₂ y) = c.core_morphism_map x ⊞₂ c.core_morphism_map y := finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ x y
theorem nnonneg_smul (t : ℝ≥0) (x : c.W'.M.F) : c.core_morphism_map (t • x) = t • c.core_morphism_map x := finite_strict_complete_distance.map_preserves_smul _ _ t x
theorem zero_probabilistic_independence_bounds : c.core_morphism_map 0 = 0 := finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _
theorem embedding_preserves_gram_and_norm (x y : c.W'.M.F) : inner_product_form (c.core_morphism_map x) (c.core_morphism_map y) = inner_product_form x y ∧ norm_from_origin (c.core_morphism_map x) = norm_from_origin x :=
  ⟨finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation _ _ x y, by simpa [norm_from_origin, c.zero_probabilistic_independence_bounds] using c.core_map_is_isometry.dist_eq x 0⟩
theorem map_preserves_components (x : c.W'.M.F) : (c.core_morphism_map x).pushforward_measure = x.pushforward_measure ∧ (c.core_morphism_map x).step_mean = x.step_mean :=
  ⟨finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4 _ _ x, finite_strict_complete_distance.preserves_valuation _ _ x⟩
theorem map_preserves_group_smul (g : equiv_relabeling_as_monodromy_matrix) (x : c.W'.M.F) : c.core_morphism_map (g • x) = g • c.core_morphism_map x := c.g g x
theorem commutes_with_probabilistic_independence_bounds (A : ℝ≥0) (x : c.W'.M.F) : c.core_morphism_map (x.is_rat_trunc A) = (c.core_morphism_map x).is_rat_trunc A :=
  finite_strict_complete_distance.isometry_commutes_with _ _ A x
theorem localized_construction {Z : product_finite_type → Γ} (h : Loc Z) : c.core_morphism_map (kernel_quotient_path_construction c.W' Z) = kernel_quotient_path_construction W Z := c.F _ (kernel_quotient_valid h)
theorem embedding_range_characterization (y : W.M.F) : y ∈ Set.range c.core_morphism_map ↔ step_in_unit_submodule W y := by
  refine ⟨?_, fun h => finite_strict_complete_distance.surjectivity_from_range_condition c.φ (c.is_pow_of_succ Unit) fun a => (c.range Unit _).2 (h a)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨_, rfl⟩
theorem embedding_preserves_core_morphism_isometry_2 (Z : product_finite_type → Γ) (x : c.W'.M.F) : stabilizer_of_coloring Z (c.core_morphism_map x) ↔ stabilizer_of_coloring Z x :=
  forall_congr' fun g => imp_congr_right fun _ => by rw [← c.map_preserves_group_smul, c.core_map_is_isometry.injective.eq_iff]
private theorem embedding_is_isometry (x y : c.W'.M.F) : dist (c.core_morphism_map x) (c.core_morphism_map y) = dist x y :=
  c.core_map_is_isometry.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W)
private theorem range_factorization_core_morphism_isometry_2_3 {Γ : Type} {Z : product_finite_type → Γ} {y : W.M.F} :
    good_point_definition W Z y ↔ ∃ x, good_point_definition c.W' Z x ∧ c.core_morphism_map x = y := by
  constructor
  · rintro ⟨hX, hF⟩
    obtain ⟨x, rfl⟩ := (c.embedding_range_characterization _).2 hX
    exact ⟨x, ⟨fun t => by simp [admissible_structure_entropy_decomposition_determinant.IsDense.dense], (c.embedding_preserves_core_morphism_isometry_2 Z x).1 hF⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨(c.embedding_range_characterization _).1 ⟨x, rfl⟩, (c.embedding_preserves_core_morphism_isometry_2 Z x).2 hx⟩
private def lift_junction_to_W [NeZero p] {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 c.W' n η Λ) : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ where
  comb E a := c.core_morphism_map (𝒥.comb E a)
  sum_superadditive E a b h := by rw [𝒥.sum_superadditive E a b h, c.additive_probabilistic_independence_bounds]
  transform_smul_linear E t a h := by rw [𝒥.transform_smul_linear E t a h, c.nnonneg_smul]
  gram E a b h := by rw [(c.embedding_preserves_gram_and_norm _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  r_equivariance_under_sl2z E a g h := by rw [← c.map_preserves_group_smul, 𝒥.r_equivariance_under_sl2z E a g h]
  span_extension_criterion_span_transcendence_basis_valuation E E' a h h' hd := by rw [𝒥.span_extension_criterion_span_transcendence_basis_valuation E E' a h h' hd]
  rel_update E a α γ β χ i kernel_nonzero_2 h hl := by rw [𝒥.rel_update E a α γ β χ i kernel_nonzero_2 h hl]
  indep_zmod_bound E Z κ a ϱ h one_point_weighted_sum_probabilistic_independence_bounds h_kernel_cond := by
    rw [← c.localized_construction one_point_weighted_sum_probabilistic_independence_bounds.2.1, ← c.nnonneg_smul, ← c.additive_probabilistic_independence_bounds, ← c.additive_probabilistic_independence_bounds,
      𝒥.indep_zmod_bound E Z κ a ϱ h one_point_weighted_sum_probabilistic_independence_bounds h_kernel_cond]
  mass E a h := by rw [← c.localized_construction h.1, (c.embedding_preserves_gram_and_norm _ _).1, 𝒥.mass E a h]
  independence_bound E Z a h one_point_weighted_sum_probabilistic_independence_bounds := by rw [← c.localized_construction (h.1.shifted_pair one_point_weighted_sum_probabilistic_independence_bounds.2.1), (c.embedding_preserves_gram_and_norm _ _).1, 𝒥.independence_bound E Z a h one_point_weighted_sum_probabilistic_independence_bounds]
  relation_implies_domain_membership E a _ := (c.embedding_range_characterization _).1 ⟨_, rfl⟩
  prod E Z a b y y' h one_point_weighted_sum_probabilistic_independence_bounds hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.range_factorization_core_morphism_isometry_2_3.1 hy
    obtain ⟨x', hx', rfl⟩ := c.range_factorization_core_morphism_isometry_2_3.1 hy'
    rw [← c.additive_probabilistic_independence_bounds, ← c.additive_probabilistic_independence_bounds, c.embedding_is_isometry, c.embedding_is_isometry, c.embedding_is_isometry,
      𝒥.prod E Z a b x x' h one_point_weighted_sum_probabilistic_independence_bounds hx hx']
  pos E Z a y h one_point_weighted_sum_probabilistic_independence_bounds hy := by
    obtain ⟨x, hx, rfl⟩ := c.range_factorization_core_morphism_isometry_2_3.1 hy
    rw [(c.embedding_preserves_gram_and_norm _ _).1]
    exact 𝒥.pos E Z a x h one_point_weighted_sum_probabilistic_independence_bounds hx
  moment E a k h := by
    rw [(c.map_preserves_components _).1, (c.embedding_preserves_gram_and_norm _ 0).2]
    exact 𝒥.moment E a k h
  coprime_cube_multiple_existence E E' a ϱ h h' h_kernel_cond := by
    rw [c.embedding_is_isometry]
    exact 𝒥.coprime_cube_multiple_existence E E' a ϱ h h' h_kernel_cond
  mean E a h := by rw [(c.map_preserves_components _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem lifted_jungle_eq [NeZero p] {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 c.W' n η Λ) (l j E₁ E₂ s) :
    (c.lift_junction_to_W 𝒥).product_over_j l j E₁ E₂ s = c.core_morphism_map (𝒥.product_over_j l j E₁ E₂ s) := rfl
theorem lift_junction_with [NeZero p] {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 c.W' n η Λ) (h : 𝒥.variance_bound_property) :
    ∃ h_j_3 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ, h_j_3.variance_bound_property ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) a, h_j_3.comb E a = c.core_morphism_map (𝒥.comb E a) := by
  refine ⟨c.lift_junction_to_W 𝒥, fun l j E₁ E₂ N s hu hN => ?_, fun E a => rfl⟩
  obtain ⟨h₁, h₂⟩ := h l j E₁ E₂ N s hu hN
  have hh : ∀ z, limit_of_frobenius_twists p (N.map (onepoint_embedding_zmodp_to_k p)) (fun v => c.core_morphism_map (z v)) (onepoint_embedding_zmodp_to_k p s) =
      c.core_morphism_map (limit_of_frobenius_twists p (N.map (onepoint_embedding_zmodp_to_k p)) z (onepoint_embedding_zmodp_to_k p s)) := (commorphism_preserves_weighted_sum p _ · _ c.φ (c.is_pow_of_succ Unit))
  simp only [lifted_jungle_eq, ← c.nnonneg_smul, hh, c.embedding_is_isometry]
  exact ⟨(c.embedding_preserves_gram_and_norm _ 0).2 ▸ h₁, h₂⟩
end Core

end entropy_decomposition_determinant.probabilistic_independence_bounds
