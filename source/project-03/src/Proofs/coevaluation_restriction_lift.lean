module
public import Proofs.zeta_map_complementary_subgroups
public import Proofs.rank_invariant_group_action
public import Proofs.core_morphism_isometry
import Proofs.cone_module_map_preservation
import all Proofs.core_morphism_isometry

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

theorem sweep_map_factorization {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {ζ : cost_structure p m → M.F} (h : zeta_flatness_and_base m κ ζ)
    (inv : filtration_tag_submodule.rank_invariant_under_action (fun N : {N : cost_structure p m // fg_or_eventually N} => ζ N.1) fun (g : transfer_structure_congruence p m) N => ⟨map_scalar_mult g N.1, N.2.map_scalar_mult g⟩)
    (multiplication_is_invariant : ∀ l j, j ≤ m + 1 → ∃ o, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ (span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) j') ∨ condition_at_index 1 l N →
        step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (ζ (span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) j)) o (ζ N)) :
    ∃ (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X : equivariant_zeta_structure m Ω κ) (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ),
      ∀ N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := filtration_tag_submodule.group_action_realization
    (σ := fun (g : transfer_structure_congruence p m) (N : {N : cost_structure p m // fg_or_eventually N}) => ⟨map_scalar_mult g N.1, N.2.map_scalar_mult g⟩)
    (fun N => Subtype.ext (one_smul_2 N.1)) (fun g g' N => Subtype.ext (mul_smul_2 g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [map_preserves_bot_module_map_teichmuller] using h.bot
  let h_q : cost_structure p m → Ω.F := fun N => if hN : fg_or_eventually N then x₀ ⟨N, hN⟩ else 0
  have eq_x0 : ∀ {N} (hN : fg_or_eventually N), h_q N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (h_q N) = ζ N := fun N hN => by rw [eq_x0 hN, hx]
  have r_equivariance_under_sl2z : ∀ g N, fg_or_eventually N → a.to_module_map g (h_q N) = h_q (map_scalar_mult g N) := fun g N hN => by
    rw [eq_x0 hN, eq_x0 (hN.map_scalar_mult g), move]
  refine ⟨Ω, ⟨⟨a.togroup_action_on_matroid, a.log_cubed_bound⟩, h_q, h.pull φ (hφ Unit) e mass, r_equivariance_under_sl2z, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have log_cubed_bound : finite_strict_complete_distance.preserves_length (φ.comp (a.hom g⁻¹)) := finite_strict_complete_distance.preserves_length.comp (a.log_cubed_bound g⁻¹) hφ
  have back : ∀ N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone (φ.comp (a.hom g⁻¹)) (log_cubed_bound Unit) (h_q N) = ζ (map_scalar_mult g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.map_scalar_mult g⁻¹), ← r_equivariance_under_sl2z g⁻¹ N hN]
    rfl
  have line : ∀ i, map_scalar_mult g⁻¹ (span_scaled_element (probabilistic_independence_bounds.step_update g l) i) = span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) i := fun i => by
    rw [map_commutes_with_generator, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, H_dominates_image, step_bound_transfer⟩ := multiplication_is_invariant l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), log_cubed_bound, o, by rwa [back _ (.inl (component_is_fg _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (component_is_fg _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (component_is_fg _ _)), line]
    exact step_bound_transfer _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.implies_module_map_teichmuller_3]
    exact step_bound_transfer _ (.inr (by simpa only [inv_mul_cancel] using hN.map_scalar_mult g⁻¹))

variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W) {n : ℕ}

def restrict_coeval (ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n) : measure_minkowski_constructions.greedy_basis_inductive W n := fun E a => c.map_2 (ζ E a)

omit [NeZero p] in
private theorem restrict_coeval_unfold (ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n) {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) (a) :
    restrict_coeval c ζ E a = c.map_2 (ζ E a) := rfl

omit [NeZero p] in
private theorem comp_homomorphism_commutes {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom c.W'.M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length φ) (x : Ω.F) :
    finite_strict_complete_distance.cone_maps_to_cone (c.φ.comp φ) (h.comp c.log_cubed_bound Unit) x = c.map_2 (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x) := step_function_structure_entropy_decomposition_determinant.ext rfl

omit [NeZero p] in
private theorem restrict_coeval_loc_commutes (l : ℝ≥0) {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) : c.map_2 (measure_minkowski_constructions.approximation_step_frobenius_approximation_convergence c.W' l Z) = measure_minkowski_constructions.approximation_step_frobenius_approximation_convergence W l Z :=
  (c.map_preserves_nnneg_smul l (kernel_quotient_path_construction c.W' Z)).trans (congrArg (l • ·) (c.map_commutes_with_locus h))

theorem restrict_preserves_module_map_teichmuller_2 {ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : measure_minkowski_constructions.minkowski_functional_axioms ζ κ κ₁ l) :
    measure_minkowski_constructions.minkowski_functional_axioms (restrict_coeval c ζ) κ κ₁ l where
  add E a b hE := by rw [restrict_coeval_unfold, restrict_coeval_unfold, restrict_coeval_unfold, h.add E a b hE, c.map_preserves_addition_core_morphism_isometry_2]
  smul E t a hE := by rw [restrict_coeval_unfold, restrict_coeval_unfold, h.smul E t a hE, c.map_preserves_nnneg_smul]
  gram E a b hE := by rw [restrict_coeval_unfold, restrict_coeval_unfold, (c.map_preserves_gram_and_norm _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [restrict_coeval_unfold, restrict_coeval_unfold, h.sub E i a hE h0]
  r_equivariance_under_sl2z E a g hE := by rw [restrict_coeval_unfold, restrict_coeval_unfold, ← c.map_preserves_group_smul, h.r_equivariance_under_sl2z E a g hE]
  eval_succ_poly E a α γ β χ ne hβ hE hl := by rw [restrict_coeval_unfold, restrict_coeval_unfold, h.eval_succ_poly E a α γ β χ ne hβ hE hl]
  indep_zmod_bound E Z f a hE morphism_evaluation_at_points ha := by
    rw [restrict_coeval_unfold, restrict_coeval_unfold, ← restrict_coeval_loc_commutes c l morphism_evaluation_at_points.2.1, ← c.map_preserves_addition_core_morphism_isometry_2, ← c.map_preserves_addition_core_morphism_isometry_2, h.indep_zmod_bound E Z f a hE morphism_evaluation_at_points ha]
  mod E E' a hE h_k_exists_2 := by
    rw [restrict_coeval_unfold, restrict_coeval_unfold, c.core_map_is_isometry.dist_eq]
    exact h.mod E E' a hE h_k_exists_2
  indep_measure_bound E Z a hE morphism_evaluation_at_points := by
    rw [restrict_coeval_unfold, ← restrict_coeval_loc_commutes c 1 (hE.1.computable_pair_computable_function_closure_5_2 morphism_evaluation_at_points.2.1), (c.map_preserves_gram_and_norm _ _).1, h.indep_measure_bound E Z a hE morphism_evaluation_at_points]
  relation_implies_domain_membership E a _ := (c.range_characterization_core_morphism_isometry_2 _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE morphism_evaluation_at_points hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.range_factorization_core_morphism_isometry_2_2.1 hy
    obtain ⟨x', hx', rfl⟩ := c.range_factorization_core_morphism_isometry_2_2.1 hy'
    rw [restrict_coeval_unfold, restrict_coeval_unfold, ← c.map_preserves_addition_core_morphism_isometry_2, ← c.map_preserves_addition_core_morphism_isometry_2, c.core_map_is_isometry.dist_eq, c.core_map_is_isometry.dist_eq,
      c.core_map_is_isometry.dist_eq, h.prod E Z a b x x' hE morphism_evaluation_at_points hx hx']
  mean E a hE := by rw [restrict_coeval_unfold, (c.map_preserves_components _).2, h.mean E a hE]
  tail E a A hE := by
    rw [restrict_coeval_unfold, ← c.map_preserves_dilation, c.core_map_is_isometry.dist_eq, (c.map_preserves_gram_and_norm _ 0).2]
    exact h.tail E a A hE

private def lift_data {ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}
    (b : multi_block_zeta_structure ζ κ j E) : multi_block_zeta_structure (restrict_coeval c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  log_cubed_bound β := (b.log_cubed_bound β).comp c.log_cubed_bound
  greedy_orthogonal_outside β β' N N' ne hN hN' := by
    rw [comp_homomorphism_commutes c (b.log_cubed_bound β), comp_homomorphism_commutes c (b.log_cubed_bound β'), (c.map_preserves_gram_and_norm _ _).1, b.greedy_orthogonal_outside β β' N N' ne hN hN']
  h_index_le_j β y i hi := by rw [comp_homomorphism_commutes c (b.log_cubed_bound β), b.h_index_le_j β y i hi, restrict_coeval_unfold]
  pair_element_is_X β i hi := by rw [comp_homomorphism_commutes c (b.log_cubed_bound β), b.pair_element_is_X β i hi, restrict_coeval_unfold]

theorem global_zeta_properties.map_2 {ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n} {κ : ℝ} (h : global_zeta_properties ζ κ) : global_zeta_properties (restrict_coeval c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, restrict_preserves_module_map_teichmuller_2 c z⟩
  normal E a hE := (map_preserves_iff c.φ (c.log_cubed_bound Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (lift_data c)

end entropy_decomposition_determinant.module_map_teichmuller
