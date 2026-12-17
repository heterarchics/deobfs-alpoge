module
public import Proofs.zeta_subgroup_relations
public import Proofs.group_action_lift_module
public import Proofs.probabilistic_independence_core
import Proofs.teichmuller_cone_preservation
import all Proofs.probabilistic_independence_core

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

theorem extension_homomorphism_existence {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F} (h : zeta_flatness_and_base m κ ζ)
    (inv : filtration_tag_submodule.rank_invariant_under_action (fun N : {N : theta_function_properties_trace_identities_and_valuation_bounds p m // fg_or_eventually N} => ζ N.1)
      fun (g : transfer_structure_congruence p m) N => ⟨map_submodule_by_linear g N.1, N.2.map_submodule_by_linear g⟩)
    (multiplicative_theta_operator_algebra : ∀ l j, j ≤ m + 1 → ∃ o, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index (1 : transfer_structure_congruence p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index (1 : transfer_structure_congruence p m) l) j') ∨ condition_at_index 1 l N →
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (ζ (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index (1 : transfer_structure_congruence p m) l) j)) o (ζ N)) :
    ∃ (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (X : equivariant_zeta_structure m Ω κ) (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ),
      ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = ζ N := by
  obtain ⟨Ω, φ, hφ, a, x, mass, hx, move⟩ := filtration_tag_submodule.exists_lifted_module_with_action
    (fun N => Subtype.ext (one_one_id N.1)) (fun g g' N => Subtype.ext (transitivity_of g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [map_preserves_bot_module_map_teichmuller] using h.bot
  classical
  let h_q : theta_function_properties_trace_identities_and_valuation_bounds p m → Ω.F := fun N => if hN : fg_or_eventually N then x ⟨N, hN⟩ else 0
  have e₀ : ∀ N (hN : fg_or_eventually N), h_q N = x ⟨N, hN⟩ := fun N hN => dite_eq_left hN
  have e : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (h_q N) = ζ N := fun N hN => by rw [e₀ N hN, hx]
  refine ⟨Ω, ⟨⟨a.togroup_action_on_matroid, a.theta_log_map⟩, h_q, h.pull φ (hφ Unit) e mass, fun g N hN => ?_, fun g l j hj => ?_⟩,
    φ, hφ, e⟩
  · rw [e₀ N hN, e₀ _ (hN.map_submodule_by_linear g)]; exact move g _
  obtain ⟨o, weight_inverse_exists, transitive_via⟩ := multiplicative_theta_operator_algebra l j hj
  have kl : finite_strict_complete_distance.preserves_length (φ.comp (a.hom g⁻¹)) := fun ι _ S => (hφ ι _).trans (a.theta_log_map g⁻¹ ι S)
  have back : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule _ (kl Unit) (h_q N) = ζ (map_submodule_by_linear g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.map_submodule_by_linear g⁻¹), e₀ N hN, e₀ _ (hN.map_submodule_by_linear g⁻¹), ← move g⁻¹ ⟨N, hN⟩]
    rfl
  have alg_hom_result : ∀ i, map_submodule_by_linear g⁻¹ (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) i) = height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index 1 l) i := fun i => by
    rw [g_fixes_shifted_a, ← inv_mul_cancel g]; rfl
  have hg : ∀ i, fg_or_eventually (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) i) := fun _ => span_finite_is_good (Set.toFinite _)
  refine ⟨M, _, kl, o, by rw [back _ (hg j), alg_hom_result]; exact weight_inverse_exists, fun N hN => ?_⟩
  have hN' : fg_or_eventually N := hN.elim (fun ⟨i, _, hi⟩ => hi ▸ hg i) condition_at_index.implies_module_map_teichmuller_5
  rw [back _ (hg j), back _ hN', alg_hom_result]
  refine transitive_via _ (hN.imp (fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [e, alg_hom_result]⟩) fun h => ?_)
  simpa only [inv_mul_cancel] using h.map_submodule_by_linear g⁻¹

variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W) {n : ℕ}

def restrict_coeval (ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n) : measure_minkowski_constructions.greedy_basis_inductive W n := fun E a => c.core_morphism_map (ζ E a)

omit [NeZero p] in
private theorem weight_double_complement (l : ℝ≥0) {Γ : Type} {Z : saturation_set → Γ} (h : Loc Z) :
    c.core_morphism_map (measure_minkowski_constructions.scaled_ker_projection c.W' l Z) = measure_minkowski_constructions.scaled_ker_projection W l Z := by
  rw [measure_minkowski_constructions.scaled_ker_projection, c.nnonneg_smul]
  exact congrArg (l • ·) (c.localized_construction h)

omit [NeZero p] in
private theorem comp_hom_eval_commutes {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom c.W'.M.tomatroid_structure_entropy_decomposition_determinant_4}
    (h : finite_strict_complete_distance.preserves_length φ) (x : Ω.F) :
    finite_strict_complete_distance.lift_filter_from_submodule (c.φ.comp φ) (h.comp c.theta_log_map Unit) x = c.core_morphism_map (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) x) := rfl

theorem lifted_weighted_structure_preserves_bound {ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : measure_minkowski_constructions.minkowski_functional_axioms ζ κ κ₁ l) :
    measure_minkowski_constructions.minkowski_functional_axioms (restrict_coeval c ζ) κ κ₁ l where
  add E a b hE := by simp only [restrict_coeval, h.add E a b hE, c.additive_probabilistic_independence_bounds]
  smul E t a hE := by simp only [restrict_coeval, h.smul E t a hE, c.nnonneg_smul]
  gram E a b hE := by simp only [restrict_coeval, (c.embedding_preserves_gram_and_norm _ _).1, h.gram E a b hE]
  sub E i a hE ha := by simp only [restrict_coeval, h.sub E i a hE ha]
  r_equivariance_under_sl2z E a g hE := by simp only [restrict_coeval, ← c.map_preserves_group_smul, h.r_equivariance_under_sl2z E a g hE]
  apply_equiv_x E a α γ β χ ne hβ hE hl := by simp only [restrict_coeval, h.apply_equiv_x E a α γ β χ ne hβ hE hl]
  indep_zmod_bound E Z f a hE one_point_weighted_sum_probabilistic_independence_bounds ha := by
    simp only [restrict_coeval, ← weight_double_complement c l one_point_weighted_sum_probabilistic_independence_bounds.2.1, ← c.additive_probabilistic_independence_bounds, h.indep_zmod_bound E Z f a hE one_point_weighted_sum_probabilistic_independence_bounds ha]
  mod E E' a hE h_k_exists_3 := by simpa only [restrict_coeval, c.core_map_is_isometry.dist_eq] using h.mod E E' a hE h_k_exists_3
  indep_measure_bound E Z a hE one_point_weighted_sum_probabilistic_independence_bounds := by
    show fin_sum_inclusion (c.core_morphism_map _) _ = _
    rw [← weight_double_complement c 1 (one_point_weighted_sum_probabilistic_independence_bounds.1.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds.2.1), (c.embedding_preserves_gram_and_norm _ _).1]
    exact h.indep_measure_bound E Z a hE one_point_weighted_sum_probabilistic_independence_bounds
  relation_implies_domain_membership E a _ := (c.embedding_range_characterization _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE one_point_weighted_sum_probabilistic_independence_bounds hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.range_factorization_core_morphism_isometry_2_3.1 hy
    obtain ⟨x', hx', rfl⟩ := c.range_factorization_core_morphism_isometry_2_3.1 hy'
    simpa only [restrict_coeval, ← c.additive_probabilistic_independence_bounds, c.core_map_is_isometry.dist_eq] using h.prod E Z a b x x' hE one_point_weighted_sum_probabilistic_independence_bounds hx hx'
  mean E a hE := by simp only [restrict_coeval, (c.map_preserves_components _).2, h.mean E a hE]
  tail E a A hE := by
    simp only [restrict_coeval, ← c.commutes_with_probabilistic_independence_bounds, c.core_map_is_isometry.dist_eq, (c.embedding_preserves_gram_and_norm (ζ E a) (ζ E a)).2]
    exact h.tail E a A hE

private def lift_structure_along_map {ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ}
    {E : σ × Bool → saturation_set → ZMod (p ^ n)} (b : multi_block_zeta_structure ζ κ j E) : multi_block_zeta_structure (restrict_coeval c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  theta_log_map β := (b.theta_log_map β).comp c.theta_log_map
  multidim_character_sum β β' N N' ne hN hN' := by
    rw [comp_hom_eval_commutes c (b.theta_log_map β), comp_hom_eval_commutes c (b.theta_log_map β'), (c.embedding_preserves_gram_and_norm _ _).1]
    exact b.multidim_character_sum β β' N N' ne hN hN'
  h_index_le_j β y i hi := congrArg c.core_morphism_map (b.h_index_le_j β y i hi)
  pair_element_is_X β i hi := congrArg c.core_morphism_map (b.pair_element_is_X β i hi)

theorem global_zeta_properties.core_morphism_map {ζ : measure_minkowski_constructions.greedy_basis_inductive c.W' n} {κ : ℝ} (h : global_zeta_properties ζ κ) : global_zeta_properties (restrict_coeval c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, hz⟩ := h.zeta; ⟨κ₁, l, lifted_weighted_structure_preserves_bound c hz⟩
  normal E a hE := by
    show sub_equiv_mapped_inductive (c.core_morphism_map (ζ E a))
    rw [sub_equiv_mapped_inductive, (c.map_preserves_components _).1, (c.embedding_preserves_gram_and_norm (ζ E a) (ζ E a)).2]
    exact h.normal E a hE
  blocks j E hj hE := let ⟨b⟩ := h.blocks j E hj hE; ⟨lift_structure_along_map c b⟩

end entropy_decomposition_determinant.module_map_teichmuller
