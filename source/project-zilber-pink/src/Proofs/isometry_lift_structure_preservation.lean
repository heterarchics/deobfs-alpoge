import Proofs.witt_vector_frobenius_4

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set alg_closure_zmod_p_probabilistic_independence_bounds Core)

namespace increment_compatibility
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W) {n : ℕ}

theorem phi_is_isometry_isometry_lift_structure_preservation : finite_strict_complete_distance.preserves_length c.φ := c.theta_log_map

theorem tor_commutes_with_map (N : filtration_pair c.W'.M) (D : ℕ) (t : (positive_valuation_set p)ˣ) (x : c.W'.M.F) :
    c.core_morphism_map (units_to_order_iso_sub (N.tor p D t) • x) = units_to_order_iso_sub ((N.map (phi_is_isometry_isometry_lift_structure_preservation c)).tor p D t) • c.core_morphism_map x := by
  rw [← N.tor_map_naturality (phi_is_isometry_isometry_lift_structure_preservation c)]
  exact map_field_element_smul_units (phi_is_isometry_isometry_lift_structure_preservation c) _ x

theorem distance_preserved_under {x y : c.W'.M.F} {δ : ℝ} : witt_congruence_pair (c.core_morphism_map x) (c.core_morphism_map y) δ ↔ witt_congruence_pair x y δ := transported_distance_eq (phi_is_isometry_isometry_lift_structure_preservation c)

theorem norm_preserved_under_map_isometry_lift_structure_preservation (N : filtration_pair c.W'.M) {x : c.W'.M.F} (h : N.good_matrix_predicate x) : (N.map (phi_is_isometry_isometry_lift_structure_preservation c)).good_matrix_predicate (c.core_morphism_map x) :=
  (probabilistic_independence_bounds.preserves_relation_matroid_filtration_valuation_3 c.φ ((phi_is_isometry_isometry_lift_structure_preservation c) Unit)).2 h

theorem condition_preserved_under_map_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : encoding_function_type c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → saturation_set → ZMod (p ^ n)} {l : A} {N : filtration_pair c.W'.M} (h : norm_compatibility_condition ζ ξ Z l N) :
    norm_compatibility_condition (restrict_coeval c ζ) (fun Z w a => c.core_morphism_map (ξ Z w a)) Z l (N.map (phi_is_isometry_isometry_lift_structure_preservation c)) := by
  refine ⟨fun a => norm_preserved_under_map_isometry_lift_structure_preservation c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← tor_commutes_with_map]
  exact (distance_preserved_under c).2 hD

variable [NeZero p]

theorem relation_preserved_under_map_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : encoding_function_type c.W' n} (h : zeta_xi_axioms ζ ξ) :
    zeta_xi_axioms (restrict_coeval c ζ) fun Z w a => c.core_morphism_map (ξ Z w a) where
  base E a hE := congrArg c.core_morphism_map (h.base E a hE)
  pull Z L w a one_point_weighted_sum_probabilistic_independence_bounds hL hw := congrArg c.core_morphism_map (h.pull Z L w a one_point_weighted_sum_probabilistic_independence_bounds hL hw)
  r_equivariance_under_sl2z Z w a g one_point_weighted_sum_probabilistic_independence_bounds hw := (c.map_preserves_group_smul g _).symm.trans (congrArg c.core_morphism_map (h.r_equivariance_under_sl2z Z w a g one_point_weighted_sum_probabilistic_independence_bounds hw))
  congr Z w w' a one_point_weighted_sum_probabilistic_independence_bounds hw hd := congrArg c.core_morphism_map (h.congr Z w w' a one_point_weighted_sum_probabilistic_independence_bounds hw hd)
  normalized_transfer_map Z l one_point_weighted_sum_probabilistic_independence_bounds := by
    obtain ⟨_, hN⟩ := h.normalized_transfer_map Z l one_point_weighted_sum_probabilistic_independence_bounds
    exact ⟨_, condition_preserved_under_map_isometry_lift_structure_preservation c hN⟩
  entropy_dual_neg := by
    intro _ B _ _ _ _ Z Z' one_point_weighted_sum_probabilistic_independence_bounds hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.entropy_dual_neg (B := B) Z Z' one_point_weighted_sum_probabilistic_independence_bounds hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, condition_preserved_under_map_isometry_lift_structure_preservation c k, condition_preserved_under_map_isometry_lift_structure_preservation c k'⟩
  apply_equiv_x E a α γ i χ ne hE hl := congrArg c.core_morphism_map (h.apply_equiv_x E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem comp_hom_eval_commutes {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom c.W'.M.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length φ) (x : Ω.F) :
    finite_strict_complete_distance.lift_filter_from_submodule (c.φ.comp φ) (h.comp (phi_is_isometry_isometry_lift_structure_preservation c) Unit) x = c.core_morphism_map (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) x) := step_function_structure_entropy_decomposition_determinant.ext rfl

def lift_structure_along_map {ζ : greedy_basis_inductive c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → saturation_set → ZMod (p ^ n)}
    (b : multi_block_zeta_structure ζ κ j E) : multi_block_zeta_structure (restrict_coeval c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  theta_log_map β := (b.theta_log_map β).comp (phi_is_isometry_isometry_lift_structure_preservation c)
  multidim_character_sum β β' N N' ne hN hN' := by
    rw [comp_hom_eval_commutes c (b.theta_log_map β), comp_hom_eval_commutes c (b.theta_log_map β'), (c.embedding_preserves_gram_and_norm _ _).1, b.multidim_character_sum β β' N N' ne hN hN']
  h_index_le_j β y i hi := by rw [comp_hom_eval_commutes c (b.theta_log_map β), b.h_index_le_j β y i hi]; rfl
  pair_element_is_X β i hi := by rw [comp_hom_eval_commutes c (b.theta_log_map β), b.pair_element_is_X β i hi]; rfl

theorem approximation_preserved_under_map_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : encoding_function_type c.W' n} {κ : ℝ} (h : action_condition_algebraic_number_theory_minkowski ζ ξ κ) :
    action_condition_algebraic_number_theory_minkowski (restrict_coeval c ζ) (fun Z w a => c.core_morphism_map (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨lift_structure_along_map c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (transported_distance_eq (phi_is_isometry_isometry_lift_structure_preservation c)).2 (hD x hx)
  rw [map_field_element_smul_units (phi_is_isometry_isometry_lift_structure_preservation c), units_map_commutes_with_witt_vector_map _ _ (phi_is_isometry_isometry_lift_structure_preservation c)] at key
  exact key

end increment_compatibility

theorem module_instance_algebraic_number_theory_minkowski : increment_compatibility := fun _ _ _ _ c _ _ _ _ =>
  ⟨increment_compatibility.relation_preserved_under_map_isometry_lift_structure_preservation c, increment_compatibility.approximation_preserved_under_map_isometry_lift_structure_preservation c⟩

end bounded_height_framework.algebraic_number_theory_minkowski
