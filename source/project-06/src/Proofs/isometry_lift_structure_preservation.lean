import Proofs.witt_vector_frobenius_7

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 alg_closure_zmod_p_probabilistic_independence_bounds Core)

namespace increment_compatibility
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W) {n : ℕ}

theorem phi_is_isometry_isometry_lift_structure_preservation : finite_strict_complete_distance.preserves_length c.φ := c.log_cubed_bound

theorem tor_commutes_with_map (N : filtration_pair c.W'.M) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (x : c.W'.M.F) :
    c.map_2 (units_to_order_iso (N.tor p D t) • x) = units_to_order_iso ((N.map (phi_is_isometry_isometry_lift_structure_preservation c)).tor p D t) • c.map_2 x := by
  rw [← N.torus_map_commutes_with_homomorphism (phi_is_isometry_isometry_lift_structure_preservation c)]
  exact map_field_element_smul_units (phi_is_isometry_isometry_lift_structure_preservation c) _ x

theorem distance_preserved_under {x y : c.W'.M.F} {δ : ℝ} : witt_congruence_pair (c.map_2 x) (c.map_2 y) δ ↔ witt_congruence_pair x y δ := preserved_under_map_module_map_teichmuller_2 (phi_is_isometry_isometry_lift_structure_preservation c)

theorem norm_preserved_under_map_isometry_lift_structure_preservation (N : filtration_pair c.W'.M) {x : c.W'.M.F} (h : N.good_matrix_predicate x) : (N.map (phi_is_isometry_isometry_lift_structure_preservation c)).good_matrix_predicate (c.map_2 x) :=
  (probabilistic_independence_bounds.isometry_preserves_ternary_relation_iff c.φ ((phi_is_isometry_isometry_lift_structure_preservation c) Unit)).2 h

theorem condition_preserved_under_map_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : encoding_function_type c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → product_finite_type → ZMod (p ^ n)} {l : A} {N : filtration_pair c.W'.M} (h : norm_compatibility_condition ζ ξ Z l N) :
    norm_compatibility_condition (restrict_coeval c ζ) (fun Z w a => c.map_2 (ξ Z w a)) Z l (N.map (phi_is_isometry_isometry_lift_structure_preservation c)) := by
  refine ⟨fun a => norm_preserved_under_map_isometry_lift_structure_preservation c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← tor_commutes_with_map]
  exact (distance_preserved_under c).2 hD

variable [NeZero p]

theorem relation_preserved_under_map_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : encoding_function_type c.W' n} (h : zeta_xi_axioms ζ ξ) :
    zeta_xi_axioms (restrict_coeval c ζ) fun Z w a => c.map_2 (ξ Z w a) where
  base E a hE := congrArg c.map_2 (h.base E a hE)
  pull Z L w a morphism_evaluation_at_points hL hw := congrArg c.map_2 (h.pull Z L w a morphism_evaluation_at_points hL hw)
  r_equivariance_under_sl2z Z w a g morphism_evaluation_at_points hw := (c.map_preserves_group_smul g _).symm.trans (congrArg c.map_2 (h.r_equivariance_under_sl2z Z w a g morphism_evaluation_at_points hw))
  congr Z w w' a morphism_evaluation_at_points hw hd := congrArg c.map_2 (h.congr Z w w' a morphism_evaluation_at_points hw hd)
  normalized_weyl_element Z l morphism_evaluation_at_points := by
    obtain ⟨_, hN⟩ := h.normalized_weyl_element Z l morphism_evaluation_at_points
    exact ⟨_, condition_preserved_under_map_isometry_lift_structure_preservation c hN⟩
  exists_independent_single_family := by
    intro _ B _ _ _ _ Z Z' morphism_evaluation_at_points hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.exists_independent_single_family (B := B) Z Z' morphism_evaluation_at_points hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, condition_preserved_under_map_isometry_lift_structure_preservation c k, condition_preserved_under_map_isometry_lift_structure_preservation c k'⟩
  shear_map E a α γ i χ ne hE hl := congrArg c.map_2 (h.shear_map E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem evaluation_commutes_with {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom c.W'.M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length φ) (x : Ω.F) :
    finite_strict_complete_distance.cone_maps_to_cone (c.φ.comp φ) (h.comp (phi_is_isometry_isometry_lift_structure_preservation c) Unit) x = c.map_2 (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x) := step_function_structure_entropy_decomposition_determinant.ext rfl

def lift_data {ζ : greedy_basis_inductive c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}
    (b : multi_block_zeta_structure ζ κ j E) : multi_block_zeta_structure (restrict_coeval c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  log_cubed_bound β := (b.log_cubed_bound β).comp (phi_is_isometry_isometry_lift_structure_preservation c)
  greedy_orthogonal_outside β β' N N' ne hN hN' := by
    rw [evaluation_commutes_with c (b.log_cubed_bound β), evaluation_commutes_with c (b.log_cubed_bound β'), (c.map_preserves_gram_and_norm _ _).1, b.greedy_orthogonal_outside β β' N N' ne hN hN']
  h_index_le_j β y i hi := by rw [evaluation_commutes_with c (b.log_cubed_bound β), b.h_index_le_j β y i hi]; rfl
  pair_element_is_X β i hi := by rw [evaluation_commutes_with c (b.log_cubed_bound β), b.pair_element_is_X β i hi]; rfl

theorem approximation_preserved_under_map_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : encoding_function_type c.W' n} {κ : ℝ} (h : action_condition_algebraic_number_theory_minkowski ζ ξ κ) :
    action_condition_algebraic_number_theory_minkowski (restrict_coeval c ζ) (fun Z w a => c.map_2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨lift_data c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (preserved_under_map_module_map_teichmuller_2 (phi_is_isometry_isometry_lift_structure_preservation c)).2 (hD x hx)
  rw [map_field_element_smul_units (phi_is_isometry_isometry_lift_structure_preservation c), witt_poly_commutes_hom _ _ (phi_is_isometry_isometry_lift_structure_preservation c)] at key
  exact key

end increment_compatibility

theorem module_instance_algebraic_number_theory_minkowski : increment_compatibility := fun _ _ _ _ c _ _ _ _ =>
  ⟨increment_compatibility.relation_preserved_under_map_isometry_lift_structure_preservation c, increment_compatibility.approximation_preserved_under_map_isometry_lift_structure_preservation c⟩

end bounded_height_framework.algebraic_number_theory_minkowski
