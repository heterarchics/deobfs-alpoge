import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem to_fin_n : prop_is_h := by
  intro drop_prefix_x sp en norm_ratio_bound_special scaled_lift_vector_extended_scheme_cofinal_bounds K _ _ _ X s g L b hb hL
  refine ⟨fun hg h2 => (exists_power_basis sp X hg h2).1, fun f hf => ?_⟩
  obtain ⟨M, Q, hQ⟩ := en dual_algebraic_closure_Q K X s b hb L
  obtain ⟨S, T, -, -, hS, hT, h⟩ := (drop_prefix_x.trop dual_algebraic_closure_Q ⊤).neg _ ((drop_prefix_x.trop dual_algebraic_closure_Q ⊤).log _
    (drop_prefix_x.mat dual_algebraic_closure_Q (Fin M) ⊤ _ (fun τ => (exponential_weight_set Q f).map τ.φ) _ (fun i j => (drop_prefix_x.alg dual_algebraic_closure_Q ⊤).atom _ trivial)
      ((norm_ratio_bound_special dual_algebraic_closure_Q ⊤).1 s M 1 b (fun j => (Q j).val X.x) (fun _ => trivial) fun _ => trivial)).1)
  obtain ⟨_, h1⟩ := (drop_prefix_x.totals Unit (pure ()) dual_algebraic_closure_Q (fun _ => RingHom.id dual_algebraic_closure_Q) Empty Empty.elim
    (almost_everywhere_ring_hom_scheme_height_bounds.ring_hom_implies_ae_ring_hom _ (B := fun _ => dual_algebraic_closure_Q) fun _ => RingHom.id dual_algebraic_closure_Q)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) S T hS hT _ h).exists
  refine ⟨S ∪ T, has_transition (RingHom.id dual_algebraic_closure_Q) S - has_transition (RingHom.id dual_algebraic_closure_Q) T, hf, fun E _ _ _ T' morphism_evaluation_at_points => ?_⟩
  simp only [scaled_lift_vector_extended_scheme_cofinal_bounds dual_algebraic_closure_Q K X s b hb L 1 M Q g f one_pos hL hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf)]
  exact h1 E T' morphism_evaluation_at_points

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
