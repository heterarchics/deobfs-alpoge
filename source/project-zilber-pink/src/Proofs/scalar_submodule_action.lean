module
public import Proofs.admissible_sublattice_scaling

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace jacobian_semimodule_scaling
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} {p_ne_o : measure_preserving_embedding_structure T ω f} {B : field_structure_field_valuation_galois T ω f}
  {κ : Type} [Fintype κ]

theorem scalar_action_additive (s t : ℝ) {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A ∈ all_germs_degenerate p_ne_o B κ) :
    scale_submodule p_ne_o (s + t) A = scale_submodule p_ne_o s (scale_submodule p_ne_o t A) := by
  apply (p_ne_o.J κ).injective
  rw [scale_J_commutes hA, scale_J_commutes (scale_preserves_admissible hA t), scale_J_commutes hA, ring_like_structure_on_relation.add_apply_2 _ _ hA.1]

theorem scalar_action_zero_identity {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A ∈ all_germs_degenerate p_ne_o B κ) : scale_submodule p_ne_o 0 A = A := by
  apply (p_ne_o.J κ).injective
  rw [scale_J_commutes hA, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hA.1]

theorem scalar_action_order_iff (r : ℝ) {A A' : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A ∈ all_germs_degenerate p_ne_o B κ) (hA' : A' ∈ all_germs_degenerate p_ne_o B κ) :
    scale_submodule p_ne_o r A ≤ scale_submodule p_ne_o r A' ↔ A ≤ A' := by
  rw [← (p_ne_o.J κ).le_iff_le, scale_J_commutes hA, scale_J_commutes hA', ring_like_structure_on_relation.strict_mono_iff _ hA.1 hA'.1, (p_ne_o.J κ).le_iff_le]

theorem rel_not_infinite (r : ℝ) : T.rel (B.u κ) (T.nat_poly_bound_growth_bound_predicates r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).rel_scaled_by_t hr]
    exact ENNReal.ofReal_ne_top
  · have hle : B.u κ ≤ T.nat_poly_bound_growth_bound_predicates r (B.u κ) := by
      have e : B.u κ = T.nat_poly_bound_growth_bound_predicates (-r) (T.nat_poly_bound_growth_bound_predicates r (B.u κ)) := by
        rw [← ring_like_structure_on_relation.add_apply_2 _ _ B.u_is_closed, neg_add_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity B.u_is_closed]
      calc B.u κ = T.nat_poly_bound_growth_bound_predicates (-r) (T.nat_poly_bound_growth_bound_predicates r (B.u κ)) := e
        _ ≤ T.nat_poly_bound_growth_bound_predicates r (B.u κ) := T.infl_bound_via (-r) (by linarith) _ (T.power_in_span r _ B.u_is_closed)
    rw [T.rel_zero_of_le hle]
    exact ENNReal.zero_ne_top

theorem scalar_action_preserves_set {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A ∈ finite_rel_sublattice p_ne_o B κ) (r : ℝ) : scale_submodule p_ne_o r A ∈ finite_rel_sublattice p_ne_o B κ := by
  refine ⟨scale_preserves_admissible hA.1 r, ?_⟩
  rw [scale_J_commutes hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_not_infinite r, ?_⟩)
    (T.rel_triangle_ineq _ (T.nat_poly_bound_growth_bound_predicates r (B.u κ)) _)
  rw [ring_like_structure_on_relation.rel_scaled_by_t r B.u_is_closed hA.1.1]
  exact hA.2

variable (p_ne_o B) in
def shift_conjugated_by_iso (s : ℝ) (κ : Type) [Fintype κ] : finite_rel_sublattice p_ne_o B κ ≃o finite_rel_sublattice p_ne_o B κ where
  toFun A := ⟨scale_submodule p_ne_o (-s) A.1, scalar_action_preserves_set A.2 _⟩
  invFun A := ⟨scale_submodule p_ne_o s A.1, scalar_action_preserves_set A.2 _⟩
  left_inv A := Subtype.ext (by
    change scale_submodule p_ne_o s (scale_submodule p_ne_o (-s) A.1) = A.1
    rw [← scalar_action_additive _ _ A.2.1, add_neg_cancel, scalar_action_zero_identity A.2.1])
  right_inv A := Subtype.ext (by
    change scale_submodule p_ne_o (-s) (scale_submodule p_ne_o s A.1) = A.1
    rw [← scalar_action_additive _ _ A.2.1, neg_add_cancel, scalar_action_zero_identity A.2.1])
  map_rel_iff' {A A'} := by
    change scale_submodule p_ne_o (-s) A.1 ≤ scale_submodule p_ne_o (-s) A'.1 ↔ A.1 ≤ A'.1
    exact scalar_action_order_iff _ A.2.1 A'.2.1

theorem neg_scalar_iso_apply (s : ℝ) (A : finite_rel_sublattice p_ne_o B κ) : (shift_conjugated_by_iso p_ne_o B s κ A).1 = scale_submodule p_ne_o (-s) A.1 := rfl

end jacobian_semimodule_scaling

end additive_combinatorics_sieve.Field
