module
public import Proofs.submodule_rank_invariance
public import Proofs.basis_matrix_lift_properties
public import Proofs.submodule_map_preimage

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem height_map_lower_bound {S S' : h.W.M.Sub κ} (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (at_4 h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (h_g_le_n : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (at_4 h.ω g)) N) :
    h.normalized_degree S - h.normalized_degree S' - (finite_strict_complete_distance.theta_log_map S - finite_strict_complete_distance.theta_log_map S') * Real.log N -
        3 * entropy_bound_m (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.normalized_degree (S.map (toF g)) - h.normalized_degree (S'.map (toF g)) := by
  have h_zero_locus_prop : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = matroid_structure_entropy_decomposition_determinant_3.g_S_bound (at_4 h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, field_matrix_toF_int_cast_map h.ω h.b h.b_eq]
  have key := additive_combinatorics_sieve.degree_difference_under_injective_map h.deg (h.free_implies_ext_free S hS) (h.free_implies_ext_free S' hS') (OrderHomClass.mono (h.e κ) hle)
    (at_4 h.ω g) hg hN h_g_le_n
  rw [h.log_cubed_map, h.log_cubed_map, Fintype.card_prod, Fintype.card_prod] at key
  have kernel_nonzero : Nonempty h.D := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos
  have filter_eval_clear_denominator : entropy_bound_m (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (entropy_bound_m (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold entropy_bound_m
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · have k_nonneg : (Fintype.card κ : ℝ) + 2 * Fintype.card κ' = 0 := by exact_mod_cast h0
      rw [h0]
      simp [k_nonneg]
    · have k_nonneg : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [filter_eval_clear_denominator] at key
  unfold normalized_degree
  rw [h_zero_locus_prop S, h_zero_locus_prop S']
  have eval_homogeneous_division_equivalence := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * finite_strict_complete_distance.theta_log_map S - Fintype.card h.D * finite_strict_complete_distance.theta_log_map S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (entropy_bound_m (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := eval_homogeneous_division_equivalence
    _ = _ := by ring

end Ext

end additive_combinatorics_sieve.Field
