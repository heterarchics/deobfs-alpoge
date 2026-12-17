import Proofs.valuation_intermediate_field
import Proofs.algebraicity_extension_transfer
import Proofs.intermediate_field_nullstellensatz

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.intermediate_field_nullstellensatz
open Filter MvPolynomial Set IntermediateField GT derivation_approximation_framework.mv_poly_degree_and_algebraic_closure

theorem intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz : derivation_approximation_framework.intermediate_field_finite_automorphism_implication_derivation_approximation_framework := by
  intro sub _ fg_implies_finite_span ratio_preimage_under_embedding jet_galois_equivariance_local k K _ _ _ _ _ fg
  by_contra H
  obtain ⟨V, v, hV⟩ := ratio_preimage_under_embedding k K inferInstance fg
  obtain ⟨σ, _, ξ, top, le⟩ := coeff_invert_map fg v
  obtain ⟨W, inj, inverse_and_lift_in_subring, trivial_type_class⟩ : ∃ W : ℕ → IntermediateField k K, W.Injective ∧ (∀ n, transcendence_basis_derivation_property k (W n)) ∧ ∀ n, W n ≠ ⊥ := by
    have e := (Set.Infinite.diff H (finite_singleton ⊥)).natEmbedding
    exact ⟨fun n => e n, Subtype.val_injective.comp e.injective, fun n => (e n).2.1, fun n => (e n).2.2⟩
  choose a b ha hb index_three hW using fun n => (hV (W n) (inverse_and_lift_in_subring n)).elim fun E p => linear_map_preserves_reduction (p.1.trans le) p.2 (trivial_type_class n)
  obtain ⟨δ, d, T, hT, hξ⟩ := nullstellensatz_bounded_degree (k := k) ξ
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, l_sq_le_g, h, hk, hy, top'⟩ := exists_universal_extension_with_full_adjoin k (B := fun _ => K) fun _ => ξ
  have imaginary_part_inequality (n) (o : Option σ) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, (ha n _).trans d]
  have hb1 (n) := (hb n).trans d
  obtain ⟨η, hη⟩ := unit_graph_submodule (B := fun _ => K) (ξ := fun _ => ξ) l_sq_le_g ρ h imaginary_part_inequality hb1 index_three hy
  have f := lead_from_matrix (B := fun _ => K) (ξ := fun _ => ξ) (Y := fun _ => {x | ∀ A ∈ T, eval x A = 0}) l ρ h (fun _ => hξ) (T := fun _ => T) (fun _ => hT) (fun _ => rfl) imaginary_part_inequality hb1 index_three none
    (fun _ => rfl) hη
  have g := algebraicity_via_ring_homomorphism_transfer (B := fun _ => K) sub fg_implies_finite_span l l_sq_le_g ρ h hk hη f (fun i => .inr (some i)) hW inverse_and_lift_in_subring
  obtain ⟨j, hj, fr⟩ := exists_alg_equiv_preserving_trdeg_intermediate_field_nullstellensatz l l_sq_le_g ρ h hk top hy top'
  obtain ⟨C, e⟩ := jet_galois_equivariance_local k F E K j inferInstance fg fr _ g
  obtain ⟨C', e⟩ := equiv_centers l l_sq_le_g ρ h j hj (w := fun n i => aeval ξ (a n i) / aeval ξ (b n)) (fun i => hη (.inr (some i))) e
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m p n q => inj ?_) e
  exact (hW m).trans ((Eq.trans p (Eq.symm q)).trans (hW n).symm)
end derivation_approximation_framework.intermediate_field_nullstellensatz
