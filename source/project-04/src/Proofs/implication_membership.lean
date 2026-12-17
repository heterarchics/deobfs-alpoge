import Proofs.spanning_set_filtration
import Proofs.graph_ring_hom_valuation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.graph_ring_hom_valuation
open IntermediateField GT reduction_valuation_roth Submodule Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem membership_char {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ sub_of_unit φ G ↔ ∃ g ∈ G, (g, b) ∈ A_is_normal φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, projection_in_sort.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (projection_in_sort.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem implication_chain_five_graph_ring_hom_valuation : derivation_approximation_framework.implication_chain_five_derivation_approximation_framework := by
  intro lifted_char_poly_eval valuation_extension_property_instance _ tag_of sigma_tendsto_at_top scaled_pair_construction_from_families model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb monomial_weight value_group_s lo hc hs gt
  have := char_zero_extension dual_algebraic_closure_Q Ω
  have := char_zero_extension dual_algebraic_closure_Q (adjoin dual_algebraic_closure_Q (range s))
  have hc' := fun c => projection_in_sort.2 (hc c)
  have hs' := fun j => projection_in_sort.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames valuation_extension_property_instance fg tb monomial_weight value_group_s hc' hs'
  obtain ⟨D, f, -⟩ := (lifted_char_poly_eval Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (lifted_char_poly_eval _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, half_dim_intersection⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => value_group_s (x' m)
  refine last_active_index tag_of sigma_tendsto_at_top scaled_pair_construction_from_families fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) half_dim_intersection.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := from_sum_elim_card_bound (k := dual_algebraic_closure_Q) (F := fun w => pred_intersection D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (subfield_gen hc' hs')
    (fun _ _ h => algebraic_identity_TEPQ hc' tb monomial_weight.2.1 hs' a h) b'.1 half_dim_intersection
    (fun c p => (pair_def (fun m => projection_in_sort.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨pred_intersection_iff.2 fun O _ => pred_zero_iff.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (membership_char.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb monomial_weight value_group_s lo hc hs (fun j => projection_in_sort.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => membership_char.2 ((h r p).imp fun _ q => ⟨pred_intersection_iff.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨pred_intersection_iff.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => pred_intersection_iff.1 (m α)⟩
end derivation_approximation_framework.graph_ring_hom_valuation
