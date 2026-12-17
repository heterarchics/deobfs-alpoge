import Proofs.spanning_set_filtration
import Proofs.graph_ring_hom_valuation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.graph_ring_hom_valuation
open IntermediateField GT reduction_valuation_roth Submodule Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem membership_char {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ implies_of_pred φ G ↔ ∃ g ∈ G, (g, b) ∈ subring_of_pairs φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, projection_in_sort.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (projection_in_sort.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem implication_chain_five_graph_ring_hom_valuation : derivation_approximation_framework.global_from_local_section_number_theoretic_transfer_3 := by
  intro main_result_6_2 valuation_extension_property_instance _ tag_of sigma_tendsto_at_top scaled_pair_construction_from_families model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb adjugate_times_eval coeff_map_sum lo hc hs gt
  have := mv_poly_zero_coeff dual_algebraic_closure_Q Ω
  have := mv_poly_zero_coeff dual_algebraic_closure_Q (adjoin dual_algebraic_closure_Q (range s))
  have hc' := fun c => projection_in_sort.2 (hc c)
  have hs' := fun j => projection_in_sort.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames valuation_extension_property_instance fg tb adjugate_times_eval coeff_map_sum hc' hs'
  obtain ⟨D, f, -⟩ := (main_result_6_2 Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (main_result_6_2 _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, ex_mem_degree_sum⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => coeff_map_sum (x' m)
  refine last_active_index tag_of sigma_tendsto_at_top scaled_pair_construction_from_families fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) ex_mem_degree_sum.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := main_conclusion (k := dual_algebraic_closure_Q) (F := fun w => pred_intersection D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (subfield_gen hc' hs')
    (fun _ _ h => adjoin_algebraic_of_algebraically_independent hc' tb adjugate_times_eval.2.1 hs' a h) b'.1 ex_mem_degree_sum
    (fun c p => (lift_to_extended_index (fun m => projection_in_sort.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨pred_intersection_iff.2 fun O _ => pred_zero_iff.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (membership_char.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb adjugate_times_eval coeff_map_sum lo hc hs (fun j => projection_in_sort.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => membership_char.2 ((h r p).imp fun _ q => ⟨pred_intersection_iff.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨pred_intersection_iff.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => pred_intersection_iff.1 (m α)⟩
end derivation_approximation_framework.graph_ring_hom_valuation
