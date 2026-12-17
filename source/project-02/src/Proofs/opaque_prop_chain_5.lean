import Proofs.valuation_deriv_axioms
import Proofs.valuation_reduction_map_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

theorem opaque_prop_chain : prop_hypothesis_chain_eight := by
  intro cartan_element_bracket_action product_cardinality_term nat_literal_bound scaled_reduction interleave_sequences_arithmetical_definability inner_product_form bool_flag_fin4 scaling_factor_existence L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := nat_literal_bound L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := interleave_sequences_arithmetical_definability L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := scaled_reduction L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := product_cardinality_term L _ S _ M.sp D _ N hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.norm_bound_term, fun n hn2 r q hq hon => ?_⟩
  have ex : ∀ x, ∃ e : ℕ → F, x ∈ D → divisor_chart_data X n x (reduced_coordinate M x) e ∧ (∀ j i, M.minimal_bound_implies_main X n i (e j) ≤ 1) ∧
      structured_dual_basis_condition S n (M.sp x) (reduction_map_lattice_reduction_core M) fun j => M.scaled_reduction X n (e j) := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨e, he⟩ := inner_product_form L Ω F t ht hg X b S M hM hB n hn2 x (hD.2.1 x hx)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using ex
  obtain ⟨τ, hτ⟩ := (cartan_element_bracket_action Ω F X n).2 d a D _ N e r q ha.lift ha.norm_bound_term (fun x hx => (he x hx).1) hq
  obtain ⟨l, hl, hs⟩ := scaling_factor_existence L Ω F t ht hg X b S M hM d a D N ha hf n (by omega) e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hτ
  have h2 := hσ n (by omega) _ r _ l (bool_flag_fin4 L Ω F t ht hg X b S M hM hB n hn2 r q hq hon)
    (fun x hx => (he x hx).2.2) hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.count_in_N, ρ β = 2 * ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) β := by
    have : ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) (S.H_dominates_image β) = ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) β := by
      have mem : ∀ β ∈ S.count_in_N, S.H_dominates_image β ∈ S.count_in_N := fun β hβ => by
        simp only [galois_frame_structure.count_in_N, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.involution_is_identity] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.H_dominates_image S.H_dominates_image mem mem (fun β _ => S.involution_is_identity β) (fun β _ => S.involution_is_identity β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
