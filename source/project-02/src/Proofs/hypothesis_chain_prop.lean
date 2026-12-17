import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem prop_13_hypothesis_chain_holds : prop_13_hypothesis_chain := by
  intro hA hM hSt h_mul_vec_zero hR hP surj_witness hQ hT r_expression hD g_analytic_at L Ω F _ _ _ _ _ _ t hb hg C h_det_norm_lower_bound b r q c hq
  have left_mul_end := hA.mean L Ω t hb
  obtain ⟨S, M, hm, full_closure_witness, hk⟩ := hSt L Ω F t hb hg C b
  obtain ⟨N₀, h0⟩ := hQ L Ω F t hb hg C b S M hm full_closure_witness hk
  have hc : ∀ β : S.dependent_pair_type, ∃ x : Ω, β ∈ S.count_in_N → M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F x := fun β => by
    by_cases h : β ∈ S.count_in_N
    · obtain ⟨x, -, -, hx⟩ := (hm.par β).2.2 h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using hc
  obtain ⟨N', hle, hmem, -⟩ := left_mul_end.level N₀ (univ.image c ∪ S.count_in_N.image x)
  have hq' : reduction_stability C b M N' := fun γ h1 h2 => h0 γ h1 fun a ha => h2 a (hle ha)
  obtain ⟨e, u, ζ, γ, ht⟩ := (hT L Ω t hb C.N N' b).1
  obtain ⟨G, h_main_bound_4, hlen⟩ := r_expression L Ω F t hb hg C b S M hm full_closure_witness hk γ ht.sieve_swap_invariance
  obtain ⟨⟨lam, D, hch⟩, cone_satisfaction⟩ := hD L Ω F t hb hg C b S M hm full_closure_witness hk N' e u ζ γ G hq' ht h_main_bound_4 hlen fun β hβ =>
    ⟨x β, hmem _ (mem_union_right _ (mem_image_of_mem _ hβ)), hx β hβ⟩
  obtain ⟨e1, e2⟩ := g_analytic_at L Ω F t hb hg C b S M hm full_closure_witness hk N' e u ζ γ G r q c ht (by simpa using h_main_bound_4 1)
    (hR L S G e ζ lam D).1 hq fun j => hmem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu := (left_mul_end.pair_AD_satisfies C.N b).1
  have hδ := (h_mul_vec_zero L Ω F t hb hg C).2.1 b S M hm full_closure_witness
  have hl : ∀ β ∈ S.count_in_N, 0 ≤ M.edge_length β := fun β hβ =>
    ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1.le
  have h_delta_nonneg : 0 ≤ delta L C.X b.1 := hδ ▸ div_nonneg (sum_nonneg hl) zero_le_two
  have alg_hom_result := (hP L S G e ζ lam D).1
  refine ⟨fun p hp => ⟨S, M, hm, full_closure_witness, .inl ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_, by simpa using hp⟩⟩, h_delta_nonneg,
    ?_, fun ht_result => ?_⟩
  · simpa using (full_closure_witness.1 i).1
  · rw [← e1, ← e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right alg_hom_result hu.le
  have total_coeff_degree : ∑ i, S.d i = 2 * genus_2 Ω F - 2 := hM.degree L Ω F t hb C.X b S M hm.pre
  obtain ⟨h_mul_le_mul_15, h2⟩ := surj_witness L S G e ζ lam D (by rw [total_coeff_degree]; omega) (by
    by_contra h
    push Not at h
    exact ht_result (cone_satisfaction h.1 h.2))
  rw [← e1]
  refine ⟨fun p hp => ⟨S, M, hm, full_closure_witness, ?_⟩, ?_⟩
  · rcases h_mul_le_mul_15 with ⟨τ, h1, h3, h4⟩ | ⟨β, hβ, h1, h3, h4⟩
    · refine .inl ⟨τ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [sum_mul] at h5
      rw [sum_congr rfl fun β hβ => show (2 * τ β - τ β ^ 2) * M.chain_property β / 2 =
        (2 * τ β - τ β ^ 2) * cross_rel S e lam β / 2 * b.stdBasis_x C.N by rw [hch β hβ]; ring]
      linarith
    · refine .inr ⟨β, hβ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [hch β hβ]
      linarith
  · have h_poly_coeff_nonneg : 0 ≤ G.A e ζ := by
      unfold galois_descent_data_lattice_reduction_main.A weighted_eigenspace_rank_sum
      positivity
    rcases h2 with h | ⟨β, hβ, h⟩
    · have := mul_le_mul_of_nonneg_right h hu.le
      linarith
    · have hn := (mem_filter.1 hβ).1
      have hf := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 full_closure_witness β hn).2 hβ).2).1
      have h1 := single_le_sum hl hn
      have h3 := single_le_sum hl hf
      have h4 := mul_le_mul_of_nonneg_right h hu.le
      have h5 := mul_nonneg h_poly_coeff_nonneg hu.le
      rw [← hch β hβ, reduction_problem_data.chain_property] at h4
      rw [hδ, reduction_problem_data.sum_phi]
      linarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
