import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

namespace subfield_adjoin_construction

variable {K : Type} [Field K]

theorem integral_adjoin_phi_in_V (V : ValuationSubring K) (R : Subring K) (hR : R ≤ V.toSubring)
    {y : K} (hy : IsIntegral R y) : y ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  have h : IsIntegral V.toSubring y := by
    simpa using IsIntegral.map_of_comp_eq (Subring.inclusion hR) (RingHom.id K) (by ext; rfl) hy
  obtain ⟨z, hz⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  rw [← hz]
  exact z.2

theorem integral_over_image_implies_algebraic (k : Type) [Field k] [Algebra k K] {y : K}
    (hy : IsIntegral (Subring.closure (Set.range (algebraMap k K))) y) : IsAlgebraic k y := by
  obtain ⟨p, hp, he⟩ := hy
  have hsub : Subring.closure (Set.range (algebraMap k K)) ≤ (algebraMap k K).range :=
    Subring.closure_le.mpr fun x hx => hx
  have hl : p.map (Subring.closure (Set.range (algebraMap k K))).subtype ∈
      Polynomial.lifts (algebraMap k K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hsub (p.coeff n).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hp.map _)
  refine (IsIntegral.isAlgebraic ⟨q, hqm, ?_⟩)
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact he

theorem unit_in_subring (k : Type) [Field k] (V : ValuationSubring (integral_span k))
    (hk : Set.range (algebraMap k (integral_span k)) ⊆ V.toSubring) {u y : integral_span k} (hu : u ∈ V)
    (hy : y ∈ padic_integral_closure u) : y ∈ V := by
  have hR : (Algebra.adjoin k {u}).toSubring ≤ V.toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro x (hx | hx)
    · exact hk hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact hu
  have hy' : IsIntegral (Algebra.adjoin k {u}) y := hy
  exact integral_adjoin_phi_in_V V _ hR
    (IsIntegral.map_of_comp_eq (RingHom.id _) (RingHom.id _) (by ext; rfl) hy')

end subfield_adjoin_construction

theorem subfield_adjoin_construction : valuation_aeval_commutes := by
  intro k _ y h1 h2
  apply subfield_adjoin_construction.integral_over_image_implies_algebraic k
  have hmem : y ∈ (⨅ V : {V : ValuationSubring (integral_span k) //
      Set.range (algebraMap k (integral_span k)) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    intro V
    rcases V.1.mem_or_inv_mem (block_to_move k) with h | h
    · exact subfield_adjoin_construction.unit_in_subring k V.1 V.2 h h1
    · exact subfield_adjoin_construction.unit_in_subring k V.1 V.2 h h2
  rw [iInf_valuationSubring_superset] at hmem
  exact hmem

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
