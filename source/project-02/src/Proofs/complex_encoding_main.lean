import Proofs.poly_swap_irreducibility
import Proofs.bounded_poly_construction
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open MvPolynomial reduced_basis_valuation bounded_poly_construction

theorem main_theorem_four_hypotheses : theorem_with_four_hypotheses := by
  intro _ hL hT
  refine ⟨fun p D h => truncation_roundtrip p D h, fun D y => truncation_totalDegree_bound D y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C p
    refine ⟨fun h a ha => ha p h, fun h => ?_⟩
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    have hp : p ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
      rw [mem_vanishingIdeal_iff]
      intro a ha
      rw [mem_zeroLocus_iff] at ha
      change eval a p = 0
      exact h a fun q hq => ha q (RingHom.mem_ker.2 hq)
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hp
    exact RingHom.mem_ker.1 hp
  · intro C G h_min_spec h0
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    obtain ⟨f, hf, hfG⟩ := WfDvdMonoid.exists_factors G h_min_spec
    obtain ⟨u, hu⟩ := hfG.symm
    have hmem : f.prod ∈ I := by
      rw [← hu]; exact I.mul_mem_right _ (RingHom.mem_ker.2 h0)
    obtain ⟨b, hb, h_b_in_ideal⟩ := (hI.multiset_prod_mem_iff_exists_mem f).1 hmem
    exact ⟨b, hf b hb, (Multiset.dvd_prod hb).trans hfG.dvd, RingHom.mem_ker.1 h_b_in_ideal⟩
  · intro C G hG h0 a
    refine ⟨fun h => h G h0, fun h p hp => ?_⟩
    obtain ⟨r, rfl⟩ := irreducible_vanishing_implies_divides C hG h0 hp
    rw [map_mul, h, zero_mul]
  · intro G hG
    exact ⟨alt_to_smooth_curve G hG, aeval_z_G_eq_zero G hG⟩
  · intro Γ D y a hD hy ha
    exact eval_of_pair_is_bounded_family hT hD hy ha
  · intro Γ D y hD hy
    exact constructed_poly_irreducible_with_degree_bound hL hT hD hy

end bounded_height_framework.algebraic_independence_bounding
