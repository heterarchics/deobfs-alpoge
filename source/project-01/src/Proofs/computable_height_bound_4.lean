import Proofs.bounded_coeff_dependence

set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain Module

namespace derivation_frame_existence.primcodable_structure

theorem computable_height_bound_chain_computable_height_bounds_4 : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → subst_operational_identities → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → e_parameterized_lattice_reduction → computable_height_bound_exists_computable_height_bounds_4 := by
  intro _ trace_ball pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability sh upper_half_digit
  obtain ⟨c, cc, hc⟩ := upper_half_digit
  refine ⟨fun σ => c σ + 1, Computable.succ.comp cc, fun n d d3 K _ _ S F hF sum_is_type_fn => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have theta_nonvanishing_bound := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) d3 K _ (map (algebraMap _ K) F) theta_nonvanishing_bound
    (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (interleave_sequences_arithmetical_definability.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (interleave_sequences_arithmetical_definability.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((pointwise_subset_of_family_eq n _ F).2.2.2.2.2.1 O _).2.2.2.2 sum_is_type_fn⟩
  have height_bound_implications : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 theta_nonvanishing_bound
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have poly_q := one_le_mul_of_one_le_of_one_le height_bound_implications D1
  have b := trace_ball (c (n + d)) 0 (finrank ℚ K) 0 0 _ 0 finrank_pos poly_q
  refine ⟨g, fun α => ((sh K _).2.1 _ (poly_q.trans b.1) (hg α)).trans (b.2.2.2.2.2.2.2.2.trans_eq ?_)⟩
  rw [Real.log_mul (one_pos.trans_le height_bound_implications).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m), derivation_frame_existence.primcodable_structure.computable_cond, add_assoc]

end derivation_frame_existence.primcodable_structure
