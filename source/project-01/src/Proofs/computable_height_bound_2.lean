import Proofs.bounded_integral_coefficients
set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain
namespace derivation_frame_existence

theorem computable_height_bound_chain_derivation_frame_existence : subst_operational_identities → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → filtered_submodule_main_theorem → computable_height_bound_exists_computable_height_bounds_4 := by
  intro pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability sh upper_half_digit n d r d3
  obtain ⟨c, hc⟩ := upper_half_digit n d r d3
  refine ⟨r * c, fun K _ _ rk S F hF sum_is_type_fn => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have theta_nonvanishing_bound := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc K rk _ (map (algebraMap _ K) F) theta_nonvanishing_bound (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (interleave_sequences_arithmetical_definability.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (interleave_sequences_arithmetical_definability.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((pointwise_subset_of_family_eq n _ F).2.2.2.2.2.1 O _).2.2.2.2 sum_is_type_fn⟩
  have height_bound_implications : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 theta_nonvanishing_bound
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have poly_q := one_le_pow₀ (n := c) (one_le_mul_of_one_le_of_one_le height_bound_implications D1)
  have c1 : (0 : ℝ) < c + 1 := by positivity
  refine ⟨g, fun α => ((sh K _).2.1 ((c + 1) * _) (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left c.cast_nonneg) poly_q) ⟨(hg α).1, fun ι => ((hg α).2 ι).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans poly_q))⟩).trans ?_⟩
  rw [rk, mul_assoc, Real.log_mul c1.ne' (one_pos.trans_le poly_q).ne', Real.log_pow, Real.log_mul (one_pos.trans_le height_bound_implications).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos c1]) r.cast_nonneg

end derivation_frame_existence
