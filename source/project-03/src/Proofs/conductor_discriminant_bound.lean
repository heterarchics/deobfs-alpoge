module
public import Proofs.uniform_bounded_irreducible

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField IsDedekindDomain Module

variable {F : Type} [Field F] [NumberField F]

theorem sum_absNorm_bound_by_degree {N : ℕ} (hN : 0 < N) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ l ∈ T, (N : 𝓞 F) ∈ l.asIdeal) :
    ∑ l ∈ T, Real.log (Ideal.absNorm l.asIdeal) ≤ finrank ℚ F * Real.log N := by
  have hdvd : (∏ l ∈ T, l.asIdeal) ∣ Ideal.span {(N : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun l _ m _ hlm => ?_) fun l hl => ?_
    · exact Ideal.isCoprime_of_isMaximal fun h => hlm (HeightOneSpectrum.ext h)
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hT l hl))
  have hle : ∏ l ∈ T, Ideal.absNorm l.asIdeal ≤ N ^ finrank ℚ F := by
    rw [← map_prod, ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity) (map_dvd _ hdvd)
  have kernel_nonzero : ∀ l ∈ T, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  rw [← Real.log_prod kernel_nonzero, ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos fun l hl => lt_of_le_of_ne (by positivity) (kernel_nonzero l hl).symm)
  exact_mod_cast hle

private lemma sum_log_absnorm_nonneg (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma log_discriminant_nonneg_integral_point_heights : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem conductor_lower_bound_one (S : Finset (HeightOneSpectrum (𝓞 F))) : 1 ≤ conductor_bound F S := by
  have := sum_log_absnorm_nonneg S
  have := log_discriminant_nonneg_integral_point_heights (F := F)
  unfold conductor_bound
  linarith

theorem conductor_lower_bound_discriminant (S : Finset (HeightOneSpectrum (𝓞 F))) :
    1 + Real.log |(discr F : ℝ)| ≤ conductor_bound F S := by
  have := sum_log_absnorm_nonneg S
  unfold conductor_bound
  linarith

theorem conductor_enlargement_bound (c : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ S' ∧
      (∀ l ∉ S', ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 F) ∉ l.asIdeal) ∧
      conductor_bound F S' ≤ (1 + Real.log c.factorial) * conductor_bound F S := by
  classical
  have kernel_nonzero : Ideal.span {((c.factorial : ℕ) : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast c.factorial_ne_zero
  set T := (Ideal.finite_factors kernel_nonzero).toFinset
  have hT : ∀ l ∈ T, ((c.factorial : ℕ) : 𝓞 F) ∈ l.asIdeal := fun l hl => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at hl
    exact hl
  refine ⟨S ∪ T, Finset.subset_union_left, fun l hl i hi hic zero_set_degree_bound_degree_bounds_and_linear_dependence => hl ?_, ?_⟩
  · refine Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ?_)
    rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hi hic
    rw [hk, Nat.cast_mul]
    exact l.asIdeal.mul_mem_right _ zero_set_degree_bound_degree_bounds_and_linear_dependence
  have hsum := sum_absNorm_bound_by_degree (F := F) c.factorial_pos T hT
  have h_product_bound_8 := Finset.sum_union_inter (s₁ := S) (s₂ := T)
    (f := fun l => Real.log (Ideal.absNorm l.asIdeal))
  have hint : 0 ≤ ∑ l ∈ S ∩ T, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hST : (∑ l ∈ S ∪ T, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F ≤
      (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log c.factorial := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  have h1 := conductor_lower_bound_one S
  have hc : 0 ≤ Real.log c.factorial := Real.log_natCast_nonneg _
  unfold conductor_bound at h1 ⊢
  nlinarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
