module
public import Proofs.homogenized_polynomial_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open NumberField IsDedekindDomain

namespace ring_integer_ideal_norm

theorem ringOfIntegersEquiv_mem_iff (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    Rat.ringOfIntegersEquiv x ∈ I.map Rat.ringOfIntegersEquiv ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Rat.ringOfIntegersEquiv.surjective).1 h
    exact Rat.ringOfIntegersEquiv.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem _

theorem ideal_span_absNorm_eq_map (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map Rat.ringOfIntegersEquiv := by
  have h : Ideal.absNorm I = Ideal.absNorm (I.map Rat.ringOfIntegersEquiv) := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I _ Rat.ringOfIntegersEquiv rfl).toEquiv
  rw [h]
  exact Int.ideal_span_absNorm_eq_self _

theorem integer_in_ideal_iff_dvd_absNorm (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, ideal_span_absNorm_eq_map, ← ringOfIntegersEquiv_mem_iff, map_intCast, Int.cast_id]

theorem height_one_abs_norm_is_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  have := v.isPrime
  have left_kernel_of_one_minus_eps : (v.asIdeal.map Rat.ringOfIntegersEquiv).IsPrime :=
    Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  rw [← ideal_span_absNorm_eq_map] at left_kernel_of_one_minus_eps
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 left_kernel_of_one_minus_eps)

theorem height_one_abs_norm_injective_ring_integer_ideal_norm :
    Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h' : v.asIdeal.map Rat.ringOfIntegersEquiv = w.asIdeal.map Rat.ringOfIntegersEquiv := by
    rw [← ideal_span_absNorm_eq_map, ← ideal_span_absNorm_eq_map]
    exact congrArg (fun n : ℕ => Ideal.span {(n : ℤ)}) h
  apply HeightOneSpectrum.ext
  ext x
  rw [← ringOfIntegersEquiv_mem_iff, h', ringOfIntegersEquiv_mem_iff]

theorem coprime_valuation_max_one (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ} (hab : IsCoprime a b) :
    max (v.intValuation (a : 𝓞 ℚ)) (v.intValuation (b : 𝓞 ℚ)) = 1 := by
  have hc : IsCoprime (a : 𝓞 ℚ) (b : 𝓞 ℚ) := hab.intCast
  refine le_antisymm (max_le (v.intValuation_le_one _) (v.intValuation_le_one _)) ?_
  by_cases ha : (a : 𝓞 ℚ) ∈ v.asIdeal
  · have hb : (b : 𝓞 ℚ) ∉ v.asIdeal := fun hb =>
      v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
        obtain ⟨u, w, huw⟩ := hc
        rw [← huw]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)))
    exact le_max_of_le_right (HeightOneSpectrum.intValuation_eq_one_iff.2 hb).ge
  · exact le_max_of_le_left (HeightOneSpectrum.intValuation_eq_one_iff.2 ha).ge

theorem valuation_lt_pow_iff_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) {a b c : ℤ} (hab : IsCoprime a b) :
    v.intValuation (c : 𝓞 ℚ) < max (v.intValuation (a : 𝓞 ℚ)) (v.intValuation (b : 𝓞 ℚ)) ^ q ↔
      ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ c := by
  rw [coprime_valuation_max_one v hab, one_pow, HeightOneSpectrum.intValuation_lt_one_iff_mem,
    integer_in_ideal_iff_dvd_absNorm]

end ring_integer_ideal_norm

open ring_integer_ideal_norm in
theorem height_one_spectrum_bundle : ring_integer_ideal_norm := by
  intro q G a b c hab hc hG
  unfold bounded_height_framework.height_bound_framework.height_sum_def
  rw [hG, Module.finrank_self, Nat.cast_one, div_one]
  simp_rw [valuation_lt_pow_iff_dvd _ q hab]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ c}
  have hmaps : ∀ v ∈ S, Ideal.absNorm v.asIdeal ∈ c.natAbs.primeFactors := fun v boolean_component_weight =>
    Nat.mem_primeFactors.2 ⟨height_one_abs_norm_is_prime v, Int.natCast_dvd.1 boolean_component_weight, Int.natAbs_ne_zero.2 hc⟩
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    height_one_abs_norm_injective_ring_integer_ideal_norm.injOn
  have hfin : S.Finite := Set.Finite.of_finite_image
    ((c.natAbs.primeFactors.finite_toSet).subset (Set.image_subset_iff.2 hmaps)) hinj
  show ∑ᶠ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.asIdeal)
      = ∑ p ∈ hfin.toFinset.image (fun v => Ideal.absNorm v.asIdeal), Real.log p :=
        (Finset.sum_image (f := fun p : ℕ => Real.log p) fun v boolean_component_weight w hw h => hinj (hfin.mem_toFinset.1 boolean_component_weight) (hfin.mem_toFinset.1 hw) h).symm
    _ ≤ ∑ p ∈ c.natAbs.primeFactors, Real.log p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
        intro p hp
        obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_image.1 hp
        exact hmaps v (hfin.mem_toFinset.1 boolean_component_weight)
    _ = Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds c.natAbs) := by
        rw [diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero

end bounded_height_framework.squarefree_value_density_3
