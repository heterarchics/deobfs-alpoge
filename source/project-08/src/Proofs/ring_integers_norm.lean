import Mathlib
import Proofs.coprime_log_height

namespace bounded_height_framework.E.weak_weight_structure
open NumberField IsDedekindDomain

noncomputable def ring_of_integers_equiv_primitive_recursive_computability : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem ideal_membership_under_equiv (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : ring_of_integers_equiv_primitive_recursive_computability x ∈ I.map ring_of_integers_equiv_primitive_recursive_computability ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective ring_of_integers_equiv_primitive_recursive_computability ring_of_integers_equiv_primitive_recursive_computability.surjective).1 h
    exact ring_of_integers_equiv_primitive_recursive_computability.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem ring_of_integers_equiv_primitive_recursive_computability

theorem abs_norm_preserved_under_equiv (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map ring_of_integers_equiv_primitive_recursive_computability) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map ring_of_integers_equiv_primitive_recursive_computability) ring_of_integers_equiv_primitive_recursive_computability rfl).toEquiv

theorem span_of_norm_equals_image (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map ring_of_integers_equiv_primitive_recursive_computability := by
  rw [abs_norm_preserved_under_equiv]
  exact Int.ideal_span_absNorm_eq_self _

theorem integer_membership_divisibility (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, span_of_norm_equals_image, ← ideal_membership_under_equiv, map_intCast, Int.cast_id]

theorem height_one_spectrum_abs_norm_is_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have left_kernel_of_one_minus_eps : (v.asIdeal.map ring_of_integers_equiv_primitive_recursive_computability).IsPrime := Ideal.map_isPrime_of_equiv ring_of_integers_equiv_primitive_recursive_computability
  rw [← span_of_norm_equals_image] at left_kernel_of_one_minus_eps
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 left_kernel_of_one_minus_eps)

theorem prime_ideal_valuation_characterization_primitive_recursive_computability_3 : prime_ideal_valuation_characterization_primitive_recursive_computability_2 := by
  intro v
  refine ⟨height_one_spectrum_abs_norm_is_prime v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← integer_membership_divisibility, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem abs_norm_injective_on_height_one_intermediate : abs_norm_injective_on_height_one := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map ring_of_integers_equiv_primitive_recursive_computability = w.asIdeal.map ring_of_integers_equiv_primitive_recursive_computability := by
    rw [← span_of_norm_equals_image, ← span_of_norm_equals_image, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← ideal_membership_under_equiv, h', ideal_membership_under_equiv]

end bounded_height_framework.E.weak_weight_structure
