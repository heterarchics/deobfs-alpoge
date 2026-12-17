import Proofs.galois_discriminant_divisibility
import Mathlib.NumberTheory.NumberField.Discriminant.Different

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.derivative_minpoly_valuation
open malle_conjecture_number_field_counting

open NumberField IsDedekindDomain Polynomial

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem derivative_minpoly_not_in_prime {l : ℕ} (hl : l ≠ 0) (P : Ideal (𝓞 M)) [hP : P.IsPrime]
    (x : 𝓞 M) (c : 𝓞 K) (hx : x ^ l = algebraMap (𝓞 K) (𝓞 M) c)
    (hc : c ∉ P.comap (algebraMap (𝓞 K) (𝓞 M))) (h_root_subfield : (l : 𝓞 M) ∉ P) :
    aeval x (derivative (minpoly (𝓞 K) x)) ∉ P := by
  have bounded_integral_power_and_root : aeval x (X ^ l - C c) = 0 := by simp [hx]
  have hint : IsIntegral (𝓞 K) x := ⟨X ^ l - C c, monic_X_pow_sub_C c hl, by
    rw [← aeval_def, bounded_integral_power_and_root]⟩
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint bounded_integral_power_and_root
  have homogeneous_poly_deriv_at_zero := congrArg (fun q => aeval x (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero, map_natCast, aeval_X_pow] at homogeneous_poly_deriv_at_zero
  intro hmem
  have h1 : (l : 𝓞 M) * x ^ (l - 1) ∈ P := by
    rw [homogeneous_poly_deriv_at_zero]
    exact P.mul_mem_right _ hmem
  rcases hP.mem_or_mem h1 with h2 | h2
  · exact h_root_subfield h2
  · apply hc
    rw [Ideal.mem_comap, ← hx]
    exact P.pow_mem_of_mem (hP.mem_of_pow_mem _ h2) l (Nat.pos_of_ne_zero hl)

theorem field_identity_d_y_power {D y z n : K} (k : ℕ) (h : z / y ^ (k + 1) * D = n) :
    (D / y) ^ (k + 1) * z = D ^ k * n := by
  rw [← h]
  ring

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.derivative_minpoly_valuation

namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
open malle_conjecture_number_field_counting

open NumberField IsDedekindDomain Polynomial derivative_minpoly_valuation

theorem adjoin_discriminant_prime_divisibility : derivative_minpoly_valuation := by
  intro K M _ _ _ _ _ m l p z θ hz hθ hadj house_pow_le_pow_house hp hM
  by_contra! h
  obtain ⟨hlm, hK⟩ := h
  have hl : ¬ p ∣ l := fun h' => hlm (dvd_mul_of_dvd_left h' m)
  have hm : ¬ p ∣ m := fun h' => hlm (dvd_mul_of_dvd_right h' l)
  have h_last_bound : l ≠ 0 := by rintro rfl; exact hl (dvd_zero p)
  have key := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) M (𝓞 M)
  have h_dvd_discr : p ∣ Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 M)) := by
    have h1 : p ∣ (discr M).natAbs := Int.natCast_dvd.mp hM
    rw [key] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact h2
    · exact absurd (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h2)) hK
  obtain ⟨P, prime_annihilator_max, h_is_maximal_dvd, h_product_bound_3⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ h_dvd_discr
  have h_divisor : differentIdeal (𝓞 K) (𝓞 M) ≤ P := Ideal.le_of_dvd h_product_bound_3
  have h_mem_prime_iff : ∀ n : ℕ, (n : 𝓞 M) ∈ P ↔ p ∣ n := by
    intro n
    have h1 : ((n : ℤ) : 𝓞 M) ∈ P ↔ (n : ℤ) ∈ P.under ℤ := by
      rw [Ideal.under, Ideal.mem_comap, algebraMap_int_eq, eq_intCast]
    rw [h_is_maximal_dvd, Ideal.mem_span_singleton, Int.cast_natCast] at h1
    exact h1.trans Int.natCast_dvd_natCast
  set Q : Ideal (𝓞 K) := P.comap (algebraMap (𝓞 K) (𝓞 M)) with q_zero_eq
  have h_is_prime : Q.IsPrime := Ideal.comap_isPrime _ _
  have h_val_le_one : ∀ n : ℕ, (n : 𝓞 K) ∈ Q ↔ p ∣ n := by
    intro n
    rw [q_zero_eq, Ideal.mem_comap, map_natCast]
    exact h_mem_prime_iff n
  have h_q_ne_bot : Q ≠ ⊥ := by
    intro h
    have h1 := (h_val_le_one p).mpr dvd_rfl
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h1
    exact hp.ne_zero h1
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, h_is_prime, h_q_ne_bot⟩
  have hmw : (m : 𝓞 K) ∉ w.asIdeal := fun h => hm ((h_val_le_one m).mp h)
  obtain ⟨y, hy⟩ := house_pow_le_pow_house w hmw
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : w.valuation K z ≠ 0 := by simpa using hz
  have opaque_theorem_in_namespace_Y : w.valuation K y ^ l ≠ 0 := hy ▸ evaluation_degree_bound_weighted_homogeneity_evaluation_integral
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply opaque_theorem_in_namespace_Y
    rw [map_zero, zero_pow h_last_bound]
  set u : K := z / y ^ l with hu_def
  have hu : w.valuation K u = 1 := by
    rw [hu_def, map_div₀, map_pow, hy, div_self opaque_theorem_in_namespace_Y]
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w u hu.le
  have hd : (d : 𝓞 K) ∉ Q := d.prop
  have hn : n ∉ Q := by
    have h1 := congrArg (w.valuation K) hnd
    rw [map_mul, hu, one_mul, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      (w.intValuation_eq_one_iff_mem_primeCompl (d : 𝓞 K)).mpr d.prop, eq_comm,
      w.intValuation_eq_one_iff_mem_primeCompl] at h1
    exact h1
  set c : 𝓞 K := (d : 𝓞 K) ^ (l - 1) * n with h_c_def_4
  have hc : c ∉ Q := by
    intro h1
    rcases h_is_prime.mem_or_mem h1 with h2 | h2
    · exact hd (h_is_prime.mem_of_pow_mem _ h2)
    · exact hn h2
  set x0 : M := algebraMap K M (algebraMap (𝓞 K) K d / y) * θ with h_x0_def
  have hx0 : x0 ^ l = algebraMap (𝓞 K) M c := by
    rw [h_x0_def, mul_pow, hθ, ← map_pow, ← map_mul, IsScalarTower.algebraMap_apply (𝓞 K) K M]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero h_last_bound)).symm⟩
    rw [h_c_def_4, map_mul, map_pow, Nat.add_sub_cancel]
    exact field_identity_d_y_power k hnd
  have h_is_integral_6 : IsIntegral (𝓞 K) x0 := ⟨X ^ l - C c, monic_X_pow_sub_C c h_last_bound, by
    rw [← aeval_def]
    simp [hx0]⟩
  let x : 𝓞 M := ⟨x0, isIntegral_trans x0 h_is_integral_6⟩
  have hx : x ^ l = algebraMap (𝓞 K) (𝓞 M) c := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact hx0.trans (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M c)
  have adjoin_eq_top_2 : IntermediateField.adjoin K {x0} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_simple_le_iff]
    have h1 : θ = algebraMap K M (y / algebraMap (𝓞 K) K d) * x0 := by
      have moller_character_formula : algebraMap (𝓞 K) K d ≠ 0 := by
        intro h2
        apply hd
        rw [(IsFractionRing.injective (𝓞 K) K).eq_iff.mp (h2.trans (map_zero _).symm)]
        exact Q.zero_mem
      rw [h_x0_def, ← mul_assoc, ← map_mul, div_mul_div_cancel₀ moller_character_formula, div_self hy0, map_one, one_mul]
    rw [h1]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self K x0)
  have h_adjoin_eq_top : Algebra.adjoin K {algebraMap (𝓞 M) M x} = ⊤ := by
    have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (h_is_integral_6.tower_top (A := K)).isAlgebraic
    change Algebra.adjoin K {x0} = ⊤
    rw [← h1, adjoin_eq_top_2, IntermediateField.top_toSubalgebra]
  have hmem := aeval_derivative_mem_differentIdeal (A := 𝓞 K) (K := K) (L := M) x h_adjoin_eq_top
  exact derivative_minpoly_not_in_prime h_last_bound P x c hx hc (fun h1 => hl ((h_mem_prime_iff l).mp h1)) (h_divisor hmem)

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
