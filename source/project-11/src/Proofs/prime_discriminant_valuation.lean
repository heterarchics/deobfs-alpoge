import Proofs.fiber_sum_radical_condition
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.RingTheory.KrullDimension.PID

section

noncomputable section
namespace multivariate_polynomial_homogeneous.valuation_radical_condition

namespace homogeneous_polynomials
open NumberField Polynomial UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

theorem prime_span_squarefree {q : ℕ} (hq : q.Prime) (hd : ¬ (q : ℤ) ∣ discr K) :
    Squarefree (Ideal.span {(q : 𝓞 K)}) := by
  classical
  have q_le_exp_z : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have is_unit_preserved_under_ring_map : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(q : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have h0 : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero
  rw [squarefree_iff_nodup_normalizedFactors h0, Multiset.nodup_iff_count_le_one]
  intro P
  by_cases hP : P ∈ normalizedFactors (Ideal.span {(q : 𝓞 K)})
  · have hPp : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
    have hle : Ideal.span {(q : 𝓞 K)} ≤ P := Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)
    have hmem : ((q : ℤ) : 𝓞 K) ∈ P := by
      simpa using hle (Ideal.mem_span_singleton_self _)
    haveI : Algebra.IsUnramifiedAt ℤ P :=
      (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) q_le_exp_z).mp hd P hPp hmem
    haveI : P.LiesOver (Ideal.span {(q : ℤ)}) :=
      (Ideal.liesOver_span_iff hPp.ne_top q_le_exp_z).mpr (by simpa using hmem)
    rw [← is_unit_preserved_under_ring_map, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(q : ℤ)}) P (is_unit_preserved_under_ring_map ▸ h0), Ideal.ramificationIdx_eq_one P ℤ]
  · rw [Multiset.count_eq_zero.mpr hP]
    exact zero_le_one

theorem integral_division_by_prime {q k : ℕ} (hq : q.Prime)
    (hd : ¬ (q : ℤ) ∣ discr K) {y : K}
    (h : IsIntegral ℤ (y ^ (k + 1) / q)) : IsIntegral ℤ (y / q) := by
  have zero_character_bounded_denominator : (q : K) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h_inv_ge_one : IsIntegral ℤ (q : K) := by simpa using (q : 𝓞 K).isIntegral_coe
  have hy : IsIntegral ℤ y := by
    refine IsIntegral.of_pow k.succ_pos ?_
    have e : y ^ (k + 1) = (q : K) * (y ^ (k + 1) / q) := by field_simp
    rw [e]
    exact h_inv_ge_one.mul h
  let A : 𝓞 K := ⟨y, hy⟩
  let B : 𝓞 K := ⟨_, h⟩
  have hAB : A ^ (k + 1) = B * (q : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    simp only [map_pow, map_mul, map_natCast]
    change y ^ (k + 1) = y ^ (k + 1) / q * q
    field_simp
  have hmem : A ^ (k + 1) ∈ Ideal.span {(q : 𝓞 K)} := Ideal.mem_span_singleton'.mpr ⟨B, hAB.symm⟩
  have delta_bound_hypothesis := (prime_span_squarefree hq hd).isRadical (k + 1) (Ideal.span {A}) (by
    rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hmem)
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton'] at delta_bound_hypothesis
  obtain ⟨C, hC⟩ := delta_bound_hypothesis
  have hC' : algebraMap (𝓞 K) K C * q = y := by
    have := congrArg (algebraMap (𝓞 K) K) hC
    rw [map_mul, map_natCast] at this
    exact this
  have e : y / q = algebraMap (𝓞 K) K C := by
    rw [div_eq_iff zero_character_bounded_denominator, ← hC']
  rw [e]
  exact C.isIntegral_coe

end homogeneous_polynomials

open NumberField Polynomial homogeneous_polynomials in
theorem main_theorem_10 : divisibility_implies_valuation_condition := by
  unfold divisibility_implies_valuation_condition radical_condition
  intro K _ _ σ m x hm R q k hq hqm h
  have hd : ¬ (q : ℤ) ∣ discr K := fun hd => hqm (hm q hq hd)
  have he : aeval (σ x) R = σ (aeval x R) := by
    rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  have hinj : Function.Injective σ.toIntAlgHom := σ.injective
  rw [he] at h ⊢
  have h₁ : σ (aeval x R) ^ (k + 1) / q = σ.toIntAlgHom (aeval x R ^ (k + 1) / q) := by simp
  rw [h₁, isIntegral_algHom_iff _ hinj] at h
  have h₂ : σ (aeval x R) / q = σ.toIntAlgHom (aeval x R / q) := by simp
  rw [h₂, isIntegral_algHom_iff _ hinj]
  exact integral_division_by_prime hq hd h

end multivariate_polynomial_homogeneous.valuation_radical_condition
