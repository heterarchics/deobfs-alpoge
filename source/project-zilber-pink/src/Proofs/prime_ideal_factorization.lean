module

public import Proofs.galois_prime_existence
public import Proofs.lattice_house_bound

@[expose] public section

namespace additive_combinatorics_sieve.frame_prop_condition

open NumberField

variable {L : Type*} [Field L] [NumberField L]

theorem generator_in_prime_factor {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h : Ideal.span {π} = 𝔓 * 𝔪) :
    π ∈ 𝔓 := by
  have hle : Ideal.span {π} ≤ 𝔓 := h ▸ (Ideal.mul_le_left : 𝔓 * 𝔪 ≤ 𝔓)
  exact (Ideal.span_singleton_le_iff_mem 𝔓).mp hle

theorem generator_not_in_prime_square {P m₀ : ℕ} (hP : P.Prime) (hm : 0 < m₀) (mul_le_mul_right_6 : m₀ < P)
    {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h_witness_3_3 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L))
    (h : Ideal.span {π} = 𝔓 * 𝔪) (h_ne_top_2 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : π ∉ 𝔓 ^ 2 := by
  intro hπ
  have kernel_nonzero : 𝔓 ≠ ⊥ := primes_over_ne_bot hP h_witness_3_3
  have h1 : 𝔓 ^ 2 ∣ 𝔓 * 𝔪 := by
    rw [Ideal.dvd_iff_le, ← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hπ
  rw [pow_two, mul_dvd_mul_iff_left kernel_nonzero] at h1
  exact prime_ideal_nonmembership hP h_witness_3_3 hm mul_le_mul_right_6 (Ideal.le_of_dvd h1 (ideal_divisibility_membership h_ne_top_2))

theorem prime_ideal_not_in_span {P Q m₀ : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hm : 0 < m₀)
    (mul_le_mul_right_6 : m₀ < P) (hPQ : P ≠ Q) {𝔓 𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h_witness_3_3 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) (h_abs_norm : Ideal.absNorm 𝔓 = P)
    (ideal_is_prime : 𝔔.IsPrime) (abs_norm_eq_q : Ideal.absNorm 𝔔 = Q) (h : Ideal.span {H} = 𝔔 * 𝔪)
    (h_ne_top_2 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : H ∉ 𝔓 := by
  intro hH
  have hp : 𝔓.IsPrime := h_witness_3_3.1
  have hle : 𝔔 * 𝔪 ≤ 𝔓 := by
    rw [← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hH
  rcases hp.mul_le.mp hle with h1 | h1
  · have h_log_height_nonneg_2 : 𝔔 ≠ ⊥ := by
      rintro rfl
      rw [Ideal.absNorm_bot] at abs_norm_eq_q
      exact hQ.ne_zero abs_norm_eq_q.symm
    have heq : 𝔔 = 𝔓 := (ideal_is_prime.isMaximal h_log_height_nonneg_2).eq_of_le hp.ne_top h1
    rw [heq, h_abs_norm] at abs_norm_eq_q
    exact hPQ abs_norm_eq_q
  · exact prime_ideal_nonmembership hP h_witness_3_3 hm mul_le_mul_right_6 (h1 (ideal_divisibility_membership h_ne_top_2))

theorem span_gen_divides_times_ideal_elem {m₀ : ℕ} {𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h : Ideal.span {H} = 𝔔 * 𝔪) (h_ne_top_2 : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) :
    ∀ x ∈ 𝔔, H ∣ (m₀ : 𝓞 L) * x := by
  intro x hx
  rw [← Ideal.mem_span_singleton, h, mul_comm 𝔔 𝔪]
  exact Ideal.mul_mem_mul (ideal_divisibility_membership h_ne_top_2) hx

theorem approximate_element_mod_m0 {m₀ : ℕ} (hm : 0 < m₀) {π H : 𝓞 L} {t : ℝ}
    (hq : Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) π =
      Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) H)
    (hh : house ((π - H : 𝓞 L) : L) ≤ m₀ * t) :
    ∃ w : 𝓞 L, π = H + m₀ * w ∧ house (w : L) ≤ t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, by rw [← hw]; ring, ?_⟩
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left hm').mp ((house_nonneg _).trans hh)
  rw [additive_combinatorics_sieve.house_bound_iff_embedding_bound ht]
  intro φ
  have h2 := (additive_combinatorics_sieve.house_bound_iff_embedding_bound (by positivity)).mp hh φ
  rw [hw] at h2
  push_cast at h2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 hm'

end additive_combinatorics_sieve.frame_prop_condition
