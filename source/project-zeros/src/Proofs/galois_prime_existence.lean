module

public import Proofs.unramified_frobenius_count
public import Proofs.ideal_norm_bounds

@[expose] public section

namespace additive_combinatorics_sieve

open NumberField

variable {L : Type*} [Field L] [NumberField L]

omit [NumberField L] in
theorem ideal_divisibility_membership {𝔪 : Ideal (𝓞 L)} {m : ℕ}
    (h : 𝔪 ∣ Ideal.span {(m : 𝓞 L)}) : (m : 𝓞 L) ∈ 𝔪 :=
  Ideal.le_of_dvd h (Ideal.subset_span rfl)

theorem prime_ideal_nonmembership {Q m : ℕ} (hQ : Q.Prime) {𝔓 : Ideal (𝓞 L)}
    (h_witness_3_3 : 𝔓 ∈ (Ideal.span {(Q : ℤ)}).primesOver (𝓞 L)) (hm : 0 < m) (h_m_ne_zero_2 : m < Q) :
    (m : 𝓞 L) ∉ 𝔓 := by
  intro hmem
  have := h_witness_3_3.2
  have h := Ideal.over_def 𝔓 (Ideal.span {(Q : ℤ)})
  have hu : (m : ℤ) ∈ 𝔓.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]
    exact hmem
  rw [← h, Ideal.mem_span_singleton] at hu
  have := Int.le_of_dvd (by exact_mod_cast hm) hu
  omega

variable (L) in
theorem galois_element_existence [IsGalois ℚ L] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ totally_split_primes_set L, ∃ (𝔓 𝔪 : Ideal (𝓞 L)) (π : 𝓞 L),
      𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ Ideal.absNorm 𝔓 = P ∧
      Ideal.span {π} = 𝔓 * 𝔪 ∧ Ideal.absNorm 𝔪 ≤ ⌊C⌋₊ ∧
      𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} ∧
      ∀ σ : L →+* ℂ, c * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
        ‖σ (π : L)‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, C, hc, hC, h⟩ := additive_combinatorics_sieve.Field.ideal_generator_with_norm_bounds_and_factorization L
  refine ⟨c, C, hc, hC, fun P hP => ?_⟩
  have hPp : P.Prime := hP.1
  have := prime_span_is_maximal hPp
  obtain ⟨𝔓, h_witness_3_3⟩ : ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have hn := (prime_ideal_abs_norm_eq_P_unramified hP h_witness_3_3).1
  obtain ⟨π, -, -, hσ, 𝔪, h_deformation, hnorm, hdvd⟩ := h 𝔓 (primes_over_ne_bot hPp h_witness_3_3)
  refine ⟨𝔓, 𝔪, π, h_witness_3_3, hn, h_deformation, Nat.le_floor hnorm, hdvd, fun σ => ?_⟩
  rw [← hn]
  exact hσ σ

end additive_combinatorics_sieve
