import Proofs.ring_hom_kernel_frobenius

namespace bounded_height_framework.algebraic_number_theory_minkowski.rank_preservation
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]

private theorem prime_not_divides_absnorm {J : Ideal (𝓞 𝔽)} (j_squared_eq_neg_one : J ≠ ⊥)
    (left_kernel_of_one_minus_eps : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have kernel_nonzero : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => j_squared_eq_neg_one (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero kernel_nonzero
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h_deriv_approx : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := left_kernel_of_one_minus_eps ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, eval2_eq_upper_half⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [eval2_eq_upper_half, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w h_deriv_approx)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem absnorm_span_prime :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private theorem span_prime_proper_nonzero :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := absnorm_span_prime (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := absnorm_span_prime (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this

private theorem exists_element_matching_norm_valuation {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      padicValNat P (Ideal.absNorm (Ideal.span {x})) = padicValNat P (Ideal.absNorm I) := by
  obtain ⟨hPb, h_bound_56⟩ := span_prime_proper_nonzero (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have l_pos : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [l_pos, sup_bot_eq] at hcop
    exact h_bound_56 hcop
  have l_pos : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have scaled_bound_lower : Ideal.absNorm L ≠ 0 := fun h => l_pos (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    prime_not_divides_absnorm P l_pos (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI scaled_bound_lower, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem kernel_decomposition_elements (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := span_prime_proper_nonzero (𝔽 := 𝔽) P
  have p_mem_prime : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr p_mem_prime
  have h_ker_ne_bot : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have frame_derivative_formula : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) = padicValNat P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := exists_element_matching_norm_valuation P h_ker_ne_bot
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ideal.dvd_iff_le.mpr hle
  have j_squared_eq_neg_one : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at left_kernel_of_one_minus_eps
    exact hPb left_kernel_of_one_minus_eps
  obtain ⟨b, hb, corollary_Q, hbv⟩ := exists_element_matching_norm_valuation P j_squared_eq_neg_one
  refine ⟨a, b, ha0, corollary_Q, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [frame_derivative_formula, hav, hnorm, padicValNat.prime_pow]
  · have disjoint_not_mem : Ideal.absNorm J ≠ 0 := fun h => j_squared_eq_neg_one (Ideal.absNorm_eq_zero_iff.mp h)
    have h_sum_bound_11 := congrArg (padicValNat P) (absnorm_span_prime (𝔽 := 𝔽) P)
    rw [left_kernel_of_one_minus_eps, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) disjoint_not_mem,
      padicValNat.prime_pow, padicValNat.prime_pow] at h_sum_bound_11
    rw [frame_derivative_formula, hbv]
    omega
  · intro c hc
    rw [left_kernel_of_one_minus_eps, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb

end bounded_height_framework.algebraic_number_theory_minkowski.rank_preservation
