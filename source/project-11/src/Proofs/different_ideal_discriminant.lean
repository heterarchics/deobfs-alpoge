import Proofs.galois_discriminant_divisibility
import Mathlib

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.discr_divides_m_power
open malle_conjecture_number_field_counting

open NumberField Module

theorem zmod_prime_power_is_local_ring_different_ideal_discriminant_divisibility {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    IsLocalRing (ZMod (p ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  exact IsLocalRing.of_surjective' (PadicInt.toZModPow k) (ZMod.ringHom_surjective _)

theorem idempotent_matrix_trace_is_integer_different_ideal_discriminant_divisibility {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι]
    [DecidableEq ι] (E : Matrix ι ι R) (hE : E * E = E) (h0 : E ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card ι ∧ E.trace = r := by
  set f := Matrix.toLin' E with hf
  have is_idempotent : IsIdempotentElem f := by
    change f.comp f = f
    rw [hf, ← Matrix.toLin'_mul, hE]
  have h_vf_bound : LinearMap.IsProj (LinearMap.range f) f :=
    (LinearMap.isProj_range_iff_isIdempotentElem f).2 is_idempotent
  have hff : ∀ y, f (f y) = f y := fun y ↦ h_vf_bound.map_id _ (LinearMap.mem_range_self f y)
  let s₁ : (ι → R) →ₗ[R] LinearMap.range f := f.rangeRestrict
  have hs₁ : s₁.comp (LinearMap.range f).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨y, hy⟩ ↦ Subtype.ext (h_vf_bound.map_id y hy)
  let s₂ : (ι → R) →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - f).codRestrict (LinearMap.ker f) fun y ↦ by
      simp [hff]
  have hs₂ : s₂.comp (LinearMap.ker f).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨y, hy⟩ ↦ Subtype.ext (by simp [s₂, LinearMap.mem_ker.1 hy])
  have : Module.Projective R (LinearMap.range f) :=
    Module.Projective.of_split _ _ hs₁
  have : Module.Projective R (LinearMap.ker f) :=
    Module.Projective.of_split _ _ hs₂
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective s₁ fun y ↦ ⟨_, LinearMap.congr_fun hs₁ y⟩
  have : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective s₂ fun y ↦ ⟨_, LinearMap.congr_fun hs₂ y⟩
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  refine ⟨finrank R (LinearMap.range f), ?_, ?_, ?_⟩
  · rw [Nat.one_le_iff_ne_zero, Ne, Module.finrank_eq_zero_iff_of_free,
      Submodule.subsingleton_iff_eq_bot, LinearMap.range_eq_bot, hf,
      LinearEquiv.map_eq_zero_iff]
    exact h0
  · calc finrank R (LinearMap.range f) ≤ finrank R (ι → R) := Submodule.finrank_le _
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card R
  · rw [← Matrix.trace_toLin'_eq, ← hf, h_vf_bound.trace]

theorem trace_not_divisible_by_prime_power {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : finrank ℚ K < p ^ k) (x : 𝓞 K)
    (hx : x * x - x ∈ Ideal.span {(p : 𝓞 K) ^ k}) (hx0 : x ∉ Ideal.span {(p : 𝓞 K) ^ k}) :
    ¬ (p : ℤ) ^ k ∣ Algebra.trace ℤ (𝓞 K) x := by
  classical
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have transition_matrix_existence : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero] at hk
      omega
    · exact h
  have := zmod_prime_power_is_local_ring_different_ideal_discriminant_divisibility hp transition_matrix_existence
  let b := RingOfIntegers.basis K
  let φ : ℤ →+* ZMod (p ^ k) := Int.castRingHom _
  have hφ : φ ((p : ℤ) ^ k) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
  have hy' : x * x - x = ((p : ℤ) ^ k) • y := by
    rw [← hy, zsmul_eq_mul]
    push_cast
    ring
  set M := Algebra.leftMulMatrix b x with hM
  have m_le_m_sq : M * M - M = ((p : ℤ) ^ k) • Algebra.leftMulMatrix b y := by
    rw [hM, ← map_mul, ← map_sub, hy', map_zsmul]
  set E := φ.mapMatrix M with hE
  have h_idempotent : E * E = E := by
    rw [← sub_eq_zero, hE, ← map_mul, ← map_sub, m_le_m_sq]
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hφ,
      zero_mul, Matrix.zero_apply]
  have h_e_eq_zero : E ≠ 0 := by
    intro h
    apply hx0
    have hdvd : ∀ i j, (p : ℤ) ^ k ∣ M i j := by
      intro i j
      have := congrFun (congrFun h i) j
      simp only [hE, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, φ,
        Int.coe_castRingHom] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have h_divisibility_4 : ∀ i, (p : ℤ) ^ k ∣ b.repr x i := by
      intro i
      have := congrFun (Algebra.leftMulMatrix_mulVec_repr b x 1) i
      rw [mul_one] at this
      rw [← this, Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hdvd i j) _
    rw [← b.sum_repr x]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [Ideal.mem_span_singleton, zsmul_eq_mul]
    refine dvd_mul_of_dvd_left ?_ _
    have := (Int.castRingHom (𝓞 K)).map_dvd (h_divisibility_4 i)
    simpa using this
  obtain ⟨r, hr1, hrd, h_aeval_map_zero⟩ := idempotent_matrix_trace_is_integer_different_ideal_discriminant_divisibility E h_idempotent h_e_eq_zero
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  intro pred_trace
  rw [Algebra.trace_eq_matrix_trace b x, ← hM] at pred_trace
  have h1 : φ M.trace = 0 := by
    obtain ⟨c, hc⟩ := pred_trace
    rw [hc, map_mul, hφ, zero_mul]
  have h2 : φ M.trace = E.trace := by
    simp [Matrix.trace, hE, map_sum]
  rw [h2, h_aeval_map_zero, ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd (by omega) h1
  have : r ≤ finrank ℚ K := by
    rw [← hcard]
    exact hrd
  omega

theorem prime_divisor_in_prime_ideal_different_ideal_divisibility {K : Type*} [Field K] [NumberField K] (P : Ideal (𝓞 K))
    [hP : P.IsPrime]
    (N : ℕ) (hN : N ≠ 0) (scalar_point_eq_zero : (N : 𝓞 K) ∈ P) : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (p : 𝓞 K) ∈ P := by
  induction N using Nat.recOnMul with
  | zero => exact absurd rfl hN
  | one => exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using scalar_point_eq_zero)) hP.ne_top
  | prime q hq => exact ⟨q, hq, dvd_rfl, scalar_point_eq_zero⟩
  | mul a c ha hc =>
    rw [Nat.cast_mul] at scalar_point_eq_zero
    rcases hP.mem_or_mem scalar_point_eq_zero with h | h
    · obtain ⟨q, hq, hqa, neg_j_tau_product⟩ := ha (left_ne_zero_of_mul hN) h
      exact ⟨q, hq, dvd_mul_of_dvd_left hqa c, neg_j_tau_product⟩
    · obtain ⟨q, hq, hqc, neg_j_tau_product⟩ := hc (right_ne_zero_of_mul hN) h
      exact ⟨q, hq, dvd_mul_of_dvd_right hqc a, neg_j_tau_product⟩

theorem prime_power_divides_span {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (P : Ideal (𝓞 K)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) (hpP : (p : 𝓞 K) ∈ P)
    (n : ℕ) (hn : P ^ n ∣ differentIdeal ℤ (𝓞 K)) :
    P ^ n ∣ Ideal.span {(p : 𝓞 K) ^ finrank ℚ K} := by
  classical
  set d := finrank ℚ K with d_finrank
  set J := Ideal.span {(p : 𝓞 K) ^ d} with hj_def
  have hd : 0 < d := Module.finrank_pos
  have j_squared_eq_neg_one : J ≠ ⊥ := by
    rw [hj_def, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hex : ∃ a, ¬ P ^ (a + 1) ∣ J := by
    by_contra h
    push Not at h
    have valuation_bound_submodule_2 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have hP1 : 1 < Ideal.absNorm P := by
      have h0 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have h1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
      omega
    have hdvd := map_dvd Ideal.absNorm (h (Ideal.absNorm J))
    rw [map_pow] at hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero valuation_bound_submodule_2) hdvd
    have hlt : Ideal.absNorm J < Ideal.absNorm P ^ (Ideal.absNorm J + 1) :=
      (Nat.lt_pow_self hP1).trans (Nat.pow_lt_pow_right hP1 (Nat.lt_succ_self _))
    omega
  set a := Nat.find hex with a_norm_sq
  have ha : ¬ P ^ (a + 1) ∣ J := Nat.find_spec hex
  have hPJ : P ∣ J := by
    rw [Ideal.dvd_iff_le, hj_def, Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_of_mem P hpP d hd
  have imaginary_part_inequality : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (by rw [h, zero_add, pow_one]; exact hPJ) ha
    · exact h
  have haJ : P ^ a ∣ J := by
    have h := Nat.find_min hex (Nat.sub_one_lt imaginary_part_inequality.ne')
    rw [← a_norm_sq, Nat.sub_add_cancel imaginary_part_inequality] at h
    exact not_not.1 h
  obtain ⟨Q, hQ⟩ := haJ
  have hQP : ¬ Q ≤ P := by
    intro h
    apply ha
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 h)
  have hmax : P.IsMaximal := hP.isMaximal hP0
  have hsup : P ^ a ⊔ Q = ⊤ := by
    have h1 : P ⊔ Q = ⊤ := by
      by_contra h
      exact hQP (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
    exact Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 h1).pow_left (m := a))
  obtain ⟨u, hu, x, hxQ, h_tendsto_sum⟩ := Submodule.mem_sup.1
      (hsup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ P ^ a ⊔ Q)
  have hx1 : x - 1 ∈ P ^ a := by
    have : x - 1 = -u := by rw [← h_tendsto_sum]; ring
    rw [this]
    exact neg_mem hu
  have hxx : x * x - x ∈ J := by
    have : x * x - x = (x - 1) * x := by ring
    rw [this, hQ]
    exact Ideal.mul_mem_mul hx1 hxQ
  have hx0 : x ∉ J := by
    intro hxJ
    have h1 : x - 1 ∈ P := Ideal.pow_le_self imaginary_part_inequality.ne' hx1
    have h2 : x ∈ P := Ideal.dvd_iff_le.1 hPJ hxJ
    have : (1 : 𝓞 K) ∈ P := by simpa using sub_mem h2 h1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)
  have hdk : finrank ℚ K < p ^ d := Nat.lt_pow_self hp.one_lt
  have pred_trace := trace_not_divisible_by_prime_power hp hdk x hxx hx0
  have hnd : ¬ P ^ a ∣ differentIdeal ℤ (𝓞 K) := by
    refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (p := Ideal.span {(p : ℤ) ^ d})
      (P ^ a) Q ?_ x hxQ ?_
    · rw [← hQ, hj_def, Ideal.map_span, Set.image_singleton]
      simp
    · rw [Ideal.mem_span_singleton, Algebra.intTrace_eq_trace]
      exact pred_trace
  have hna : n < a := by
    by_contra h
    push Not at h
    exact hnd ((pow_dvd_pow P h).trans hn)
  exact (pow_dvd_pow P hna.le).trans ⟨Q, hQ⟩

theorem different_divides_m_power_dim (K : Type*) [Field K] [NumberField K] (m : ℕ)
    (log_height_division_bound : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    differentIdeal ℤ (𝓞 K) ∣ Ideal.span {(m : 𝓞 K) ^ finrank ℚ K} := by
  classical
  have hD0 : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hD0]
  intro P hPprime
  rw [emultiplicity_le_emultiplicity_iff]
  intro n hn
  rcases Nat.eq_zero_or_pos n with h | hnpos
  · rw [h, pow_zero]
    exact one_dvd _
  have hP0 : P ≠ ⊥ := hPprime.ne_zero
  have hPi : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have valuation_bound_submodule_2 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  obtain ⟨p, hp, h_prime_contains, hpP⟩ := prime_divisor_in_prime_ideal_different_ideal_divisibility P _ valuation_bound_submodule_2 (Ideal.absNorm_mem P)
  have h_product_bound_3 : P ∣ differentIdeal ℤ (𝓞 K) := (dvd_pow_self P hnpos.ne').trans hn
  have hpd : (p : ℤ) ∣ discr K := by
    have h := map_dvd Ideal.absNorm h_product_bound_3
    rw [absNorm_differentIdeal K (𝓞 K)] at h
    exact Int.natCast_dvd.2 (h_prime_contains.trans h)
  refine (prime_power_divides_span hp P hP0 hpP n hn).trans ?_
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  exact pow_dvd_pow_of_dvd (Nat.cast_dvd_cast (log_height_division_bound p hp hpd)) _

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.discr_divides_m_power

namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
open malle_conjecture_number_field_counting

open NumberField Module

theorem main_theorem_8 : discr_divides_m_power := by
  intro K _ _ m _ log_height_division_bound
  have h := map_dvd Ideal.absNorm (discr_divides_m_power.different_divides_m_power_dim K m log_height_division_bound)
  rw [absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_singleton] at h
  have hnorm : Algebra.norm ℤ ((m : 𝓞 K) ^ finrank ℚ K) = (m : ℤ) ^ finrank ℚ K ^ 2 := by
    rw [show (m : 𝓞 K) ^ finrank ℚ K = algebraMap ℤ (𝓞 K) ((m : ℤ) ^ finrank ℚ K) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank, ← pow_mul, sq]
  rw [hnorm] at h
  exact Int.natAbs_dvd_natAbs.1 h

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
