module
public import Proofs.field_approximation_condition
public import Proofs.sieve_density_frobenius
public import Proofs.unramified_frobenius_count
public import Proofs.embeddings_frobenius_kernel

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

section section_start_37
variable {L : Type} [Field L] [NumberField L]

theorem exists_compatible_tower_mod_powers {P : Nat.Primes} (hG : good_function_structure_probabilistic_independence_bounds L P) {𝔓 : Ideal (𝓞 L)} (h_witness_3_3 : 𝔓.IsPrime)
    (hN : Ideal.absNorm 𝔓 = (P : ℕ)) :
    ∃ gamma_existence_2 : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (gamma_existence_2 n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((gamma_existence_2 (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = gamma_existence_2 n a := by
  have hPp : (P : ℕ).Prime := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  have hmem : (((P : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h0 := Ideal.absNorm_mem 𝔓
    rw [hN] at h0
    exact_mod_cast h0
  have h_is_maximal_2 : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hPp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hPp)).isMaximal (by simpa using hPp.ne_zero)
  have hle : Ideal.span {((P : ℕ) : ℤ)} ≤ 𝔓.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hmem
  have under_eq_p'' : Ideal.span {((P : ℕ) : ℤ)} = 𝔓.under ℤ :=
    h_is_maximal_2.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ 𝔓)) hle
  have over_field : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := ⟨h_witness_3_3, ⟨under_eq_p''⟩⟩
  have := primes_over_is_maximal hPp over_field
  have := over_field.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := abs_norm_eq_pow_inertia_degree over_field
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => additive_combinatorics_sieve.Field.surjectivity_mod_prime_power_unramified (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    have hc : (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))).comp
        ((e (n + 1)).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ (n + 1)))) =
        (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)) := by
      ext y
      obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ y)
      have hxk : y - (k : 𝓞 L) ∈ 𝔓 ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, ← hk]
        simp
      have argmax_correct : y - (k : 𝓞 L) ∈ 𝔓 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hxk
      have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) y = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hxk
      have h2 : Ideal.Quotient.mk (𝔓 ^ n) y = Ideal.Quotient.mk (𝔓 ^ n) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 argmax_correct
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
    simp only [RingHom.comp_apply]
    rw [← this, ZMod.cast_eq_val]

theorem ramified_implies_split {P : Nat.Primes} (hP : (P : ℕ) ∈ totally_split_primes_set L) : good_function_structure_probabilistic_independence_bounds L P := by
  obtain ⟨_, h1⟩ := hP
  unfold arith_frob_density at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

theorem prime_over_p_has_norm_p {P : Nat.Primes} (hP : (P : ℕ) ∈ totally_split_primes_set L) {𝔓 : Ideal (𝓞 L)}
    (h_witness_3_3 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Ideal.absNorm 𝔓 = (P : ℕ) :=
  (prime_ideal_abs_norm_eq_P_unramified hP h_witness_3_3).1

end section_start_37

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def select_tower_homomorphism (multiplicative_submultiplicative : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ multiplicative_submultiplicative, good_function_structure_probabilistic_independence_bounds L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) (P : Nat.Primes) (hP : P ∈ multiplicative_submultiplicative)
    (n : ℕ) : 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  (exists_compatible_tower_mod_powers (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose n

def extend_with_split_primes (multiplicative_submultiplicative : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ multiplicative_submultiplicative, good_function_structure_probabilistic_independence_bounds L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) : main_construction_data_additive_combinatorics_sieve L :=
  { w with
    multiplicative_submultiplicative := multiplicative_submultiplicative
    good_func_indep := fun P hP => (h P hP).1
    ι := fun P hP => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (algebraic_closure_zmod P)).comp (select_tower_homomorphism multiplicative_submultiplicative 𝔓 h P hP 1)
    ring_hom_map := select_tower_homomorphism multiplicative_submultiplicative 𝔓 h
    galois_approximation_bound := fun P hP n a => (exists_compatible_tower_mod_powers (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.2 n a
    iota_def := fun P hP a => by
      simp only [RingHom.comp_apply, ZMod.castHom_apply]
      exact ZMod.cast_eq_val _ }

variable (multiplicative_submultiplicative : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
  (h : ∀ P ∈ multiplicative_submultiplicative, good_function_structure_probabilistic_independence_bounds L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ))

@[simp] theorem extend_preserves_to : (w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).tomasking_structure = w.tomasking_structure := rfl

@[simp] theorem extend_preserves_field_sieve_construction_2 : (w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).supported_by_K_only = w.supported_by_K_only := rfl

@[simp] theorem extend_preserves_m0 : (w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).m0 = w.m0 := rfl

@[simp] theorem extend_preserves_field_sieve_construction_3 : (w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).omega_is_good = w.omega_is_good := rfl

@[simp] theorem extend_preserves_prime_set : (w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).multiplicative_submultiplicative = multiplicative_submultiplicative := rfl

theorem extend_kernel_is_ideal_power (P : Nat.Primes) (hP : P ∈ multiplicative_submultiplicative) (n : ℕ) :
    RingHom.ker ((w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).ring_hom_map P hP n) = 𝔓 P ^ n :=
  (exists_compatible_tower_mod_powers (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.1 n

theorem extend_reduction_vanishes_iff_ideal_power {P : Nat.Primes} (hP : P ∈ multiplicative_submultiplicative) (n : ℕ) (a : 𝓞 L) :
    (w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).gamma_existence_2 P n a = 0 ↔ a ∈ 𝔓 P ^ n := by
  have hP' : P ∈ (w.extend_with_split_primes multiplicative_submultiplicative 𝔓 h).multiplicative_submultiplicative := hP
  rw [← extend_kernel_is_ideal_power w multiplicative_submultiplicative 𝔓 h P hP n, RingHom.mem_ker]
  simp only [main_construction_data_additive_combinatorics_sieve.gamma_existence_2, dif_pos hP']
  rfl

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
