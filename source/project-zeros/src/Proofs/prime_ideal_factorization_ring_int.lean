module
public import Proofs.matrix_subobject_actions
public import Proofs.approximation_congruence

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem prime_nat_coe_int_is_prime (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

instance prime_int_span_is_maximal (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (prime_nat_coe_int_is_prime P).irreducible

theorem lies_over_prime_iff_contains (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (prime_nat_coe_int_is_prime P)]
  simp

theorem unramified_ramification_index_one (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI : Algebra.IsUnramifiedAt ℤ 𝔔 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (prime_nat_coe_int_is_prime P)).mp hP 𝔔 inferInstance
      (by simpa using h)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem prime_ideal_factorization_field_valuation_galois (hP : good_function_structure_probabilistic_independence_bounds L P) :
    Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have kernel_nonzero_2 : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (prime_nat_coe_int_is_prime P).ne_zero
  have is_unit_preserved_under_ring_map := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) kernel_nonzero_2
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at is_unit_preserved_under_ring_map
  rw [is_unit_preserved_under_ring_map]
  refine Finset.prod_congr rfl fun 𝔔 ideal_is_prime => ?_
  have h_prime_over : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using ideal_is_prime
  haveI := h_prime_over.1
  haveI := h_prime_over.2
  rw [unramified_ramification_index_one hP 𝔔 ((lies_over_prime_iff_contains 𝔔).mp h_prime_over.2), pow_one]

theorem prime_containing_rational_prime_is_maximal (𝔔 : Ideal (𝓞 L)) [ideal_is_prime : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  ideal_is_prime.isMaximal fun hb => Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem prime_not_in_prime_squared (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_witness_3_3 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (lies_over_prime_iff_contains 𝔓).mpr h_witness_3_3
  have kernel_nonzero_2 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simpa using (prime_nat_coe_int_is_prime P).ne_zero
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) kernel_nonzero_2
  rw [unramified_ramification_index_one hP 𝔓 h_witness_3_3] at he
  have is_unit_preserved_under_ring_map : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 := by
    rw [is_unit_preserved_under_ring_map, Ideal.span_le, Set.singleton_subset_iff]
    exact h_witness_3_3
  have h_card_sum : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 ^ 2 := by
    rw [is_unit_preserved_under_ring_map, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  exact (Ideal.ramificationIdx'_ne_one_iff hle).mpr h_card_sum he

theorem intersection_of_prime_powers_is_span (hP : good_function_structure_probabilistic_independence_bounds L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← Ideal.span_singleton_pow, prime_ideal_factorization_field_valuation_galois hP, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
    intro 𝔔 ideal_is_prime
    have h_prime_over : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using ideal_is_prime
    haveI := h_prime_over.1
    exact ha 𝔔 h_prime_over.1 ((lies_over_prime_iff_contains 𝔔).mp h_prime_over.2)
  · intro 𝔔 ideal_is_prime h_kernel h_prime_over kernel_nonzero_2
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using ideal_is_prime
    have h2 : h_kernel ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_prime_over
    haveI := h1.1
    haveI := h2.1
    haveI := prime_containing_rational_prime_is_maximal 𝔔 ((lies_over_prime_iff_contains 𝔔).mp h1.2)
    haveI := prime_containing_rational_prime_is_maximal h_kernel ((lies_over_prime_iff_contains h_kernel).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal kernel_nonzero_2).pow

theorem exists_convergent_sequence_mod_prime (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_witness_3_3 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, telescoping_sequence P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε epsilon_minus_one_mem hε0 using fun N => approximation_unit_congruence (L := L) P.2 𝔓 h_witness_3_3 N
  refine ⟨ε, fun N => ⟨?_, ?_⟩, epsilon_minus_one_mem, hε0⟩
  · refine intersection_of_prime_powers_is_span hP N _ fun 𝔔 ideal_is_prime h_prime_powers => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | kernel_nonzero_2
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (epsilon_minus_one_mem N)
    · rw [show ε N * ε N - ε N = ε N * (ε N - 1) by ring]
      exact Ideal.mul_mem_right _ _ (hε0 N 𝔔 ideal_is_prime h_prime_powers kernel_nonzero_2)
  · refine intersection_of_prime_powers_is_span hP N _ fun 𝔔 ideal_is_prime h_prime_powers => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | kernel_nonzero_2
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (epsilon_minus_one_mem (N + 1))) (epsilon_minus_one_mem N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 ideal_is_prime h_prime_powers kernel_nonzero_2))
        (hε0 N 𝔔 ideal_is_prime h_prime_powers kernel_nonzero_2)

theorem exists_p_adic_valuation (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_witness_3_3 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    apply ha
    have hmem : a ∈ ⨅ i : ℕ, 𝔓 ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => exact cubic_diophantine_bound_for_helper_fn n
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · intro hn
      cases n with
      | zero => simp
      | succ m => exact not_not.mp (Nat.find_min (hex a ha) (show m < Nat.find (hex a ha) by omega))
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a => if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha]
    exact key a ha n
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using h_witness_3_3)
    have h2 := mt (key _ hP0 2).mpr (prime_not_in_prime_squared hP 𝔓 h_witness_3_3)
    omega

theorem residue_field_cardinality_field_valuation_galois (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_witness_3_3 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < ramification_index_log L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ ramification_index_log L P 𝔓 := by
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (lies_over_prime_iff_contains 𝔓).mpr h_witness_3_3
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : ramification_index_log L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold ramification_index_log
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  · rw [hcard, hf, hN]

end additive_combinatorics_sieve.Field
